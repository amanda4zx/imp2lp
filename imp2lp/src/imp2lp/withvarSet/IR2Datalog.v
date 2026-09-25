From imp2lp.withvarSet Require Import Intermediate Utils.
From Stdlib Require Import List String ZArith.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.

Import ListNotations.

(* Compiler from the structured Datalog IR to plain Datalog: each fact gains a
   timestamp column, and the rules of a block are guarded by "this block is
   active at time t".

   Definitions and correctness criteria only; no proofs yet. *)

(* ===== The target instantiation ===== *)

Variant rel' : Type :=
  | glob_rel' : global_rel -> rel'
  | aux_rel' (b : nat) (x : option nat) (a : nat).
  (* b: block, x: Some i when lowering the assignment to variable i,
     None for a branch condition; a: the IR's auxiliary relation number *)

Variant var' : Type :=
  | dvar' (v : dvar)
  | time_var.

Definition dvar_eq_dec : forall x y : dvar, {x = y} + {x <> y}.
Proof.
  decide equality; auto using String.string_dec, PeanoNat.Nat.eq_dec.
Defined.

(* The IR's types, named before the target instances shadow the abbreviations *)
Definition ir_expr := @expr.expr dvar fn.
Definition ir_clause := @clause.clause Intermediate.rel dvar fn.
Definition ir_rule := @rule.rule Intermediate.rel dvar fn aggregator.

#[export] Instance tgt_relT : relT := rel'.
#[export] Instance tgt_exprvarT : exprvarT := var'.

Section WithContext'.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.

  #[export] Instance tgt_params : datalog_params (_rel := rel') (_exprvar := var') := {}.

  (* ===== Lowering rules ===== *)

  Fixpoint lower_dexpr (e : ir_expr) : expr :=
    match e with
    | expr.var x => expr.var (dvar' x)
    | expr.app f args => expr.app f (List.map lower_dexpr args)
    end.

  Definition mk_clause' (R : rel') (args : list expr) : clause :=
    {| clause.rel := R; clause.args := args |}.

  Definition time : expr := expr.var time_var.

  Definition one_plus (e : expr) : expr := expr.app (fnN fn_Incr) [e].

  Definition zero : expr := expr.app (fnN (fn_NLit 0)) [].

  Section WithParams.
    Context (b : nat) (x : option nat).

    Definition lower_rel (r : Intermediate.rel) : rel' :=
      match r with
      | glob_rel r => glob_rel' r
      | aux_rel a => aux_rel' b x a
      end.

    Definition lower_clause (cl : ir_clause) : clause :=
      mk_clause' (lower_rel cl.(clause.rel)) (time :: List.map lower_dexpr cl.(clause.args)).

    Definition lower_rule (rl : ir_rule) : rule :=
      match rl with
      | rule.impl concls hyps =>
          rule.impl (List.map lower_clause concls) (List.map lower_clause hyps)
      | _ => rule.impl [] []
      end.

    Definition mk_blk_active_clause (ts : expr) : clause :=
      mk_clause' (glob_rel' (blk_rel b)) [ts].
  End WithParams.

  (* The initial store and program counter are asserted at time 0 *)
  Definition lower_init_clause (cl : ir_clause) : clause :=
    mk_clause' (lower_rel 0 None cl.(clause.rel)) (zero :: List.map lower_dexpr cl.(clause.args)).

  Definition lower_init_rule (rl : ir_rule) : rule :=
    match rl with
    | rule.impl [ concl ] [] => rule.impl [ lower_init_clause concl ] []
    | _ => rule.impl [] []
    end.

  (* One variable per column; [n] is the arity of the mutable variable *)
  Definition mut_args (n : nat) : list expr :=
    List.map (fun i => expr.var (dvar' (mut_var i))) (seq 0 n).

  Definition mk_mut_update_rule (b x n : nat) : rule :=
    rule.impl
      [ mk_clause' (glob_rel' (mut_rel x)) (one_plus time :: mut_args n) ]
      [ mk_clause' (aux_rel' b (Some x) 0) (time :: mut_args n);
        mk_blk_active_clause b time ].

  Definition lower_flow (b : nat) (fl : dflow) : list rule :=
    match fl with
    | DFGoto b' =>
        [ rule.impl
            [ mk_blk_active_clause b' (one_plus time) ]
            [ mk_blk_active_clause b time ] ]
    | DFIf p b1 b2 =>
        List.map (lower_rule b None) p.(program.rules) ++
          [ rule.impl
              [ mk_blk_active_clause b1 (one_plus time) ]
              [ mk_blk_active_clause b time;
                mk_clause' (aux_rel' b None 0) [time; expr.app (fnB (fn_BLit true)) []] ];
            rule.impl
              [ mk_blk_active_clause b2 (one_plus time) ]
              [ mk_blk_active_clause b time;
                mk_clause' (aux_rel' b None 0) [time; expr.app (fnB (fn_BLit false)) []] ] ]
    | DFRet =>
        [ rule.impl
            [ mk_clause' (glob_rel' terminate_rel) [one_plus time] ]
            [ mk_blk_active_clause b time ] ]
    end.

  (* [arities] gives the number of columns of each mutable variable's relation *)
  Definition lower_asgns (b : nat) (var_ar : list nat) (l : list module) : list rule :=
    apply_with_idx
      (fun x m =>
         match nth_error var_ar x with
         | Some n => mk_mut_update_rule b x n :: List.map (lower_rule b (Some x)) m.(program.rules)
         | None => []
         end) l.

  Definition lower_dblock (var_ar : list nat) (b : nat) (blk : dblock) : list rule :=
    lower_asgns b var_ar blk.(dblock_asgns) ++ lower_flow b blk.(dblock_fl).

  Definition lower_dblocks (var_ar : list nat) (blks : list dblock) : list rule :=
    apply_with_idx (lower_dblock var_ar) blks.

  Definition lower_dprog (var_ar : list nat) (pr : dprog) : list rule :=
    List.map lower_init_rule pr.(dprog_init).(program.rules) ++
      lower_dblocks var_ar pr.(dprog_blks).

  Definition tgt_program (rls : list rule) : program :=
    {| program.rules := rls; program.meta_rules := [] |}.

  (* ===== Well-formed IR programs ===== *)

  (* ===== Shapes =====

     The arity data is given explicitly, not existentially, so that per-module
     facts compose into a statement about the whole compiled program:
     [var_ar] is the arity of each mutable variable's relation, and
     [aux b x a] the arity of the IR's auxiliary relation [a] inside the module
     for block [b] and slot [x] ([Some i]: the assignment to variable [i];
     [None]: the branch condition).  The indices are exactly those of the
     target's [aux_rel' b x a]. *)

  Definition glob_arity (var_ar : list nat) (r : global_rel) : nat :=
    match r with
    | mut_rel x => nth x var_ar 0
    | blk_rel _ | terminate_rel => 0
    end.

  Definition concl_aux_arity_ok (aux : nat -> nat) (rl : ir_rule) : Prop :=
    match rl with
    | rule.impl [ concl ] _ =>
        match concl.(clause.rel) with
        | aux_rel a => List.length concl.(clause.args) = aux a
        | glob_rel _ => False
        end
    | _ => False
    end.

  Definition module_wf (aux : nat -> nat) (m : module) : Prop :=
    Forall (concl_aux_arity_ok aux) m.(program.rules) /\
      m.(program.meta_rules) = [].

  Definition init_module_wf (var_ar : list nat) (m : module) : Prop :=
    Forall (fun rl =>
              match rl with
              | rule.impl [ concl ] [] =>
                  match concl.(clause.rel) with
                  | glob_rel g => List.length concl.(clause.args) = glob_arity var_ar g
                  | aux_rel _ => False
                  end
              | _ => False
              end) m.(program.rules) /\
      m.(program.meta_rules) = [].

  Definition dblock_wf (var_ar : list nat) (aux : option nat -> nat -> nat) (blk : dblock) : Prop :=
    List.length blk.(dblock_asgns) = List.length var_ar /\
      (forall x m n,
          nth_error blk.(dblock_asgns) x = Some m ->
          nth_error var_ar x = Some n ->
          module_wf (aux (Some x)) m /\ aux (Some x) 0 = n) /\
      match blk.(dblock_fl) with
      | DFIf p _ _ => module_wf (aux None) p /\ aux None 0 = 1
      | _ => True
      end.

  Definition dprog_wf (var_ar : list nat) (aux : nat -> option nat -> nat -> nat) (pr : dprog) : Prop :=
    init_module_wf var_ar pr.(dprog_init) /\
      (forall b blk, nth_error pr.(dprog_blks) b = Some blk -> dblock_wf var_ar (aux b) blk).

  (* ===== Structure of the generated rules ===== *)

  Definition is_impl (rl : rule) : Prop :=
    match rl with
    | rule.impl _ _ => True
    | _ => False
    end.

  Lemma lower_rule_impl : forall b x rl, is_impl (lower_rule b x rl).
  Proof. intros b x [ | ]; cbn; exact I. Qed.

  Lemma lower_dblock_impl : forall var_ar b blk,
      Forall is_impl (lower_dblock var_ar b blk).
  Proof.
    intros var_ar b [asgns fl]. unfold lower_dblock. cbn [dblock_asgns dblock_fl].
    apply Forall_app. split.
    - unfold lower_asgns. apply Forall_apply_with_idx.
      intros i m Hnth. destruct (nth_error var_ar i); [ | constructor ].
      constructor; [ exact I | ].
      rewrite Forall_map, Forall_forall. intros rl _. apply lower_rule_impl.
    - destruct fl; cbn [lower_flow]; repeat constructor.
      apply Forall_app. split.
      + rewrite Forall_map, Forall_forall. intros rl _. apply lower_rule_impl.
      + repeat constructor.
  Qed.

  Lemma lower_dprog_impl : forall var_ar pr rl,
      In rl (lower_dprog var_ar pr) -> is_impl rl.
  Proof.
    unfold lower_dprog. intros var_ar pr rl Hin.
    rewrite in_app_iff in Hin. destruct Hin as [Hin | Hin].
    - rewrite in_map_iff in Hin. destruct Hin as [rl0 [<- _]].
      unfold lower_init_rule.
      destruct rl0 as [concls hyps | ]; cbn; [ | exact I ].
      destruct concls as [ | c [ | ] ]; cbn; try exact I.
      destruct hyps; cbn; exact I.
    - unfold lower_dblocks in Hin.
      eapply (proj1 (Forall_forall _ _)); [ | exact Hin ].
      apply Forall_apply_with_idx. intros i blk _. apply lower_dblock_impl.
  Qed.

  (* ===== Decomposing the generated program ===== *)

  Lemma rule_impl_interp_inv : forall c hyps f fs,
      rule.interp (rule.impl [ c ] hyps) f fs ->
      exists ctx fs0,
        clause.interp ctx c f /\
          Forall2 (clause.interp ctx) hyps fs0 /\
          fs = map fact.normal fs0.
  Proof.
    intros c hyps f fs H. inversion H; subst.
    lazymatch goal with He : Exists _ [ c ] |- _ => inversion He; subst end;
      [ | lazymatch goal with H' : Exists _ [] |- _ => inversion H' end ].
    eauto.
  Qed.

  Lemma rule_impl_nil_no_interp : forall f fs,
      rule.interp (rule.impl [] []) f fs -> False.
  Proof.
    intros f fs H. inversion H; subst.
    lazymatch goal with He : Exists _ [] |- _ => inversion He end.
  Qed.

  Lemma in_lower_dprog : forall var_ar pr rl,
      In rl (lower_dprog var_ar pr) ->
      (exists rl0, In rl0 pr.(dprog_init).(program.rules) /\ rl = lower_init_rule rl0) \/
        (exists b blk,
            nth_error pr.(dprog_blks) b = Some blk /\
              ((exists x n m rl0,
                   nth_error var_ar x = Some n /\
                     nth_error blk.(dblock_asgns) x = Some m /\
                     In rl0 m.(program.rules) /\
                     rl = lower_rule b (Some x) rl0) \/
                 (exists x n, nth_error var_ar x = Some n /\
                         rl = mk_mut_update_rule b x n) \/
                 In rl (lower_flow b blk.(dblock_fl)))).
  Proof.
    intros var_ar pr rl Hin. unfold lower_dprog in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - left. rewrite in_map_iff in Hin. destruct Hin as [rl0 [<- Hin0]]. eauto.
    - right. unfold lower_dblocks in Hin.
      apply In_apply_with_idx in Hin. destruct Hin as [b [blk [Hnth Hin]]].
      exists b, blk. split; [ assumption | ].
      unfold lower_dblock in Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | Hin]; [ | auto ].
      unfold lower_asgns in Hin.
      apply In_apply_with_idx in Hin. destruct Hin as [x [m [Hm Hin]]].
      destruct (nth_error var_ar x) as [n | ] eqn:En; [ | contradiction ].
      destruct Hin as [<- | Hin]; [ right; left; eauto | ].
      rewrite in_map_iff in Hin. destruct Hin as [rl0 [<- Hin0]].
      left. exists x, n, m, rl0. auto.
  Qed.

  (* Equalities on the target's relations: the instance type blocks the usual
     [discriminate], so state them at the underlying inductive. *)
  Lemma glob_aux_disj : forall g b x a,
      @eq rel' (glob_rel' g) (aux_rel' b x a) -> False.
  Proof. intros. discriminate. Qed.

  Lemma aux_rel'_inj : forall b x a b' x' a',
      @eq rel' (aux_rel' b x a) (aux_rel' b' x' a') -> b = b' /\ x = x' /\ a = a'.
  Proof. intros. injection H. auto. Qed.

  (* The module a given (block, slot) pair compiles from *)
  Definition module_of (pr : dprog) (b : nat) (x : option nat) : option module :=
    match nth_error pr.(dprog_blks) b with
    | Some blk =>
        match x with
        | Some i => nth_error blk.(dblock_asgns) i
        | None => match blk.(dblock_fl) with
                  | DFIf q _ _ => Some q
                  | _ => None
                  end
        end
    | None => None
    end.

  Ltac destruct_goal_rel Erel :=
    lazymatch goal with
    | |- context [ match ?t with
                   | glob_rel _ => _
                   | aux_rel _ => _
                   end ] => destruct t eqn:Erel
    end.

  Lemma concl_aux_is_module_rule : forall var_ar aux pr rl f fs b x a,
      dprog_wf var_ar aux pr ->
      In rl (lower_dprog var_ar pr) ->
      rule.interp rl f fs ->
      f.(normal_fact.rel) = aux_rel' b x a ->
      exists m rl0,
        module_of pr b x = Some m /\ In rl0 m.(program.rules) /\ rl = lower_rule b x rl0.
  Proof.
    intros var_ar aux pr rl f fs b x a [Hinit Hblk] Hin Hi Hrel.
    apply in_lower_dprog in Hin.
    destruct Hin as [ [rl0 [Hin0 ->]] | [b0 [blk [Hnth Hcases]]] ].
    - (* an init rule: its conclusion is a global relation *)
      exfalso. unfold init_module_wf in Hinit. destruct Hinit as [Hinit _].
      rewrite Forall_forall in Hinit. specialize (Hinit _ Hin0).
      destruct rl0 as [concls hyps | ]; cbn in Hi;
        [ | exfalso; eapply rule_impl_nil_no_interp; exact Hi ].
      destruct concls as [ | c [ | ] ]; cbn in Hi, Hinit;
        [ exfalso; eapply rule_impl_nil_no_interp; exact Hi
        | | exfalso; eapply rule_impl_nil_no_interp; exact Hi ].
      destruct hyps; cbn in Hi, Hinit;
        [ | exfalso; eapply rule_impl_nil_no_interp; exact Hi ].
      apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
      unfold clause.interp in Hc. destruct Hc as [Hcrel _].
      destruct c as [crel cargs].
      cbn [lower_init_clause mk_clause' clause.rel] in Hcrel, Hinit.
      destruct crel as [g0 | a0]; cbn [lower_rel] in Hcrel, Hinit.
      + eapply glob_aux_disj. etransitivity; [ exact Hcrel | exact Hrel ].
      + destruct Hinit.
    - specialize (Hblk _ _ Hnth). destruct Hblk as [Hlen [Hasgn Hflow]].
      destruct Hcases as [ Hasgn_rule | [ Hmut | Hflow_rule ] ].
      + (* a rule of an assignment's module *)
        destruct Hasgn_rule as [x0 [n [m [rl0 [Hn [Hm [Hin0 ->]]]]]]].
        specialize (Hasgn _ _ _ Hm Hn). destruct Hasgn as [Hmwf _].
        unfold module_wf in Hmwf. destruct Hmwf as [Hmwf _].
        rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
        unfold concl_aux_arity_ok in Hmwf.
        destruct rl0 as [concls hyps | ]; cbn in Hmwf; [ | contradiction ].
        destruct concls as [ | c [ | ] ]; cbn in Hmwf; try contradiction.
        cbn [lower_rule] in Hi.
        apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
        unfold clause.interp in Hc. destruct Hc as [Hcrel _].
        destruct c as [crel cargs].
        cbn [map lower_clause mk_clause' clause.rel] in Hcrel, Hmwf.
        destruct crel as [g0 | a0]; cbn [lower_rel] in Hcrel, Hmwf.
        * destruct Hmwf.
        * exists m, (rule.impl [ {| clause.rel := aux_rel a0; clause.args := cargs |} ] hyps).
          assert (Haux : @eq rel' (aux_rel' b0 (Some x0) a0) (aux_rel' b x a))
            by (etransitivity; [ exact Hcrel | exact Hrel ]).
          apply aux_rel'_inj in Haux. destruct Haux as [Hb [Hx Ha]]; subst.
          unfold module_of. rewrite Hnth, Hm. auto.
      + (* a mutable-variable update rule *)
        exfalso. destruct Hmut as [x0 [n [Hn ->]]].
        cbn [mk_mut_update_rule] in Hi.
        apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
        unfold clause.interp in Hc. destruct Hc as [Hcrel _].
        cbn [mk_clause' clause.rel] in Hcrel.
        eapply glob_aux_disj. etransitivity; [ exact Hcrel | exact Hrel ].
      + (* a flow rule *)
        destruct blk as [asgns fl]. cbn [dblock_fl] in *.
        destruct fl as [ k | q k1 k2 | ]; cbn [lower_flow] in Hflow_rule.
        * exfalso. destruct Hflow_rule as [<- | []].
          apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
          unfold clause.interp in Hc. destruct Hc as [Hcrel _].
          cbn [mk_blk_active_clause mk_clause' clause.rel] in Hcrel.
          eapply glob_aux_disj. etransitivity; [ exact Hcrel | exact Hrel ].
        * apply in_app_or in Hflow_rule.
          destruct Hflow_rule as [Hin0 | Hin0].
          -- rewrite in_map_iff in Hin0. destruct Hin0 as [rl0 [<- Hin0]].
             destruct Hflow as [Hmwf Haux0].
             unfold module_wf in Hmwf. destruct Hmwf as [Hmwf _].
             rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
             unfold concl_aux_arity_ok in Hmwf.
             destruct rl0 as [concls hyps | ]; cbn in Hmwf; [ | contradiction ].
             destruct concls as [ | c [ | ] ]; cbn in Hmwf; try contradiction.
             cbn [lower_rule] in Hi.
             apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
             unfold clause.interp in Hc. destruct Hc as [Hcrel _].
             destruct c as [crel cargs].
             cbn [map lower_clause mk_clause' clause.rel] in Hcrel, Hmwf.
             destruct crel as [g0 | a0]; cbn [lower_rel] in Hcrel, Hmwf.
             ++ destruct Hmwf.
             ++ exists q, (rule.impl [ {| clause.rel := aux_rel a0; clause.args := cargs |} ] hyps).
                assert (Haux : @eq rel' (aux_rel' b0 None a0) (aux_rel' b x a))
                  by (etransitivity; [ exact Hcrel | exact Hrel ]).
                apply aux_rel'_inj in Haux. destruct Haux as [Hb [Hx Ha]]; subst.
                unfold module_of. rewrite Hnth. cbn [dblock_fl]. auto.
          -- exfalso. cbn in Hin0.
             destruct Hin0 as [<- | [<- | []]];
               apply rule_impl_interp_inv in Hi;
               destruct Hi as [ctx [fs0 [Hc _]]];
               unfold clause.interp in Hc; destruct Hc as [Hcrel _];
               cbn [mk_blk_active_clause mk_clause' clause.rel] in Hcrel;
               eapply glob_aux_disj; etransitivity; [ exact Hcrel | exact Hrel
                                                    | exact Hcrel | exact Hrel ].
        * exfalso. destruct Hflow_rule as [<- | []].
          apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs0 [Hc _]]].
          unfold clause.interp in Hc. destruct Hc as [Hcrel _].
          cbn [mk_clause' clause.rel] in Hcrel.
          eapply glob_aux_disj. etransitivity; [ exact Hcrel | exact Hrel ].
  Qed.

  Section WithIRContext.
    Context {context : map.map dvar dvalue} {context_ok : map.ok context}.

    (* ===== Relating the two variable contexts =====

       A target context assigns [time_var] and the image of the IR's variables;
       dropping the timestamp gives an IR context. *)

    Definition reify_context (ctx' : context') : context :=
      map.fold (fun ctx x v =>
                  match x with
                  | dvar' y => map.put ctx y v
                  | time_var => ctx
                  end) map.empty ctx'.

    Lemma reify_context_get : forall ctx' y v,
        map.get ctx' (dvar' y) = Some v ->
        map.get (reify_context ctx') y = Some v.
    Proof.
      intros ctx' y v. unfold reify_context.
      apply map.fold_spec.
      - rewrite map.get_empty. discriminate.
      - intros k w m acc Hnone IH Hget.
        destruct k as [y0 | ].
        + destruct (dvar_eq_dec y0 y) as [-> | Hne].
          * rewrite map.get_put_same in Hget. injection Hget as <-.
            apply map.get_put_same.
          * rewrite map.get_put_diff in Hget by congruence.
            rewrite map.get_put_diff by congruence. auto.
        + rewrite map.get_put_diff in Hget by discriminate. auto.
    Qed.

    Lemma reify_context_interp_exprs_aux : forall ctx' es,
        Forall (fun e => forall w, expr.interp ctx' (lower_dexpr e) w ->
                              expr.interp (reify_context ctx') e w) es ->
        forall vs,
          Forall2 (expr.interp ctx') (map lower_dexpr es) vs ->
          Forall2 (expr.interp (reify_context ctx')) es vs.
    Proof.
      induction 1; cbn; intros vs H2; inversion H2; subst; constructor; auto.
    Qed.

    Lemma reify_context_interp_expr : forall ctx' e w,
        expr.interp ctx' (lower_dexpr e) w ->
        expr.interp (reify_context ctx') e w.
    Proof.
      intros ctx' e. induction e using expr.expr_ind; intros w Hi.
      - cbn in Hi. inversion Hi; subst.
        constructor. apply reify_context_get. assumption.
      - cbn in Hi. inversion Hi; subst.
        econstructor; [ | eassumption ].
        apply reify_context_interp_exprs_aux; assumption.
    Qed.

    Lemma reify_context_interp_exprs : forall ctx' es vs,
        Forall2 (expr.interp ctx') (map lower_dexpr es) vs ->
        Forall2 (expr.interp (reify_context ctx')) es vs.
    Proof.
      induction es; cbn; intros vs H; inversion H; subst; constructor; auto.
      apply reify_context_interp_expr. assumption.
    Qed.


    (* ===== Correctness criteria =====

       A global fact derived at timestamp [ts] by the Datalog program
       corresponds to the same fact in the IR's database at step [ts]. *)

    Lemma lower_dprog_sound :
      forall (var_ar : list nat) aux (pr : dprog),
        dprog_wf var_ar aux pr ->
        forall (g : global_rel) (us : list dvalue) (ts : nat),
          program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' g;
                            normal_fact.args := DVNat ts :: us |}) ->
          dprog_impl pr ts (mk_fact (glob_rel g) us).
    Admitted.

    Lemma lower_dprog_complete :
      forall (var_ar : list nat) aux (pr : dprog),
        dprog_wf var_ar aux pr ->
        forall (g : global_rel) (us : list dvalue) (ts : nat),
          dprog_impl pr ts (mk_fact (glob_rel g) us) ->
          program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' g;
                            normal_fact.args := DVNat ts :: us |}).
    Admitted.

  End WithIRContext.
End WithContext'.
