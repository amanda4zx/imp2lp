From imp2lp.withvarSet Require Import Intermediate Utils.
From Stdlib Require Import List String ZArith Lia.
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
Definition ir_fact := @fact.fact Intermediate.rel dvalue.
Definition ir_normal_fact := @normal_fact.normal_fact Intermediate.rel dvalue.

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



    (* Inverting an interpreted lowered clause: the timestamp column comes
       first, and the remaining columns are the IR clause's arguments read in
       the reified context. *)
    Lemma lower_clause_interp_inv : forall b x ctx' c nf,
        clause.interp ctx' (lower_clause b x c) nf ->
        exists tv ws,
          nf.(normal_fact.rel) = lower_rel b x c.(clause.rel) /\
            nf.(normal_fact.args) = tv :: ws /\
            expr.interp ctx' time tv /\
            Forall2 (expr.interp (reify_context ctx')) c.(clause.args) ws.
    Proof.
      intros b x ctx' c nf H. unfold clause.interp in H. destruct H as [Hrel Hargs].
      cbn [lower_clause mk_clause' clause.rel clause.args] in Hrel, Hargs.
      inversion Hargs; subst.
      lazymatch goal with
      | Htv : expr.interp ctx' time ?tv0, Hrest : Forall2 _ (map lower_dexpr _) ?ws0 |- _ =>
          exists tv0, ws0
      end.
      repeat split; try assumption.
      - symmetry. assumption.
      - apply reify_context_interp_exprs. assumption.
    Qed.

    Lemma glob_rel'_inj : forall g g', @eq rel' (glob_rel' g) (glob_rel' g') -> g = g'.
    Proof. intros. injection H. auto. Qed.

    Lemma Forall2_interp_det : forall ctx es vs ws,
        Forall2 (expr.interp ctx) es vs ->
        Forall2 (expr.interp ctx) es ws ->
        vs = ws.
    Proof.
      intros ctx es vs ws Hv. revert ws.
      induction Hv; intros ws Hw; inversion Hw; subst; [ reflexivity | ].
      f_equal; [ eapply expr.interp_det; eassumption | auto ].
    Qed.

    Lemma interp_zero : forall ctx v, expr.interp ctx zero v -> v = DVNat 0.
    Proof.
      intros ctx v H. unfold zero in H. inversion H; subst.
      lazymatch goal with Hargs : Forall2 _ [] _ |- _ => inversion Hargs; subst end.
      cbn in *. congruence.
    Qed.

    Lemma interp_one_plus : forall ctx e v,
        expr.interp ctx (one_plus e) v ->
        exists n, v = DVNat (S n) /\ expr.interp ctx e (DVNat n).
    Proof.
      intros ctx e v H. unfold one_plus in H. inversion H; subst.
      lazymatch goal with Hargs : Forall2 _ [ e ] _ |- _ => inversion Hargs; subst end.
      lazymatch goal with Hrest : Forall2 _ [] _ |- _ => inversion Hrest; subst end.
      lazymatch goal with
      | Hfn : interp_fun _ [ ?w ] = Some _ |- _ =>
          destruct w; cbn in Hfn; try discriminate; injection Hfn as <-
      end.
      eauto.
    Qed.

    (* Global facts of the IR database at time [t], as derived by the target *)
    Definition glob_at (P : program) (t : nat) (f : ir_fact) : Prop :=
      match f with
      | fact.normal nf =>
          match nf.(normal_fact.rel) with
          | glob_rel g =>
              program.interp P (fun _ => False)
                (fact.normal {| normal_fact.rel := glob_rel' g;
                                normal_fact.args := DVNat t :: nf.(normal_fact.args) |})
          | aux_rel _ => False
          end
      | fact.meta _ => False
      end.

    Definition reify_rel' (r : rel') : Intermediate.rel :=
      match r with
      | glob_rel' g => glob_rel g
      | aux_rel' _ _ a => aux_rel a
      end.

    Definition reify_nf (nf : @normal_fact.normal_fact rel' dvalue) : ir_normal_fact :=
      {| normal_fact.rel := reify_rel' nf.(normal_fact.rel);
         normal_fact.args := tl nf.(normal_fact.args) |}.

    (* A derivation of an auxiliary fact at time [t] is a derivation inside the
       corresponding module, from the global facts available at time [t]. *)
    Lemma lower_rules_sound : forall var_ar aux pr,
        dprog_wf var_ar aux pr ->
        forall f,
          program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False) f ->
          match f with
          | fact.normal nf =>
              match nf.(normal_fact.rel) with
              | aux_rel' b x a =>
                  match nf.(normal_fact.args) with
                  | DVNat t :: vs =>
                      match module_of pr b x with
                      | Some m =>
                          program.interp m
                            (glob_at (tgt_program (lower_dprog var_ar pr)) t)
                            (mk_fact (aux_rel a) vs)
                      | None => True
                      end
                  | _ => True
                  end
              | glob_rel' _ => True
              end
          | fact.meta _ => True
          end.
    Proof.
      intros var_ar aux pr Hwf f Hd.
      induction Hd as [ x Hq | x l Hstep Hall IH ]; [ contradiction | ].
      destruct Hstep as [nf hyps Hex | mf hyps Hex ];
        [ | cbn in Hex; inversion Hex ].
      destruct (normal_fact.rel nf) as [ g | b x0 a ] eqn:Erel; [ exact I | ].
      destruct (normal_fact.args nf) as [ | [ t | | | ] vs ] eqn:Eargs; try exact I.
      destruct (module_of pr b x0) as [ m | ] eqn:Emod; [ | exact I ].
      (* find the module rule that concluded this fact *)
      rewrite Exists_exists in Hex. destruct Hex as [rl [Hin Hi]].
      cbn [tgt_program program.rules] in Hin.
      pose proof (concl_aux_is_module_rule _ _ _ _ _ _ _ _ _ Hwf Hin Hi Erel)
        as [m' [rl0 [Emod' [Hin0 ->]]]].
      assert (m' = m) by congruence. subst m'.
      (* the module rule has one conclusion *)
      assert (Hmwf : concl_aux_arity_ok (aux b x0) rl0).
      { destruct Hwf as [_ Hblk].
        unfold module_of in Emod.
        destruct (nth_error (dprog_blks pr) b) as [blk | ] eqn:Eblk; [ | discriminate ].
        specialize (Hblk _ _ Eblk). destruct Hblk as [Hlen [Hasgn Hflow]].
        destruct x0 as [i | ].
        - destruct (nth_error var_ar i) as [n | ] eqn:En.
          + specialize (Hasgn _ _ _ Emod En). destruct Hasgn as [[Hmwf _] _].
            rewrite Forall_forall in Hmwf. apply Hmwf. assumption.
          + exfalso.
            assert (Hlt : i < List.length (dblock_asgns blk))
              by (apply nth_error_Some; congruence).
            apply nth_error_None in En. lia.
        - destruct (dblock_fl blk) as [ | q k1 k2 | ]; try discriminate.
          injection Emod as <-. destruct Hflow as [[Hmwf _] _].
          rewrite Forall_forall in Hmwf. apply Hmwf. assumption. }
      destruct rl0 as [concls hyps0 | ]; cbn in Hmwf; [ | contradiction ].
      destruct concls as [ | c [ | ] ]; cbn in Hmwf; try contradiction.
      destruct c as [crel cargs]. cbn in Hmwf.
      destruct crel as [ g0 | a0 ]; [ contradiction | ].
      (* inspect the target-side derivation of this rule *)
      apply rule_impl_interp_inv in Hi.
      destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]].
      apply lower_clause_interp_inv in Hc.
      destruct Hc as [tv [ws [Hcrel [Hcargs [Htime Hcvals]]]]].
      cbn [clause.rel clause.args lower_rel] in Hcrel, Hcvals.
      assert (Ha : a0 = a).
      { assert (Heq : @eq rel' (aux_rel' b x0 a0) (aux_rel' b x0 a))
          by (etransitivity; [ symmetry; exact Hcrel | exact Erel ]).
        apply aux_rel'_inj in Heq. destruct Heq as [_ [_ H]]. exact H. }
      subst a0.
      assert (Htv : tv = DVNat t /\ ws = vs).
      { rewrite Eargs in Hcargs. injection Hcargs as <- <-. auto. }
      destruct Htv as [-> ->].
      (* the hypotheses: IR clauses interpreted in the reified context *)
      apply Forall2_map_l_inv in Hhyps.
      assert (Hboth :
               Forall2 (clause.interp (reify_context ctx')) hyps0 (map reify_nf fs0) /\
                 Forall (program.interp m
                           (glob_at (tgt_program (lower_dprog var_ar pr)) t))
                   (map fact.normal (map reify_nf fs0))).
      { clear Hmwf Hcvals Hcrel Hcargs Erel Eargs Hin Hin0. revert IH Hall.
        induction Hhyps as [ | hc nf' hyps1 fs1 Hhc Hrest IHrest ];
          cbn; intros IH Hall; [ split; constructor | ].
        inversion IH as [ | ? ? IHhd IHtl ]; subst.
        inversion Hall as [ | ? ? Hallhd Halltl ]; subst.
        specialize (IHrest IHtl Halltl). destruct IHrest as [Hc1 Hc2].
        destruct hc as [hcrel hcargs]. destruct nf' as [nfrel nfargs].
        apply lower_clause_interp_inv in Hhc.
        destruct Hhc as [tv' [ws' [Hrel' [Hargs' [Htime' Hvals']]]]].
        cbn [normal_fact.rel normal_fact.args clause.rel clause.args] in Hrel', Hargs', Hvals'.
        subst nfrel nfargs.
        assert (tv' = DVNat t) by (eapply expr.interp_det; eassumption). subst tv'.
        cbn [normal_fact.rel normal_fact.args] in IHhd.
        split.
        - constructor; [ | assumption ].
          unfold clause.interp, reify_nf.
          cbn [normal_fact.rel normal_fact.args clause.rel clause.args tl].
          destruct hcrel as [ g1 | a1 ]; cbn [lower_rel reify_rel'];
            split; solve [ reflexivity | assumption ].
        - constructor; [ | assumption ].
          unfold reify_nf.
          cbn [normal_fact.rel normal_fact.args tl].
          destruct hcrel as [ g1 | a1 ]; cbn [lower_rel reify_rel'] in *.
          + apply pftree.leaf.
            cbn [glob_at normal_fact.rel normal_fact.args]. exact Hallhd.
          + rewrite Emod in IHhd. exact IHhd. }
      destruct Hboth as [Hclauses Hderivs].
      eapply pftree.step with (l := map fact.normal (map reify_nf fs0)).
      - apply program.rule_step. rewrite Exists_exists.
        exists (rule.impl [ {| clause.rel := aux_rel a; clause.args := cargs |} ] hyps0).
        split; [ exact Hin0 | ].
        apply rule.interp_impl with (ctx := reify_context ctx').
        + apply Exists_cons_hd. unfold clause.interp.
          cbn [clause.rel clause.args normal_fact.rel normal_fact.args mk_fact].
          split; [ reflexivity | assumption ].
        + assumption.
      - assumption.
    Qed.
    Lemma interp_blit : forall ctx bb v,
        expr.interp ctx (expr.app (fnB (fn_BLit bb)) []) v -> v = DVBool bb.
    Proof.
      intros ctx bb v H. inversion H; subst.
      lazymatch goal with Hargs : Forall2 _ [] _ |- _ => inversion Hargs; subst end.
      cbn in *. congruence.
    Qed.

    Lemma mk_clause_interp_inv : forall ctx R e1 es nf,
        clause.interp ctx (mk_clause' R (e1 :: es)) nf ->
        exists v vs,
          nf.(normal_fact.rel) = R /\
            nf.(normal_fact.args) = v :: vs /\
            expr.interp ctx e1 v /\
            Forall2 (expr.interp ctx) es vs.
    Proof.
      intros ctx R e1 es nf H. unfold clause.interp in H. destruct H as [Hrel Hargs].
      cbn [mk_clause' clause.rel clause.args] in Hrel, Hargs.
      inversion Hargs; subst.
      lazymatch goal with
      | H1 : expr.interp ctx e1 ?v, H2 : Forall2 (expr.interp ctx) es ?vs |- _ =>
          exists v, vs
      end.
      repeat split; try assumption.
      all: symmetry; assumption.
    Qed.

    Lemma init_rule_interp_inv : forall rl0 nf l,
        match rl0 with
        | rule.impl [ concl ] [] =>
            match concl.(clause.rel) with
            | glob_rel _ => True
            | aux_rel _ => False
            end
        | _ => False
        end ->
        rule.interp (lower_init_rule rl0) nf l ->
        exists c g0 vs ctx',
          rl0 = rule.impl [ c ] [] /\
            c.(clause.rel) = glob_rel g0 /\
            nf.(normal_fact.rel) = glob_rel' g0 /\
            nf.(normal_fact.args) = DVNat 0 :: vs /\
            Forall2 (expr.interp (reify_context ctx')) c.(clause.args) vs /\
            l = [].
    Proof.
      intros rl0 nf l Hwf Hi.
      destruct rl0 as [concls hyps | ]; cbn in Hwf, Hi; [ | contradiction ].
      destruct concls as [ | c [ | ] ]; cbn in Hwf, Hi; try contradiction.
      destruct hyps; cbn in Hwf, Hi; [ | contradiction ].
      destruct c as [crel cargs]. cbn in Hwf.
      destruct crel as [ g0 | a0 ]; [ | contradiction ].
      apply rule_impl_interp_inv in Hi.
      destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]].
      inversion Hhyps; subst. cbn [map].
      unfold clause.interp in Hc. destruct Hc as [Hrel Hargs].
      cbn [lower_init_clause mk_clause' clause.rel clause.args lower_rel] in Hrel, Hargs.
      inversion Hargs; subst.
      lazymatch goal with
      | Hz : expr.interp ctx' zero ?tv, Hrest : Forall2 _ (map lower_dexpr cargs) ?ws |- _ =>
          apply interp_zero in Hz; subst tv;
          exists {| clause.rel := glob_rel g0; clause.args := cargs |}, g0, ws, ctx'
      end.
      cbn [clause.rel clause.args].
      repeat split; try reflexivity; [ symmetry; assumption | ].
      apply reify_context_interp_exprs. assumption.
    Qed.

    Lemma lower_dprog_sound :
      forall (var_ar : list nat) aux (pr : dprog),
        dprog_wf var_ar aux pr ->
        forall (g : global_rel) (us : list dvalue) (ts : nat),
          program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' g;
                            normal_fact.args := DVNat ts :: us |}) ->
          dprog_impl pr ts (mk_fact (glob_rel g) us).
    Proof.
      intros var_ar aux pr Hwf g us ts. revert g us.
      induction ts as [ | ts IHts ]; intros g us Hd;
        (apply pftree.invert in Hd; destruct Hd as [ [] | [l [Hstep Hall]] ]);
        inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst;
        try (cbn in Hex; inversion Hex; fail);
        rewrite Exists_exists in Hex; destruct Hex as [rl [Hin Hi]];
        cbn [tgt_program program.rules] in Hin;
        pose proof Hin as Hin'; apply in_lower_dprog in Hin';
        destruct Hin' as [ [rl0 [Hin0 ->]] | [b [blk [Hblk Hcases]]] ].
      - (* time 0, an init rule *)
        destruct Hwf as [Hinit _].
        unfold init_module_wf in Hinit. destruct Hinit as [Hinit _].
        rewrite Forall_forall in Hinit. specialize (Hinit _ Hin0).
        assert (Hshape :
                 match rl0 with
                 | rule.impl [ concl ] [] =>
                     match concl.(clause.rel) with
                     | glob_rel _ => True
                     | aux_rel _ => False
                     end
                 | _ => False
                 end).
        { destruct rl0 as [concls0 hyps0 | ]; cbn in Hinit |- *; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; cbn in Hinit |- *; try contradiction.
          destruct hyps0; cbn in Hinit |- *; [ | contradiction ].
          destruct c0 as [crel0 cargs0]; cbn in Hinit |- *.
          destruct crel0; [ exact I | contradiction ]. }
        pose proof (init_rule_interp_inv _ _ _ Hshape Hi)
          as [c [g0 [vs [ctx' [-> [Hcrel [Hnfrel [Hnfargs [Hvals ->]]]]]]]]].
        cbn [normal_fact.rel normal_fact.args] in Hnfrel, Hnfargs.
        assert (g0 = g) by (apply glob_rel'_inj; congruence). subst g0.
        assert (vs = us) by (injection Hnfargs; auto). subst vs.
        cbn [dprog_impl dblocks_impl].
        eapply pftree.step with (l := []).
        + apply program.rule_step. rewrite Exists_exists.
          exists (rule.impl [ c ] []). split; [ exact Hin0 | ].
          change (@nil fact) with (map fact.normal (@nil ir_normal_fact)).
          apply rule.interp_impl with (ctx := reify_context ctx').
          * apply Exists_cons_hd. unfold clause.interp.
            cbn [mk_fact normal_fact.rel normal_fact.args].
            split; assumption.
          * constructor.
        + constructor.
      - (* time 0, a block rule: impossible, they conclude at a successor time *)
        exfalso.
        destruct Hcases as [ Hasgn_rule | [ Hmut | Hflow_rule ] ].
        + (* a module rule concludes an auxiliary relation *)
          destruct Hasgn_rule as [x0 [n [m [rl0 [Hn [Hm [Hin0 ->]]]]]]].
          destruct Hwf as [_ Hblkwf]. specialize (Hblkwf _ _ Hblk).
          destruct Hblkwf as [_ [Hasgn _]].
          specialize (Hasgn _ _ _ Hm Hn). destruct Hasgn as [[Hmwf _] _].
          rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
          unfold concl_aux_arity_ok in Hmwf.
          destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
          destruct c0 as [crel0 cargs0]; cbn in Hmwf.
          destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
          apply rule_impl_interp_inv in Hi.
          destruct Hi as [ctx' [fs0 [Hc _]]].
          apply lower_clause_interp_inv in Hc.
          destruct Hc as [tv [ws [Hrel _]]].
          cbn [clause.rel lower_rel normal_fact.rel] in Hrel.
          eapply glob_aux_disj. exact Hrel.
        + (* the update rule concludes at a successor time *)
          destruct Hmut as [x0 [n [Hn ->]]].
          apply rule_impl_interp_inv in Hi.
          destruct Hi as [ctx' [fs0 [Hc _]]].
          unfold clause.interp in Hc. destruct Hc as [_ Hargs].
          cbn [mk_mut_update_rule mk_clause' clause.args] in Hargs.
          inversion Hargs; subst.
          lazymatch goal with
          | Hop : expr.interp ctx' (one_plus time) ?tv |- _ =>
              apply interp_one_plus in Hop; destruct Hop as [n0 [Heq _]];
              discriminate Heq
          end.
        + (* the flow rules conclude at a successor time *)
          destruct blk as [asgns fl]. cbn [dblock_fl] in Hflow_rule.
          destruct fl as [ k | q k1 k2 | ]; cbn [lower_flow] in Hflow_rule.
          * destruct Hflow_rule as [<- | []].
            apply rule_impl_interp_inv in Hi.
            destruct Hi as [ctx' [fs0 [Hc _]]].
            unfold clause.interp in Hc. destruct Hc as [_ Hargs].
            cbn [mk_blk_active_clause mk_clause' clause.args] in Hargs.
            inversion Hargs; subst.
            lazymatch goal with
            | Hop : expr.interp ctx' (one_plus time) ?tv |- _ =>
                apply interp_one_plus in Hop; destruct Hop as [n0 [Heq _]];
                discriminate Heq
            end.
          * apply in_app_or in Hflow_rule. destruct Hflow_rule as [Hin1 | Hin1].
            -- rewrite in_map_iff in Hin1. destruct Hin1 as [rl0 [<- Hin1]].
               destruct Hwf as [_ Hblkwf]. specialize (Hblkwf _ _ Hblk).
               destruct Hblkwf as [_ [_ Hflowwf]]. cbn [dblock_fl] in Hflowwf.
               destruct Hflowwf as [[Hmwf _] _].
               rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin1).
               unfold concl_aux_arity_ok in Hmwf.
               destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi; [ | contradiction ].
               destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
               destruct c0 as [crel0 cargs0]; cbn in Hmwf.
               destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
               apply rule_impl_interp_inv in Hi.
               destruct Hi as [ctx' [fs0 [Hc _]]].
               apply lower_clause_interp_inv in Hc.
               destruct Hc as [tv [ws [Hrel _]]].
               cbn [clause.rel lower_rel normal_fact.rel] in Hrel.
               eapply glob_aux_disj. exact Hrel.
            -- cbn in Hin1. destruct Hin1 as [<- | [<- | []]];
                 apply rule_impl_interp_inv in Hi;
                 destruct Hi as [ctx' [fs0 [Hc _]]];
                 unfold clause.interp in Hc; destruct Hc as [_ Hargs];
                 cbn [mk_blk_active_clause mk_clause' clause.args] in Hargs;
                 inversion Hargs; subst;
                 lazymatch goal with
                 | Hop : expr.interp ctx' (one_plus time) ?tv |- _ =>
                     apply interp_one_plus in Hop; destruct Hop as [n0 [Heq _]];
                     discriminate Heq
                 end.
          * destruct Hflow_rule as [<- | []].
            apply rule_impl_interp_inv in Hi.
            destruct Hi as [ctx' [fs0 [Hc _]]].
            unfold clause.interp in Hc. destruct Hc as [_ Hargs].
            cbn [mk_clause' clause.args] in Hargs.
            inversion Hargs; subst.
            lazymatch goal with
            | Hop : expr.interp ctx' (one_plus time) ?tv |- _ =>
                apply interp_one_plus in Hop; destruct Hop as [n0 [Heq _]];
                discriminate Heq
            end.
      - (* time S ts, an init rule: impossible, it concludes at time 0 *)
        exfalso.
        destruct Hwf as [Hinit _].
        unfold init_module_wf in Hinit. destruct Hinit as [Hinit _].
        rewrite Forall_forall in Hinit. specialize (Hinit _ Hin0).
        assert (Hshape :
                 match rl0 with
                 | rule.impl [ concl ] [] =>
                     match concl.(clause.rel) with
                     | glob_rel _ => True
                     | aux_rel _ => False
                     end
                 | _ => False
                 end).
        { destruct rl0 as [concls0 hyps0 | ]; cbn in Hinit |- *; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; cbn in Hinit |- *; try contradiction.
          destruct hyps0; cbn in Hinit |- *; [ | contradiction ].
          destruct c0 as [crel0 cargs0]; cbn in Hinit |- *.
          destruct crel0; [ exact I | contradiction ]. }
        pose proof (init_rule_interp_inv _ _ _ Hshape Hi)
          as [c [g0 [vs [ctx' [-> [Hcrel [Hnfrel [Hnfargs _]]]]]]]].
        cbn [normal_fact.args] in Hnfargs. discriminate.
      - (* time S ts, a block rule *)
        destruct Hcases as [ Hasgn_rule | [ Hmut | Hflow_rule ] ].
        + (* a module rule concludes an auxiliary relation: impossible here *)
          exfalso.
          destruct Hasgn_rule as [x0 [n [m [rl0 [Hn [Hm [Hin0 ->]]]]]]].
          destruct Hwf as [_ Hblkwf]. specialize (Hblkwf _ _ Hblk).
          destruct Hblkwf as [_ [Hasgn _]].
          specialize (Hasgn _ _ _ Hm Hn). destruct Hasgn as [[Hmwf _] _].
          rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
          unfold concl_aux_arity_ok in Hmwf.
          destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
          destruct c0 as [crel0 cargs0]; cbn in Hmwf.
          destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
          apply rule_impl_interp_inv in Hi.
          destruct Hi as [ctx' [fs0 [Hc _]]].
          apply lower_clause_interp_inv in Hc.
          destruct Hc as [tv [ws [Hrel _]]].
          cbn [clause.rel lower_rel normal_fact.rel] in Hrel.
          eapply glob_aux_disj. exact Hrel.
        + (* the update rule for a mutable variable *)
          destruct Hmut as [x0 [n [Hn ->]]].
          apply rule_impl_interp_inv in Hi.
          destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]].
          unfold clause.interp in Hc. destruct Hc as [Hrel Hargs].
          cbn [mk_mut_update_rule mk_clause' clause.rel clause.args
                 normal_fact.rel normal_fact.args] in Hrel, Hargs.
          assert (g = mut_rel x0) by (symmetry; apply glob_rel'_inj; exact Hrel).
          subst g.
          (* conclusion: mut_x at the successor time *)
          inversion Hargs; subst.
          lazymatch goal with
          | Hop : expr.interp ctx' (one_plus time) _ |- _ =>
              apply interp_one_plus in Hop; destruct Hop as [t [Heqt Htime]];
              injection Heqt as Heqt; subst t
          end.
          lazymatch goal with
          | Hvals : Forall2 (expr.interp ctx') (mut_args n) us |- _ =>
              pose proof Hvals as Hvalsc
          end.
          (* the two hypotheses of the update rule *)
          inversion Hhyps; subst.
          lazymatch goal with
          | Hca : clause.interp ctx' (mk_clause' (aux_rel' b (Some x0) 0) _) ?nfa,
            Hrest : Forall2 _ [ mk_blk_active_clause b time ] ?fsb |- _ =>
              apply mk_clause_interp_inv in Hca;
              destruct Hca as [ta [wsa [Hrela [Hargsa [Hta Hvalsa]]]]];
              inversion Hrest; subst
          end.
          lazymatch goal with
          | Hcb : clause.interp ctx' (mk_blk_active_clause b time) ?nfb |- _ =>
              unfold mk_blk_active_clause in Hcb;
              apply mk_clause_interp_inv in Hcb;
              destruct Hcb as [tb [wsb [Hrelb [Hargsb [Htb Hvalsb]]]]];
              inversion Hvalsb; subst
          end.
          assert (ta = DVNat ts) by (eapply expr.interp_det; eassumption).
          assert (tb = DVNat ts) by (eapply expr.interp_det; eassumption).
          subst ta tb.
          assert (wsa = us) by (eapply Forall2_interp_det; eassumption). subst wsa.
          inversion Hall as [ | ? ? Hda Hrest3 ]; subst.
          inversion Hrest3 as [ | ? ? Hdb _ ]; subst.
          (* the module that computes this variable *)
          pose proof Hwf as Hwf'. destruct Hwf' as [_ Hblkwf].
          pose proof Hblkwf as Hblkwf'. specialize (Hblkwf' _ _ Hblk).
          destruct Hblkwf' as [Hlen _].
          destruct (nth_error (dblock_asgns blk) x0) as [m | ] eqn:Em.
          2:{ exfalso. apply nth_error_None in Em.
              assert (x0 < List.length var_ar)
                by (apply nth_error_Some; congruence). lia. }
          pose proof (lower_rules_sound _ _ _ Hwf _ Hda) as Hmod.
          lazymatch type of Hda with
          | pftree _ _ (fact.normal ?nfa) =>
              destruct nfa as [nfarel nfaargs]
          end.
          cbn [normal_fact.rel normal_fact.args] in Hrela, Hargsa, Hmod.
          subst nfarel nfaargs.
          cbn [normal_fact.rel normal_fact.args] in Hmod.
          unfold module_of in Hmod. rewrite Hblk, Em in Hmod.
          (* the block was active at [ts] *)
          lazymatch type of Hdb with
          | pftree _ _ (fact.normal ?nfb) =>
              destruct nfb as [nfbrel nfbargs]
          end.
          cbn [normal_fact.rel normal_fact.args] in Hrelb, Hargsb.
          subst nfbrel nfbargs.
          pose proof (IHts (blk_rel b) [] Hdb) as Hblkfact.
          (* assemble the IR step *)
          cbn [dprog_impl dblocks_impl] in *.
          exists b, blk. split; [ exact Hblkfact | split; [ exact Hblk | right ] ].
          unfold mk_asgns_db. exists x0, m, us. split; [ exact Em | ].
          split; [ | reflexivity ].
          eapply pftree.weaken_hyp; [ exact Hmod | ].
          intros f Hf. destruct f as [nf0 | mf0]; cbn [glob_at] in Hf;
            [ | contradiction ].
          destruct nf0 as [r0 args0].
          cbn [normal_fact.rel normal_fact.args] in Hf.
          destruct r0 as [g0 | a0]; [ | contradiction ].
          apply IHts in Hf. exact Hf.
        + (* the flow rules *)
          destruct blk as [asgns fl]. cbn [dblock_fl] in Hflow_rule |- *.
          destruct fl as [ k | q k1 k2 | ]; cbn [lower_flow] in Hflow_rule.
          * (* goto *)
            destruct Hflow_rule as [<- | []].
            apply rule_impl_interp_inv in Hi.
            destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]].
            unfold mk_blk_active_clause in Hc.
            apply mk_clause_interp_inv in Hc.
            destruct Hc as [v [vs [Hrel [Hargs [Hv Hvs]]]]].
            cbn [normal_fact.rel normal_fact.args] in Hrel, Hargs.
            inversion Hvs; subst.
            apply interp_one_plus in Hv. destruct Hv as [t [Heqt Htime]].
            injection Hargs as Hargs1 Hargs2. subst.
            injection Heqt as Heqt. subst t.
            inversion Hhyps; subst.
            lazymatch goal with
            | Hcb : clause.interp ctx' (mk_blk_active_clause b time) ?nfb,
              Hr : Forall2 _ [] _ |- _ =>
                unfold mk_blk_active_clause in Hcb;
                apply mk_clause_interp_inv in Hcb;
                destruct Hcb as [tb [wsb [Hrelb [Hargsb [Htb Hvalsb]]]]];
                inversion Hvalsb; subst; inversion Hr; subst
            end.
            assert (tb = DVNat ts) by (eapply expr.interp_det; eassumption).
            subst tb.
            inversion Hall as [ | ? ? Hdb _ ]; subst.
            lazymatch type of Hdb with
            | pftree _ _ (fact.normal ?nfb) => destruct nfb as [nfbrel nfbargs]
            end.
            cbn [normal_fact.rel normal_fact.args] in Hrelb, Hargsb.
            subst nfbrel nfbargs.
            pose proof (IHts (blk_rel b) [] Hdb) as Hblkfact.
            cbn [dprog_impl dblocks_impl] in *.
            exists b, {| dblock_asgns := asgns; dblock_fl := DFGoto k |}.
            split; [ exact Hblkfact | split; [ exact Hblk | left ] ].
            cbn [mk_flow_db dblock_fl].
            assert (g = blk_rel k) by (apply glob_rel'_inj; exact Hrel).
            subst g. reflexivity.
          * (* conditional *)
            apply in_app_or in Hflow_rule. destruct Hflow_rule as [Hin1 | Hin1].
            -- (* a rule of the condition module concludes an auxiliary relation *)
               exfalso.
               rewrite in_map_iff in Hin1. destruct Hin1 as [rl0 [<- Hin1]].
               pose proof Hwf as Hwf'. destruct Hwf' as [_ Hblkwf].
               specialize (Hblkwf _ _ Hblk).
               destruct Hblkwf as [_ [_ Hflowwf]]. cbn [dblock_fl] in Hflowwf.
               destruct Hflowwf as [[Hmwf _] _].
               rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin1).
               unfold concl_aux_arity_ok in Hmwf.
               destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi; [ | contradiction ].
               destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
               destruct c0 as [crel0 cargs0]; cbn in Hmwf.
               destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
               apply rule_impl_interp_inv in Hi.
               destruct Hi as [ctx' [fs0 [Hc _]]].
               apply lower_clause_interp_inv in Hc.
               destruct Hc as [tv [ws [Hrel _]]].
               cbn [clause.rel lower_rel normal_fact.rel] in Hrel.
               eapply glob_aux_disj. exact Hrel.
            -- (* one of the two branch rules *)
               pose proof Hwf as Hwf'. destruct Hwf' as [_ Hblkwf].
               pose proof Hblkwf as Hblkwf2. specialize (Hblkwf2 _ _ Hblk).
               destruct Hblkwf2 as [_ [_ Hflowwf]]. cbn [dblock_fl] in Hflowwf.
               cbn in Hin1.
               destruct Hin1 as [<- | [<- | []]];
                 (apply rule_impl_interp_inv in Hi;
                  destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]];
                  unfold mk_blk_active_clause in Hc;
                  apply mk_clause_interp_inv in Hc;
                  destruct Hc as [v [vs [Hrel [Hargs [Hv Hvs]]]]];
                  cbn [normal_fact.rel normal_fact.args] in Hrel, Hargs;
                  inversion Hvs; subst;
                  apply interp_one_plus in Hv; destruct Hv as [t [Heqt Htime]];
                  injection Hargs as Hargs1 Hargs2; subst;
                  injection Heqt as Heqt; subst t;
                  inversion Hhyps; subst).
               ++ lazymatch goal with
                  | Hcb : clause.interp ctx' (mk_blk_active_clause b time) _,
                    Hr : Forall2 _ [ mk_clause' (aux_rel' b None 0) _ ] _ |- _ =>
                      unfold mk_blk_active_clause in Hcb;
                      apply mk_clause_interp_inv in Hcb;
                      destruct Hcb as [tb [wsb [Hrelb [Hargsb [Htb Hvalsb]]]]];
                      inversion Hvalsb; subst;
                      inversion Hr; subst
                  end.
                  lazymatch goal with
                  | Hca : clause.interp ctx' (mk_clause' (aux_rel' b None 0) _) _,
                    Hr2 : Forall2 _ [] _ |- _ =>
                      apply mk_clause_interp_inv in Hca;
                      destruct Hca as [ta [wsa [Hrela [Hargsa [Hta Hvalsa]]]]];
                      inversion Hr2; subst
                  end.
                  inversion Hvalsa; subst.
                  lazymatch goal with
                  | Hb : expr.interp ctx' (expr.app (fnB (fn_BLit _)) []) _ |- _ =>
                      apply interp_blit in Hb; subst
                  end.
                  lazymatch goal with Hn : Forall2 _ [] _ |- _ => inversion Hn; subst end.
                  assert (ta = DVNat ts) by (eapply expr.interp_det; eassumption).
                  assert (tb = DVNat ts) by (eapply expr.interp_det; eassumption).
                  subst ta tb.
                  inversion Hall as [ | ? ? Hdb Hrest4 ]; subst.
                  inversion Hrest4 as [ | ? ? Hda _ ]; subst.
                  lazymatch type of Hdb with
                  | pftree _ _ (fact.normal ?nfb) => destruct nfb as [nfbrel nfbargs]
                  end.
                  lazymatch type of Hda with
                  | pftree _ _ (fact.normal ?nfa) => destruct nfa as [nfarel nfaargs]
                  end.
                  cbn [normal_fact.rel normal_fact.args] in Hrelb, Hargsb, Hrela, Hargsa.
                  subst nfbrel nfbargs nfarel nfaargs.
                  pose proof (IHts (blk_rel b) [] Hdb) as Hblkfact.
                  pose proof (lower_rules_sound _ _ _ Hwf _ Hda) as Hmod.
                  cbn [normal_fact.rel normal_fact.args] in Hmod.
                  unfold module_of in Hmod. rewrite Hblk in Hmod.
                  cbn [dblock_fl] in Hmod.
                  cbn [dprog_impl dblocks_impl] in *.
                  exists b, {| dblock_asgns := asgns; dblock_fl := DFIf q k1 k2 |}.
                  split; [ exact Hblkfact | split; [ exact Hblk | left ] ].
                  cbn [mk_flow_db dblock_fl]. left.
                  split.
                  ** eapply pftree.weaken_hyp; [ exact Hmod | ].
                     intros f Hf. destruct f as [nf0 | mf0]; cbn [glob_at] in Hf;
                       [ | contradiction ].
                     destruct nf0 as [r0 args0].
                     cbn [normal_fact.rel normal_fact.args] in Hf.
                     destruct r0 as [g0 | a0]; [ | contradiction ].
                     apply IHts in Hf. exact Hf.
                  ** assert (g = blk_rel k1) by (apply glob_rel'_inj; exact Hrel).
                     subst g. reflexivity.
               ++ lazymatch goal with
                  | Hcb : clause.interp ctx' (mk_blk_active_clause b time) _,
                    Hr : Forall2 _ [ mk_clause' (aux_rel' b None 0) _ ] _ |- _ =>
                      unfold mk_blk_active_clause in Hcb;
                      apply mk_clause_interp_inv in Hcb;
                      destruct Hcb as [tb [wsb [Hrelb [Hargsb [Htb Hvalsb]]]]];
                      inversion Hvalsb; subst;
                      inversion Hr; subst
                  end.
                  lazymatch goal with
                  | Hca : clause.interp ctx' (mk_clause' (aux_rel' b None 0) _) _,
                    Hr2 : Forall2 _ [] _ |- _ =>
                      apply mk_clause_interp_inv in Hca;
                      destruct Hca as [ta [wsa [Hrela [Hargsa [Hta Hvalsa]]]]];
                      inversion Hr2; subst
                  end.
                  inversion Hvalsa; subst.
                  lazymatch goal with
                  | Hb : expr.interp ctx' (expr.app (fnB (fn_BLit _)) []) _ |- _ =>
                      apply interp_blit in Hb; subst
                  end.
                  lazymatch goal with Hn : Forall2 _ [] _ |- _ => inversion Hn; subst end.
                  assert (ta = DVNat ts) by (eapply expr.interp_det; eassumption).
                  assert (tb = DVNat ts) by (eapply expr.interp_det; eassumption).
                  subst ta tb.
                  inversion Hall as [ | ? ? Hdb Hrest4 ]; subst.
                  inversion Hrest4 as [ | ? ? Hda _ ]; subst.
                  lazymatch type of Hdb with
                  | pftree _ _ (fact.normal ?nfb) => destruct nfb as [nfbrel nfbargs]
                  end.
                  lazymatch type of Hda with
                  | pftree _ _ (fact.normal ?nfa) => destruct nfa as [nfarel nfaargs]
                  end.
                  cbn [normal_fact.rel normal_fact.args] in Hrelb, Hargsb, Hrela, Hargsa.
                  subst nfbrel nfbargs nfarel nfaargs.
                  pose proof (IHts (blk_rel b) [] Hdb) as Hblkfact.
                  pose proof (lower_rules_sound _ _ _ Hwf _ Hda) as Hmod.
                  cbn [normal_fact.rel normal_fact.args] in Hmod.
                  unfold module_of in Hmod. rewrite Hblk in Hmod.
                  cbn [dblock_fl] in Hmod.
                  cbn [dprog_impl dblocks_impl] in *.
                  exists b, {| dblock_asgns := asgns; dblock_fl := DFIf q k1 k2 |}.
                  split; [ exact Hblkfact | split; [ exact Hblk | left ] ].
                  cbn [mk_flow_db dblock_fl]. right.
                  split.
                  ** eapply pftree.weaken_hyp; [ exact Hmod | ].
                     intros f Hf. destruct f as [nf0 | mf0]; cbn [glob_at] in Hf;
                       [ | contradiction ].
                     destruct nf0 as [r0 args0].
                     cbn [normal_fact.rel normal_fact.args] in Hf.
                     destruct r0 as [g0 | a0]; [ | contradiction ].
                     apply IHts in Hf. exact Hf.
                  ** assert (g = blk_rel k2) by (apply glob_rel'_inj; exact Hrel).
                     subst g. reflexivity.

          * (* return *)
            destruct Hflow_rule as [<- | []].
            apply rule_impl_interp_inv in Hi.
            destruct Hi as [ctx' [fs0 [Hc [Hhyps ->]]]].
            apply mk_clause_interp_inv in Hc.
            destruct Hc as [v [vs [Hrel [Hargs [Hv Hvs]]]]].
            cbn [normal_fact.rel normal_fact.args] in Hrel, Hargs.
            inversion Hvs; subst.
            apply interp_one_plus in Hv. destruct Hv as [t [Heqt Htime]].
            injection Hargs as Hargs1 Hargs2. subst.
            injection Heqt as Heqt. subst t.
            inversion Hhyps; subst.
            lazymatch goal with
            | Hcb : clause.interp ctx' (mk_blk_active_clause b time) ?nfb,
              Hr : Forall2 _ [] _ |- _ =>
                unfold mk_blk_active_clause in Hcb;
                apply mk_clause_interp_inv in Hcb;
                destruct Hcb as [tb [wsb [Hrelb [Hargsb [Htb Hvalsb]]]]];
                inversion Hvalsb; subst; inversion Hr; subst
            end.
            assert (tb = DVNat ts) by (eapply expr.interp_det; eassumption).
            subst tb.
            inversion Hall as [ | ? ? Hdb _ ]; subst.
            lazymatch type of Hdb with
            | pftree _ _ (fact.normal ?nfb) => destruct nfb as [nfbrel nfbargs]
            end.
            cbn [normal_fact.rel normal_fact.args] in Hrelb, Hargsb.
            subst nfbrel nfbargs.
            pose proof (IHts (blk_rel b) [] Hdb) as Hblkfact.
            cbn [dprog_impl dblocks_impl] in *.
            exists b, {| dblock_asgns := asgns; dblock_fl := DFRet |}.
            split; [ exact Hblkfact | split; [ exact Hblk | left ] ].
            cbn [mk_flow_db dblock_fl].
            assert (g = terminate_rel) by (apply glob_rel'_inj; exact Hrel).
            subst g. reflexivity.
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
