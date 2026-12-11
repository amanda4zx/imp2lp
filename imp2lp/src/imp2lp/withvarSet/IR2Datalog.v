From imp2lp.withvarSet Require Import Intermediate Utils TargetLang.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.
From imp2lp Require Value.

Import ListNotations.

(* Compiler from the structured Datalog IR to plain Datalog: each fact gains a
   timestamp column, and the rules of a block are guarded by "this block is
   active at time t".

   Everything this stage emits is timestamped: a relation records what a source
   variable held at each step rather than its final value, and no rule mentions
   a result relation ([lower_dprog_core_res_free] below).  [ResRules] wraps that
   output in the rules that collect the final values, and [Src2Datalog] composes
   the two -- which is why the program built here is the *core* one
   ([lower_dprog_core]), not the one the compiler ships. *)


Section WithContext'.
  Context {W : Value.Width}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.


  (* ===== Lowering rules ===== *)

  Fixpoint lower_dexpr (e : ir_expr) : expr :=
    match e with
    | expr.var x => expr.var (dvar' x)
    | expr.app f args => expr.app f (List.map lower_dexpr args)
    end.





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

  Definition lower_dprog_core (var_ar : list nat) (pr : dprog) : list rule :=
    List.map lower_init_rule pr.(dprog_init).(program.rules) ++
      lower_dblocks var_ar pr.(dprog_blks).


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

  Lemma lower_dprog_core_impl : forall var_ar pr rl,
      In rl (lower_dprog_core var_ar pr) -> is_impl rl.
  Proof.
    unfold lower_dprog_core. intros var_ar pr rl Hin.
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



  Lemma in_lower_dprog_core : forall var_ar pr rl,
      In rl (lower_dprog_core var_ar pr) ->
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
    intros var_ar pr rl Hin. unfold lower_dprog_core in Hin.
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

  (* Membership of the generated rules, the other way round *)

  Lemma in_lower_dprog_core_init : forall var_ar pr rl0,
      In rl0 pr.(dprog_init).(program.rules) ->
      In (lower_init_rule rl0) (lower_dprog_core var_ar pr).
  Proof.
    intros. unfold lower_dprog_core. apply in_or_app. left.
    apply in_map. assumption.
  Qed.

  Lemma in_lower_dprog_core_block : forall var_ar pr b blk rl,
      nth_error pr.(dprog_blks) b = Some blk ->
      In rl (lower_dblock var_ar b blk) ->
      In rl (lower_dprog_core var_ar pr).
  Proof.
    intros. unfold lower_dprog_core. apply in_or_app. right.
    unfold lower_dblocks. eapply In_apply_with_idx_intro; eassumption.
  Qed.

  Lemma in_lower_dprog_core_asgn : forall var_ar pr b blk x n m rl0,
      nth_error pr.(dprog_blks) b = Some blk ->
      nth_error blk.(dblock_asgns) x = Some m ->
      nth_error var_ar x = Some n ->
      In rl0 m.(program.rules) ->
      In (lower_rule b (Some x) rl0) (lower_dprog_core var_ar pr).
  Proof.
    intros var_ar pr b blk x n m rl0 Hblk Hm Hn Hin.
    eapply in_lower_dprog_core_block; [ eassumption | ].
    unfold lower_dblock. apply in_or_app. left.
    unfold lower_asgns. eapply In_apply_with_idx_intro; [ eassumption | ].
    rewrite Hn. right. apply in_map. assumption.
  Qed.

  Lemma in_lower_dprog_core_mut : forall var_ar pr b blk x n m,
      nth_error pr.(dprog_blks) b = Some blk ->
      nth_error blk.(dblock_asgns) x = Some m ->
      nth_error var_ar x = Some n ->
      In (mk_mut_update_rule b x n) (lower_dprog_core var_ar pr).
  Proof.
    intros var_ar pr b blk x n m Hblk Hm Hn.
    eapply in_lower_dprog_core_block; [ eassumption | ].
    unfold lower_dblock. apply in_or_app. left.
    unfold lower_asgns. eapply In_apply_with_idx_intro; [ eassumption | ].
    rewrite Hn. left. reflexivity.
  Qed.

  Lemma in_lower_dprog_core_flow : forall var_ar pr b blk rl,
      nth_error pr.(dprog_blks) b = Some blk ->
      In rl (lower_flow b blk.(dblock_fl)) ->
      In rl (lower_dprog_core var_ar pr).
  Proof.
    intros. eapply in_lower_dprog_core_block; [ eassumption | ].
    unfold lower_dblock. apply in_or_app. right. assumption.
  Qed.

  Lemma in_lower_dprog_core_cond : forall var_ar pr b blk q k1 k2 rl0,
      nth_error pr.(dprog_blks) b = Some blk ->
      blk.(dblock_fl) = DFIf q k1 k2 ->
      In rl0 q.(program.rules) ->
      In (lower_rule b None rl0) (lower_dprog_core var_ar pr).
  Proof.
    intros var_ar pr b blk q k1 k2 rl0 Hblk Hfl Hin.
    eapply in_lower_dprog_core_flow; [ eassumption | ].
    rewrite Hfl. cbn [lower_flow]. apply in_or_app. left.
    apply in_map. assumption.
  Qed.

  Ltac destruct_goal_rel Erel :=
    lazymatch goal with
    | |- context [ match ?t with
                   | glob_rel _ => _
                   | aux_rel _ => _
                   end ] => destruct t eqn:Erel
    end.

  Lemma concl_aux_is_module_rule : forall var_ar aux pr rl f fs b x a,
      dprog_wf var_ar aux pr ->
      In rl (lower_dprog_core var_ar pr) ->
      rule.interp rl f fs ->
      f.(normal_fact.rel) = aux_rel' b x a ->
      exists m rl0,
        module_of pr b x = Some m /\ In rl0 m.(program.rules) /\ rl = lower_rule b x rl0.
  Proof.
    intros var_ar aux pr rl f fs b x a [Hinit Hblk] Hin Hi Hrel.
    apply in_lower_dprog_core in Hin.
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

  (* ===== Nothing this stage emits mentions a result relation ===== *)

  Lemma lower_clause_res_free : forall b x c, clause_res_free (lower_clause b x c).
  Proof.
    intros b x c. unfold clause_res_free, lower_clause.
    cbn [mk_clause' clause.rel]. destruct (clause.rel c); cbn [lower_rel]; exact I.
  Qed.

  Lemma lower_init_clause_res_free : forall c, clause_res_free (lower_init_clause c).
  Proof.
    intros c. unfold clause_res_free, lower_init_clause.
    cbn [mk_clause' clause.rel]. destruct (clause.rel c); cbn [lower_rel]; exact I.
  Qed.

  (* Nothing the first stage emits mentions a result relation *)
  Lemma lower_dprog_core_res_free : forall var_ar pr,
      Forall rule_res_free (lower_dprog_core var_ar pr).
  Proof.
    intros var_ar pr. rewrite Forall_forall. intros rl Hin.
    apply in_lower_dprog_core in Hin.
    destruct Hin as [ [rl0 [_ ->]] | [b [blk [_ Hcases]]] ].
    - (* an initial-store or program-counter rule *)
      destruct rl0 as [concls hyps | ]; cbn [lower_init_rule].
      + destruct concls as [ | c [ | ] ]; destruct hyps;
          cbn [rule_res_free]; split; try apply Forall_nil.
        apply Forall_cons; [ apply lower_init_clause_res_free | apply Forall_nil ].
      + cbn [rule_res_free]. split; apply Forall_nil.
    - destruct Hcases as [ Hasgn | [ Hmut | Hflow ] ].
      + (* a rule of an assignment's module *)
        destruct Hasgn as [x [n [m [rl0 [_ [_ [_ ->]]]]]]].
        destruct rl0 as [concls hyps | ]; cbn [lower_rule rule_res_free].
        * split; rewrite Forall_map; rewrite Forall_forall;
            intros c _; apply lower_clause_res_free.
        * split; apply Forall_nil.
      + (* the store-update rule *)
        destruct Hmut as [x [n [_ ->]]].
        cbn [mk_mut_update_rule rule_res_free]. split.
        * apply Forall_cons; [ exact I | apply Forall_nil ].
        * apply Forall_cons; [ exact I | ].
          apply Forall_cons; [ exact I | apply Forall_nil ].
      + (* a control-flow rule *)
        destruct (dblock_fl blk) as [ k | q k1 k2 | ]; cbn [lower_flow] in Hflow.
        * destruct Hflow as [ <- | [] ]. cbn [rule_res_free]. split.
          -- apply Forall_cons; [ exact I | apply Forall_nil ].
          -- apply Forall_cons; [ exact I | apply Forall_nil ].
        * apply in_app_or in Hflow. destruct Hflow as [Hflow | Hflow].
          -- apply in_map_iff in Hflow. destruct Hflow as [rl0 [<- _]].
             destruct rl0 as [concls hyps | ]; cbn [lower_rule rule_res_free].
             ++ split; rewrite Forall_map; rewrite Forall_forall;
                  intros c _; apply lower_clause_res_free.
             ++ split; apply Forall_nil.
          -- destruct Hflow as [ <- | [ <- | [] ] ]; cbn [rule_res_free]; split;
               repeat (apply Forall_cons; [ exact I | ]); apply Forall_nil.
        * destruct Hflow as [ <- | [] ]. cbn [rule_res_free]. split.
          -- apply Forall_cons; [ exact I | apply Forall_nil ].
          -- apply Forall_cons; [ exact I | apply Forall_nil ].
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
      (* unreachable: only applied to facts the lowered rules derive, and none
         of them concludes a result relation *)
      | res_rel' x => glob_rel (mut_rel x)
      end.

    Definition reify_nf (nf : @normal_fact.normal_fact rel' dvalue) : ir_normal_fact :=
      {| normal_fact.rel := reify_rel' nf.(normal_fact.rel);
         normal_fact.args := tl nf.(normal_fact.args) |}.

    (* A derivation of an auxiliary fact at time [t] is a derivation inside the
       corresponding module, from the global facts available at time [t]. *)
    Lemma lower_rules_sound : forall var_ar aux pr,
        dprog_wf var_ar aux pr ->
        forall f,
          program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False) f ->
          match f with
          | fact.normal nf =>
              match nf.(normal_fact.rel) with
              | aux_rel' b x a =>
                  match nf.(normal_fact.args) with
                  | DVNat t :: vs =>
                      match module_of pr b x with
                      | Some m =>
                          program.interp m
                            (glob_at (tgt_program (lower_dprog_core var_ar pr)) t)
                            (mk_fact (aux_rel a) vs)
                      | None => True
                      end
                  | _ => True
                  end
              | glob_rel' _ | res_rel' _ => True
              end
          | fact.meta _ => True
          end.
    Proof.
      intros var_ar aux pr Hwf f Hd.
      induction Hd as [ x Hq | x l Hstep Hall IH ]; [ contradiction | ].
      destruct Hstep as [nf hyps Hex | mf hyps Hex ];
        [ | cbn in Hex; inversion Hex ].
      destruct (normal_fact.rel nf) as [ g | b x0 a | y ] eqn:Erel;
        [ exact I | | exact I ].
      destruct (normal_fact.args nf) as [ | [ t | | | | ] vs ] eqn:Eargs; try exact I.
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
                           (glob_at (tgt_program (lower_dprog_core var_ar pr)) t))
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
    (* The other direction: an IR context, with the timestamp bound *)
    Definition lower_context (ctx : context) (t : nat) : context' :=
      map.put (map.fold (fun c y v => map.put c (dvar' y) v) map.empty ctx)
        time_var (DVNat t).

    Lemma lower_context_time : forall ctx t,
        map.get (lower_context ctx t) time_var = Some (DVNat t).
    Proof. intros. unfold lower_context. apply map.get_put_same. Qed.

    Lemma lower_context_get : forall ctx t y v,
        map.get ctx y = Some v ->
        map.get (lower_context ctx t) (dvar' y) = Some v.
    Proof.
      intros ctx t y v Hget. unfold lower_context.
      rewrite map.get_put_diff by discriminate.
      revert Hget.
      apply map.fold_spec.
      - rewrite map.get_empty. discriminate.
      - intros k w m acc Hnone IH Hget.
        destruct (dvar_eq_dec k y) as [-> | Hne].
        + rewrite map.get_put_same in Hget. injection Hget as <-.
          apply map.get_put_same.
        + rewrite map.get_put_diff in Hget by congruence.
          rewrite map.get_put_diff by congruence. auto.
    Qed.

    Lemma lower_context_interp_exprs_aux : forall ctx t es,
        Forall (fun e => forall w, expr.interp ctx e w ->
                            expr.interp (lower_context ctx t) (lower_dexpr e) w) es ->
        forall vs,
          Forall2 (expr.interp ctx) es vs ->
          Forall2 (expr.interp (lower_context ctx t)) (map lower_dexpr es) vs.
    Proof.
      induction 1; cbn; intros vs H2; inversion H2; subst; constructor; auto.
    Qed.

    Lemma lower_context_interp_expr : forall ctx t e w,
        expr.interp ctx e w ->
        expr.interp (lower_context ctx t) (lower_dexpr e) w.
    Proof.
      intros ctx t e. induction e using expr.expr_ind; intros w Hi.
      - inversion Hi; subst. cbn [lower_dexpr].
        constructor. apply lower_context_get. assumption.
      - inversion Hi; subst. cbn [lower_dexpr].
        econstructor; [ | eassumption ].
        apply lower_context_interp_exprs_aux; assumption.
    Qed.

    Lemma lower_context_interp_exprs : forall ctx t es vs,
        Forall2 (expr.interp ctx) es vs ->
        Forall2 (expr.interp (lower_context ctx t)) (map lower_dexpr es) vs.
    Proof.
      induction 1; cbn; constructor; auto.
      apply lower_context_interp_expr. assumption.
    Qed.



    Definition lower_nf (b : nat) (x : option nat) (t : nat)
      (nf : ir_normal_fact) : @normal_fact.normal_fact rel' dvalue :=
      {| normal_fact.rel := lower_rel b x nf.(normal_fact.rel);
         normal_fact.args := DVNat t :: nf.(normal_fact.args) |}.

    Lemma lower_clause_interp_intro : forall b x ctx t c nf,
        clause.interp ctx c nf ->
        clause.interp (lower_context ctx t) (lower_clause b x c) (lower_nf b x t nf).
    Proof.
      intros b x ctx t c nf H. unfold clause.interp in H |- *.
      destruct H as [Hrel Hargs].
      cbn [lower_clause lower_nf mk_clause' clause.rel clause.args
             normal_fact.rel normal_fact.args].
      split; [ f_equal; assumption | ].
      constructor.
      - constructor. apply lower_context_time.
      - apply lower_context_interp_exprs. assumption.
    Qed.

    Lemma lower_clause_interps_intro : forall b x ctx t cs fs,
        Forall2 (clause.interp ctx) cs fs ->
        Forall2 (clause.interp (lower_context ctx t))
          (map (lower_clause b x) cs) (map (lower_nf b x t) fs).
    Proof.
      intros b x ctx t cs fs H. induction H; cbn [map]; constructor;
        auto using lower_clause_interp_intro.
    Qed.

    (* A module derivation from [Q] becomes a target derivation at time [t] *)
    Lemma lower_rules_complete : forall var_ar pr b x m t (Q : ir_fact -> Prop),
        (forall rl0, In rl0 m.(program.rules) ->
                In (lower_rule b x rl0) (lower_dprog_core var_ar pr)) ->
        Forall (fun rl0 => match rl0 with
                        | rule.impl _ _ => True
                        | _ => False
                        end) m.(program.rules) ->
        (forall nf0, Q (fact.normal nf0) ->
                program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
                  (fact.normal (lower_nf b x t nf0))) ->
        forall f, program.interp m Q f ->
          match f with
          | fact.normal nf =>
              program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
                (fact.normal (lower_nf b x t nf))
          | fact.meta _ => True
          end.
    Proof.
      intros var_ar pr b x m t Q Hin Himpl HQ f Hd.
      induction Hd as [ f0 Hq | f0 l Hstep Hall IH ].
      - destruct f0 as [nf0 | mf0]; [ apply HQ; assumption | exact I ].
      - inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst;
          [ | exact I ].
        rewrite Exists_exists in Hex. destruct Hex as [rl0 [Hin0 Hi]].
        rewrite Forall_forall in Himpl. pose proof (Himpl _ Hin0) as Himpl0.
        destruct rl0 as [concls hyps0 | ]; [ | contradiction ].
        inversion Hi as [concls' hyps' ctx nf' fs0 Hconcl Hhyps Heq1 Heq2 | ]; subst.
        eapply pftree.step with (l := map fact.normal (map (lower_nf b x t) fs0)).
        + apply program.rule_step. rewrite Exists_exists.
          exists (lower_rule b x (rule.impl concls hyps0)).
          split; [ apply Hin; assumption | ].
          cbn [lower_rule].
          apply rule.interp_impl with (ctx := lower_context ctx t).
          * rewrite Exists_exists in Hconcl |- *.
            destruct Hconcl as [c [Hc1 Hc2]].
            exists (lower_clause b x c). split; [ apply in_map; assumption | ].
            apply lower_clause_interp_intro. assumption.
          * apply lower_clause_interps_intro. assumption.
        + rewrite Forall_map in IH. rewrite Forall_forall in IH.
          rewrite !Forall_map. rewrite Forall_forall.
          intros nf0 Hin1. apply IH. assumption.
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

    (* Timestamps are numbers: every global fact the lowered rules derive has a
       numeric first column, because the rules that conclude one put either
       [zero] or [one_plus] there. *)
    Lemma core_glob_nat : forall var_ar aux pr g args,
        dprog_wf var_ar aux pr ->
        program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
          (fact.normal {| normal_fact.rel := glob_rel' g;
                          normal_fact.args := args |}) ->
        exists t rest, args = DVNat t :: rest.
    Proof.
      intros var_ar aux pr g args Hwf Hd.
      apply pftree.invert in Hd. destruct Hd as [ [] | [l [Hstep Hall]] ].
      inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst;
        try (cbn in Hex; inversion Hex; fail).
      rewrite Exists_exists in Hex. destruct Hex as [rl [Hin Hi]].
      cbn [tgt_program program.rules] in Hin.
      pose proof Hin as Hin'. apply in_lower_dprog_core in Hin'.
      destruct Hin' as [ [rl0 [Hin0 ->]] | [b [blk [Hblk Hcases]]] ].
      - (* an initial-state rule: the timestamp is the literal zero *)
        destruct Hwf as [Hinit _]. destruct Hinit as [Hinit _].
        rewrite Forall_forall in Hinit. specialize (Hinit _ Hin0).
        destruct rl0 as [concls0 hyps0 | ]; cbn [lower_init_rule] in Hi, Hinit;
          [ | contradiction ].
        destruct concls0 as [ | c0 [ | ] ]; cbn in Hi, Hinit; try contradiction.
        destruct hyps0; cbn in Hi, Hinit; [ | contradiction ].
        apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
        destruct Hc as [_ Hargs].
        cbn [lower_init_clause mk_clause' clause.args normal_fact.args] in Hargs.
        inversion Hargs as [ | ? v ? rest Hhead _ ]; subst.
        apply interp_zero in Hhead. subst v. eauto.
      - destruct Hcases as [ Hasgn | [ Hmut | Hflow ] ].
        + (* a module rule concludes an auxiliary relation, not a global one *)
          exfalso.
          destruct Hasgn as [x0 [n [m [rl0 [Hn [Hm [Hin0 ->]]]]]]].
          destruct Hwf as [_ Hblkwf]. specialize (Hblkwf _ _ Hblk).
          destruct Hblkwf as [_ [Hasgn _]].
          specialize (Hasgn _ _ _ Hm Hn). destruct Hasgn as [[Hmwf _] _].
          rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
          unfold concl_aux_arity_ok in Hmwf.
          destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
          destruct c0 as [crel0 cargs0]; cbn in Hmwf.
          destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
          apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
          destruct Hc as [Hrel _].
          cbn [lower_clause mk_clause' clause.rel lower_rel
                 normal_fact.rel] in Hrel.
          eapply glob_aux_disj. symmetry. exact Hrel.
        + (* the store-update rule: the timestamp is a successor *)
          destruct Hmut as [x0 [n [Hn ->]]].
          apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
          destruct Hc as [_ Hargs].
          cbn [mk_mut_update_rule mk_clause' clause.args normal_fact.args] in Hargs.
          inversion Hargs as [ | ? v ? rest Hhead _ ]; subst.
          apply interp_one_plus in Hhead. destruct Hhead as [n0 [-> _]]. eauto.
        + (* a control-flow rule *)
          destruct (dblock_fl blk) as [ k | q k1 k2 | ] eqn:Efl;
            cbn [lower_flow] in Hflow.
          * destruct Hflow as [ <- | [] ].
            apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
            destruct Hc as [_ Hargs].
            cbn [mk_blk_active_clause mk_clause' clause.args
                   normal_fact.args] in Hargs.
            inversion Hargs as [ | ? v ? rest Hhead _ ]; subst.
            apply interp_one_plus in Hhead. destruct Hhead as [n0 [-> _]]. eauto.
          * apply in_app_or in Hflow. destruct Hflow as [Hflow | Hflow].
            -- (* a rule of the branch condition's module *)
               exfalso.
               apply in_map_iff in Hflow. destruct Hflow as [rl0 [<- Hin0]].
               destruct Hwf as [_ Hblkwf]. specialize (Hblkwf _ _ Hblk).
               destruct Hblkwf as [_ [_ Hcond]]. rewrite Efl in Hcond.
               destruct Hcond as [[Hmwf _] _].
               rewrite Forall_forall in Hmwf. specialize (Hmwf _ Hin0).
               unfold concl_aux_arity_ok in Hmwf.
               destruct rl0 as [concls0 hyps1 | ]; cbn in Hmwf, Hi;
                 [ | contradiction ].
               destruct concls0 as [ | c0 [ | ] ]; cbn in Hmwf, Hi; try contradiction.
               destruct c0 as [crel0 cargs0]; cbn in Hmwf.
               destruct crel0 as [ g1 | a1 ]; [ contradiction | ].
               apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
               destruct Hc as [Hrel _].
               cbn [lower_clause mk_clause' clause.rel lower_rel
                      normal_fact.rel] in Hrel.
               eapply glob_aux_disj. symmetry. exact Hrel.
            -- destruct Hflow as [ <- | [ <- | [] ] ];
                 apply rule_impl_interp_inv in Hi; destruct Hi as [ctx [fs [Hc _]]];
                 destruct Hc as [_ Hargs];
                 cbn [mk_blk_active_clause mk_clause' clause.args
                        normal_fact.args] in Hargs;
                 inversion Hargs as [ | ? v ? rest Hhead _ ]; subst;
                 apply interp_one_plus in Hhead; destruct Hhead as [n0 [-> _]]; eauto.
          * destruct Hflow as [ <- | [] ].
            apply rule_impl_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
            destruct Hc as [_ Hargs].
            cbn [mk_clause' clause.args normal_fact.args] in Hargs.
            inversion Hargs as [ | ? v ? rest Hhead _ ]; subst.
            apply interp_one_plus in Hhead. destruct Hhead as [n0 [-> _]]. eauto.
    Qed.

    Lemma lower_dprog_core_sound :
      forall (var_ar : list nat) aux (pr : dprog),
        dprog_wf var_ar aux pr ->
        forall (g : global_rel) (us : list dvalue) (ts : nat),
          program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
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
        pose proof Hin as Hin'; apply in_lower_dprog_core in Hin';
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
    Qed.

    (* ===== Shape of IR derivations ===== *)

    Lemma ir_aux_rel_inj : forall a a',
        @eq Intermediate.rel (aux_rel a) (aux_rel a') -> a = a'.
    Proof. intros a a' H. injection H as H. assumption. Qed.

    Lemma init_interp_inv : forall var_ar (m : module) f,
        init_module_wf var_ar m ->
        program.interp m (fun _ => False) f ->
        exists c g0 vs ctx,
          In (rule.impl [ c ] []) m.(program.rules) /\
            c.(clause.rel) = glob_rel g0 /\
            Forall2 (expr.interp ctx) c.(clause.args) vs /\
            f = mk_fact (glob_rel g0) vs.
    Proof.
      intros var_ar m f [Hrules Hmeta] Hd.
      apply pftree.invert in Hd. destruct Hd as [ [] | [l [Hstep Hall]] ].
      inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst;
        [ | rewrite Hmeta in Hex; inversion Hex ].
      rewrite Exists_exists in Hex. destruct Hex as [rl0 [Hin0 Hi]].
      rewrite Forall_forall in Hrules. specialize (Hrules _ Hin0).
      destruct rl0 as [concls hyps0 | ]; [ | contradiction ].
      destruct concls as [ | c [ | ] ]; try contradiction.
      destruct hyps0; [ | contradiction ].
      destruct c as [crel cargs]; cbn [clause.rel clause.args] in Hrules.
      destruct crel as [g0 | a0]; [ | contradiction ].
      destruct nf as [nfrel nfargs].
      inversion Hi as [concls' hyps' ctx nf' fs0 Hconcl Hhyps Heq1 Heq2 | ]; subst.
      inversion Hhyps; subst.
      inversion Hconcl as [? ? Hc | ? ? Hc]; subst;
        [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
      destruct Hc as [Hrel Hargs].
      cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel, Hargs.
      subst nfrel.
      exists {| clause.rel := glob_rel g0; clause.args := cargs |}, g0, nfargs, ctx.
      cbn [clause.rel clause.args].
      repeat split; assumption.
    Qed.

    Lemma dprog_impl_glob : forall var_ar pr ts f,
        init_module_wf var_ar pr.(dprog_init) ->
        dprog_impl pr ts f ->
        exists g0 vs, f = mk_fact (glob_rel g0) vs.
    Proof.
      intros var_ar pr ts f Hwf Hd.
      destruct ts as [ | ts ]; cbn [dprog_impl dblocks_impl] in Hd.
      - eapply init_interp_inv in Hd; [ | eassumption ].
        destruct Hd as [c [g0 [vs [ctx [_ [_ [_ ->]]]]]]]. eauto.
      - destruct Hd as [k [blk [Hblkf [Hnth [Hfl | Hasgn]]]]].
        + destruct blk as [asgns fl]; cbn [dblock_fl] in Hfl.
          destruct fl; cbn [mk_flow_db] in Hfl.
          * subst f. eauto.
          * destruct Hfl as [[_ ->] | [_ ->]]; eauto.
          * subst f. eauto.
        + destruct Hasgn as [x [asgn [args [_ [_ ->]]]]]. eauto.
    Qed.

    Lemma module_interp_arity : forall auxf (m : module) (Q : ir_fact -> Prop) a args,
        module_wf auxf m ->
        (forall nf, Q (fact.normal nf) ->
               exists g0, nf.(normal_fact.rel) = glob_rel g0) ->
        program.interp m Q (mk_fact (aux_rel a) args) ->
        List.length args = auxf a.
    Proof.
      intros auxf m Q a args [Hrules Hmeta] HQ Hd.
      apply pftree.invert in Hd. destruct Hd as [ Hq | [l [Hstep Hall]] ].
      - apply HQ in Hq. destruct Hq as [g0 Hg0].
        cbn [normal_fact.rel] in Hg0. discriminate.
      - inversion Hstep; subst.
        lazymatch goal with
        | Hex : Exists _ (program.rules m) |- _ =>
            rewrite Exists_exists in Hex; destruct Hex as [rl0 [Hin0 Hi]]
        end.
        rewrite Forall_forall in Hrules. specialize (Hrules _ Hin0).
        unfold concl_aux_arity_ok in Hrules.
        destruct rl0 as [concls hyps0 | ]; [ | contradiction ].
        destruct concls as [ | c [ | ] ]; try contradiction.
        destruct c as [crel cargs]; cbn [clause.rel clause.args] in Hrules.
        destruct crel as [g1 | a1]; [ contradiction | ].
        inversion Hi as [concls' hyps' ctx nf' fs0 Hconcl Hhyps Heq1 Heq2 | ]; subst.
        inversion Hconcl as [? ? Hc | ? ? Hc]; subst;
          [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
        destruct Hc as [Hrel Hargs].
        cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel, Hargs.
        apply ir_aux_rel_inj in Hrel. subst a1.
        apply Forall2_length in Hargs. rewrite <- Hargs. exact Hrules.
    Qed.

    (* ===== Building target contexts ===== *)




    Lemma interp_time : forall ctx t, expr.interp (lower_context ctx t) time (DVNat t).
    Proof.
      intros. constructor. apply lower_context_time.
    Qed.

    (* A context binding the columns of a mutable variable *)
    Fixpoint mut_ctx (i : nat) (args : list dvalue) : context :=
      match args with
      | [] => map.empty
      | v :: vs => map.put (mut_ctx (S i) vs) (mut_var i) v
      end.

    Lemma mut_ctx_get : forall args i j v,
        nth_error args j = Some v ->
        map.get (mut_ctx i args) (mut_var (i + j)) = Some v.
    Proof.
      induction args as [ | v0 vs IH ]; intros i j v Hnth;
        [ destruct j; discriminate | ].
      destruct j as [ | j ]; cbn [nth_error mut_ctx] in *.
      - injection Hnth as <-. rewrite PeanoNat.Nat.add_0_r. apply map.get_put_same.
      - rewrite map.get_put_diff by (intros Heq; injection Heq as Heq; lia).
        replace (i + S j) with (S i + j) by lia. apply IH. assumption.
    Qed.

    Lemma mut_args_interp_aux : forall args (c' : context') i,
        (forall j v, nth_error args j = Some v ->
                expr.interp c' (expr.var (dvar' (mut_var (i + j)))) v) ->
        Forall2 (expr.interp c')
          (map (fun j => expr.var (dvar' (mut_var j))) (seq i (List.length args))) args.
    Proof.
      induction args as [ | v0 vs IH ]; intros c' i Hget;
        cbn [List.length seq map]; constructor.
      - specialize (Hget 0 v0 eq_refl). rewrite PeanoNat.Nat.add_0_r in Hget.
        exact Hget.
      - apply IH. intros j v Hj.
        replace (S i + j) with (i + S j) by lia. apply Hget. assumption.
    Qed.

    Lemma mut_args_interp : forall args t,
        Forall2 (expr.interp (lower_context (mut_ctx 0 args) t))
          (mut_args (List.length args)) args.
    Proof.
      intros args t. unfold mut_args. apply mut_args_interp_aux.
      intros j v Hj. constructor. apply lower_context_get.
      apply (mut_ctx_get args 0 j v Hj).
    Qed.

    Lemma ir_glob_rel_inj : forall g g',
        @eq Intermediate.rel (glob_rel g) (glob_rel g') -> g = g'.
    Proof. intros g g' H. injection H as H. assumption. Qed.

    Lemma mk_fact_inj : forall R1 a1 R2 a2,
        @eq ir_fact (mk_fact R1 a1) (mk_fact R2 a2) -> R1 = R2 /\ a1 = a2.
    Proof. intros R1 a1 R2 a2 H. unfold mk_fact in H. injection H as H1 H2. auto. Qed.

    Lemma nth_error_of_length : forall A B (l1 : list A) (l2 : list B) i a,
        List.length l1 = List.length l2 ->
        nth_error l1 i = Some a ->
        exists b, nth_error l2 i = Some b.
    Proof.
      intros A B l1 l2 i a Hlen Hnth.
      destruct (nth_error l2 i) as [b | ] eqn:E; [ eauto | ].
      apply nth_error_None in E.
      assert (Hlt : i < List.length l1)
        by (rewrite <- nth_error_Some, Hnth; discriminate).
      lia.
    Qed.

    Lemma lower_init_clause_interp_intro : forall ctx c nf,
        clause.interp ctx c nf ->
        clause.interp (lower_context ctx 0) (lower_init_clause c) (lower_nf 0 None 0 nf).
    Proof.
      intros ctx c nf [Hrel Hargs]. unfold clause.interp.
      cbn [lower_init_clause lower_nf mk_clause' clause.rel clause.args
             normal_fact.rel normal_fact.args].
      split; [ f_equal; assumption | ].
      constructor.
      - apply interp_zero_intro.
      - apply lower_context_interp_exprs. assumption.
    Qed.

    (* Every rule of a well-formed module is an implication *)
    Lemma module_wf_impl : forall auxf (m : module),
        module_wf auxf m ->
        Forall (fun rl0 => match rl0 with
                        | rule.impl _ _ => True
                        | _ => False
                        end) m.(program.rules).
    Proof.
      intros auxf m [Hrules _]. eapply Forall_impl; [ | exact Hrules ].
      intros rl0 Hok. destruct rl0; [ exact I | exact Hok ].
    Qed.

    Lemma lower_dprog_core_complete :
      forall (var_ar : list nat) aux (pr : dprog),
        dprog_wf var_ar aux pr ->
        forall (g : global_rel) (us : list dvalue) (ts : nat),
          dprog_impl pr ts (mk_fact (glob_rel g) us) ->
          program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' g;
                            normal_fact.args := DVNat ts :: us |}).
    Proof.
      intros var_ar aux pr Hwf g us ts. revert g us.
      pose proof Hwf as [Hinit Hblkwf].
      induction ts as [ | ts IHts ]; intros g us Hd.
      - (* time 0: an init rule *)
        cbn [dprog_impl dblocks_impl] in Hd.
        eapply init_interp_inv in Hd; [ | exact Hinit ].
        destruct Hd as [c [g0 [vs [ctx [Hin0 [Hcrel [Hvals Heqf]]]]]]].
        apply mk_fact_inj in Heqf. destruct Heqf as [Hr Hvs].
        apply ir_glob_rel_inj in Hr. subst g0. subst vs.
        eapply pftree.step with (l := map fact.normal []).
        + apply program.rule_step. rewrite Exists_exists.
          exists (lower_init_rule (rule.impl [ c ] [])).
          split; [ apply in_lower_dprog_core_init; exact Hin0 | ].
          cbn [lower_init_rule].
          apply rule.interp_impl with (ctx := lower_context ctx 0).
          * apply Exists_cons_hd.
            apply (lower_init_clause_interp_intro ctx c
                     {| normal_fact.rel := glob_rel g; normal_fact.args := us |}).
            split; cbn [normal_fact.rel normal_fact.args]; assumption.
          * constructor.
        + constructor.
      - (* one block of the CFG runs *)
        cbn [dprog_impl dblocks_impl] in Hd.
        destruct Hd as [k [blk [Hblkf [Hnth Hcases]]]].
        pose proof (Hblkwf _ _ Hnth) as Hblk.
        assert (Hglob : forall nf0, dprog_impl pr ts (fact.normal nf0) ->
                               exists g0, nf0.(normal_fact.rel) = glob_rel g0).
        { intros nf0 Hnf0.
          pose proof (dprog_impl_glob _ _ _ _ Hinit Hnf0) as [g0 [vs Heq]].
          unfold mk_fact in Heq. injection Heq as Heq. subst nf0.
          cbn [normal_fact.rel]. eauto. }
        assert (HQ : forall xo nf0,
                   dprog_impl pr ts (fact.normal nf0) ->
                   program.interp (tgt_program (lower_dprog_core var_ar pr)) (fun _ => False)
                     (fact.normal (lower_nf k xo ts nf0))).
        { intros xo nf0 Hnf0.
          pose proof (dprog_impl_glob _ _ _ _ Hinit Hnf0) as [g0 [vs Heq]].
          unfold mk_fact in Heq. injection Heq as Heq. subst nf0.
          cbn [lower_nf lower_rel normal_fact.rel normal_fact.args].
          apply IHts. exact Hnf0. }
        pose proof (IHts (blk_rel k) [] Hblkf) as Dblk.
        destruct Hcases as [Hfl | Hasgn].
        + (* the block's control flow *)
          destruct Hblk as [Hlen [Hasgnwf Hflwf]].
          destruct blk as [asgns fl];
            cbn [dblock_fl dblock_asgns] in Hfl, Hlen, Hasgnwf, Hflwf.
          destruct fl; cbn [mk_flow_db] in Hfl.
          * (* goto *)
            apply mk_fact_inj in Hfl. destruct Hfl as [Hr Hus].
            apply ir_glob_rel_inj in Hr. subst g. subst us.
            eapply pftree.step with
              (l := map fact.normal [ {| normal_fact.rel := glob_rel' (blk_rel k);
                                         normal_fact.args := [DVNat ts] |} ]).
            -- apply program.rule_step. rewrite Exists_exists. eexists. split.
               ++ eapply in_lower_dprog_core_flow; [ exact Hnth | ].
                  cbn [dblock_fl lower_flow]. left. reflexivity.
               ++ apply rule.interp_impl with (ctx := lower_context map.empty ts).
                  ** apply Exists_cons_hd. unfold clause.interp.
                     cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                            normal_fact.rel normal_fact.args].
                     split; [ reflexivity | ].
                     constructor;
                       [ apply interp_one_plus_intro; apply interp_time | constructor ].
                  ** constructor; [ | constructor ].
                     unfold clause.interp.
                     cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                            normal_fact.rel normal_fact.args].
                     split; [ reflexivity | ].
                     constructor; [ apply interp_time | constructor ].
            -- cbn [map]. constructor; [ exact Dblk | constructor ].
          * (* conditional *)
            destruct Hflwf as [Hqwf Hq0].
            destruct Hfl as [[Hcond Heqf] | [Hcond Heqf]];
              apply mk_fact_inj in Heqf; destruct Heqf as [Hr Hus];
              apply ir_glob_rel_inj in Hr; subst g; subst us.
            -- (* the condition held *)
               pose proof (lower_rules_complete var_ar pr k None cond ts _
                             (fun rl0 Hin0 =>
                                in_lower_dprog_core_cond var_ar pr k _ cond k1 k2 rl0
                                  Hnth eq_refl Hin0)
                             (module_wf_impl _ _ Hqwf) (HQ None) _ Hcond) as Dcond.
               cbn [lower_nf lower_rel normal_fact.rel normal_fact.args] in Dcond.
               eapply pftree.step with
                 (l := map fact.normal
                         [ {| normal_fact.rel := glob_rel' (blk_rel k);
                              normal_fact.args := [DVNat ts] |};
                           {| normal_fact.rel := aux_rel' k None 0;
                              normal_fact.args := [DVNat ts; DVBool true] |} ]).
               ++ apply program.rule_step. rewrite Exists_exists. eexists. split.
                  ** eapply in_lower_dprog_core_flow; [ exact Hnth | ].
                     cbn [dblock_fl lower_flow]. apply in_or_app. right.
                     left. reflexivity.
                  ** apply rule.interp_impl with (ctx := lower_context map.empty ts).
                     --- apply Exists_cons_hd. unfold clause.interp.
                         cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                                normal_fact.rel normal_fact.args].
                         split; [ reflexivity | ].
                         constructor;
                           [ apply interp_one_plus_intro; apply interp_time | constructor ].
                     --- constructor; [ | constructor; [ | constructor ] ].
                         +++ unfold clause.interp.
                             cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                                    normal_fact.rel normal_fact.args].
                             split; [ reflexivity | ].
                             constructor; [ apply interp_time | constructor ].
                         +++ unfold clause.interp.
                             cbn [mk_clause' clause.rel clause.args
                                    normal_fact.rel normal_fact.args].
                             split; [ reflexivity | ].
                             constructor; [ apply interp_time | ].
                             constructor; [ apply interp_blit_intro | constructor ].
               ++ cbn [map].
                  constructor; [ exact Dblk | constructor; [ exact Dcond | constructor ] ].
            -- (* the condition failed *)
               pose proof (lower_rules_complete var_ar pr k None cond ts _
                             (fun rl0 Hin0 =>
                                in_lower_dprog_core_cond var_ar pr k _ cond k1 k2 rl0
                                  Hnth eq_refl Hin0)
                             (module_wf_impl _ _ Hqwf) (HQ None) _ Hcond) as Dcond.
               cbn [lower_nf lower_rel normal_fact.rel normal_fact.args] in Dcond.
               eapply pftree.step with
                 (l := map fact.normal
                         [ {| normal_fact.rel := glob_rel' (blk_rel k);
                              normal_fact.args := [DVNat ts] |};
                           {| normal_fact.rel := aux_rel' k None 0;
                              normal_fact.args := [DVNat ts; DVBool false] |} ]).
               ++ apply program.rule_step. rewrite Exists_exists. eexists. split.
                  ** eapply in_lower_dprog_core_flow; [ exact Hnth | ].
                     cbn [dblock_fl lower_flow]. apply in_or_app. right.
                     right. left. reflexivity.
                  ** apply rule.interp_impl with (ctx := lower_context map.empty ts).
                     --- apply Exists_cons_hd. unfold clause.interp.
                         cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                                normal_fact.rel normal_fact.args].
                         split; [ reflexivity | ].
                         constructor;
                           [ apply interp_one_plus_intro; apply interp_time | constructor ].
                     --- constructor; [ | constructor; [ | constructor ] ].
                         +++ unfold clause.interp.
                             cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                                    normal_fact.rel normal_fact.args].
                             split; [ reflexivity | ].
                             constructor; [ apply interp_time | constructor ].
                         +++ unfold clause.interp.
                             cbn [mk_clause' clause.rel clause.args
                                    normal_fact.rel normal_fact.args].
                             split; [ reflexivity | ].
                             constructor; [ apply interp_time | ].
                             constructor; [ apply interp_blit_intro | constructor ].
               ++ cbn [map].
                  constructor; [ exact Dblk | constructor; [ exact Dcond | constructor ] ].
          * (* return *)
            apply mk_fact_inj in Hfl. destruct Hfl as [Hr Hus].
            apply ir_glob_rel_inj in Hr. subst g. subst us.
            eapply pftree.step with
              (l := map fact.normal [ {| normal_fact.rel := glob_rel' (blk_rel k);
                                         normal_fact.args := [DVNat ts] |} ]).
            -- apply program.rule_step. rewrite Exists_exists. eexists. split.
               ++ eapply in_lower_dprog_core_flow; [ exact Hnth | ].
                  cbn [dblock_fl lower_flow]. left. reflexivity.
               ++ apply rule.interp_impl with (ctx := lower_context map.empty ts).
                  ** apply Exists_cons_hd. unfold clause.interp.
                     cbn [mk_clause' clause.rel clause.args
                            normal_fact.rel normal_fact.args].
                     split; [ reflexivity | ].
                     constructor;
                       [ apply interp_one_plus_intro; apply interp_time | constructor ].
                  ** constructor; [ | constructor ].
                     unfold clause.interp.
                     cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                            normal_fact.rel normal_fact.args].
                     split; [ reflexivity | ].
                     constructor; [ apply interp_time | constructor ].
            -- cbn [map]. constructor; [ exact Dblk | constructor ].
        + (* an assignment *)
          destruct Hasgn as [x [asgn [args [Hnthx [Hderiv Heqf]]]]].
          apply mk_fact_inj in Heqf. destruct Heqf as [Hr Hus].
          apply ir_glob_rel_inj in Hr. subst g. subst us.
          destruct Hblk as [Hlen [Hasgnwf _]].
          destruct (nth_error_of_length _ _ _ var_ar _ _ Hlen Hnthx) as [n Hn].
          specialize (Hasgnwf _ _ _ Hnthx Hn). destruct Hasgnwf as [Hmwf Haux0].
          pose proof (module_interp_arity _ _ _ _ _ Hmwf Hglob Hderiv) as Harity.
          rewrite Haux0 in Harity.
          pose proof (lower_rules_complete var_ar pr k (Some x) asgn ts _
                        (fun rl0 Hin0 =>
                           in_lower_dprog_core_asgn var_ar pr k blk x n asgn rl0
                             Hnth Hnthx Hn Hin0)
                        (module_wf_impl _ _ Hmwf) (HQ (Some x)) _ Hderiv) as Daux.
          cbn [lower_nf lower_rel normal_fact.rel normal_fact.args] in Daux.
          eapply pftree.step with
            (l := map fact.normal
                    [ {| normal_fact.rel := aux_rel' k (Some x) 0;
                         normal_fact.args := DVNat ts :: args |};
                      {| normal_fact.rel := glob_rel' (blk_rel k);
                         normal_fact.args := [DVNat ts] |} ]).
          * apply program.rule_step. rewrite Exists_exists.
            exists (mk_mut_update_rule k x n).
            split; [ eapply in_lower_dprog_core_mut; eassumption | ].
            unfold mk_mut_update_rule.
            apply rule.interp_impl with (ctx := lower_context (mut_ctx 0 args) ts).
            -- apply Exists_cons_hd. unfold clause.interp.
               cbn [mk_clause' clause.rel clause.args
                      normal_fact.rel normal_fact.args].
               split; [ reflexivity | ].
               constructor; [ apply interp_one_plus_intro; apply interp_time | ].
               rewrite <- Harity. apply mut_args_interp.
            -- constructor; [ | constructor; [ | constructor ] ].
               ++ unfold clause.interp.
                  cbn [mk_clause' clause.rel clause.args
                         normal_fact.rel normal_fact.args].
                  split; [ reflexivity | ].
                  constructor; [ apply interp_time | ].
                  rewrite <- Harity. apply mut_args_interp.
               ++ unfold clause.interp.
                  cbn [mk_blk_active_clause mk_clause' clause.rel clause.args
                         normal_fact.rel normal_fact.args].
                  split; [ reflexivity | ].
                  constructor; [ apply interp_time | constructor ].
          * cbn [map].
            constructor; [ exact Daux | constructor; [ exact Dblk | constructor ] ].
    Qed.

  End WithIRContext.
End WithContext'.
