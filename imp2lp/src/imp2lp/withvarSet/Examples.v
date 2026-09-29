From imp2lp.withvarSet Require Import SrcLang Intermediate Utils TargetLang
  Src2IR IR2Datalog Results Src2Datalog.
From imp2lp Require Import Value MyTactics.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.
From coqutil Require Map.SortedListString.

Import ListNotations.

(* ===== Worked examples =====

   Three source programs, each presented the same way:

     (1) the source program, and a proof that it is well typed;
     (2) the Datalog program the compiler produces from it;
     (3) a record in the output of the Datalog program, derived *in Datalog*:
         the proof builds the derivation out of the compiled rules and never
         mentions the source semantics;
     (4) the corresponding record in the output of the source program, obtained
         from (3) by the matching soundness theorem -- again without running
         the source;
     (5) a record *not* in the output of the Datalog program, proved by
         inverting the compiled rules: only rules whose conclusion is on the
         right relation can fire, and each of those is refuted in turn;
     (6) the corresponding record is not in the output of the source program,
         obtained from (5) by the matching completeness theorem.

   The compiler's last stage adds a result relation [resx] for each mutable
   variable [x], holding its value once the run has terminated and carrying no
   timestamp.  All six steps below are about those relations, so (4) and (6)
   are [compile_result_sound] and [compile_result_complete]: each example says
   that some record is, or is not, in a variable's final value, without fixing
   how many steps the run takes.  The timestamped pair [compile_sound] and
   [compile_complete] relates time [t] to the state after [t] steps, and stays
   the right tool for facts about one particular step; example 3 shows it at
   work on two of those.

   Refuting a result fact means refuting it at every time, which the three
   examples reach in three different ways: example 1's guard rejects the row
   whatever the timestamp, example 2 needs to know what the two joined tables
   hold, and example 3 needs the loop invariant on its set.  The last two are
   proved by induction on the timestamp.

   So each example transfers a positive and a negative fact across the compiler
   in the two directions the theorems provide, with the source semantics never
   evaluated. *)

Section Examples.
  Local Open Scope string_scope.

  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.

  #[local] Instance tenv_ex : map.map string type := SortedListString.map _.
  #[local] Instance tenv_ex_ok : map.ok tenv_ex := SortedListString.ok _.
  #[local] Instance venv_ex : map.map string Value.value := SortedListString.map _.
  #[local] Instance venv_ex_ok : map.ok venv_ex := SortedListString.ok _.

  (* ===== Reasoning inside a compiled Datalog program ===== *)

  (* one rule application, forwards *)
  Lemma dl_step : forall (rls : list rule) (db : fact -> Prop) ctx c hyps fs nf,
      In (rule.impl [ c ] hyps) rls ->
      clause.interp ctx c nf ->
      Forall2 (clause.interp ctx) hyps fs ->
      Forall (fun nf0 => program.interp (tgt_program rls) db (fact.normal nf0)) fs ->
      program.interp (tgt_program rls) db (fact.normal nf).
  Proof.
    intros rls db ctx c hyps fs nf Hin Hc Hh Hall.
    eapply pftree.step with (l := map fact.normal fs).
    - apply program.rule_step. cbn [tgt_program program.rules].
      rewrite Exists_exists. exists (rule.impl [ c ] hyps). split; [ exact Hin | ].
      apply rule.interp_impl with (ctx := ctx);
        [ apply Exists_cons_hd; exact Hc | exact Hh ].
    - rewrite Forall_map. exact Hall.
  Qed.

  (* one rule application, backwards *)
  Lemma dl_invert : forall (rls : list rule) (db : fact -> Prop) nf,
      program.interp (tgt_program rls) db (fact.normal nf) ->
      db (fact.normal nf) \/
      exists rl l, In rl rls /\ rule.interp rl nf l /\
              Forall (program.interp (tgt_program rls) db) l.
  Proof.
    intros rls db nf H. apply pftree.invert in H.
    destruct H as [Hq | [l [Hstep Hall]]]; [ left; exact Hq | right ].
    inversion Hstep as [nf0 hyps Hex Heqf | mf hyps Hex Heqf]; subst.
    cbn [tgt_program program.rules] in Hex. rewrite Exists_exists in Hex.
    destruct Hex as [rl [Hin Hi]]. exists rl, l. auto.
  Qed.

  (* looking a variable up in a context built by [map.put]s *)
  Ltac dl_get :=
    repeat first [ apply map.get_put_same
                 | rewrite map.get_put_diff by discriminate ].

  (* interpreting the arguments of a concrete clause *)
  Ltac dl_interp :=
    repeat first [ apply Forall2_nil
                 | apply Forall2_cons
                 | solve [ constructor; dl_get ]
                 | econstructor
                 | reflexivity ].

  (* the rule we want is one of the compiled ones *)
  Ltac dl_in := cbv; repeat first [ solve [ left; reflexivity ] | right ].


  Lemma interp_var_inv' : forall (ctx : context') y v,
      expr.interp ctx (expr.var y) v -> map.get ctx y = Some v.
  Proof. intros ctx y v H. inversion H; subst. assumption. Qed.

  Lemma interp_app_inv' : forall (ctx : context') f args v,
      expr.interp ctx (expr.app f args) v ->
      exists vs, Forall2 (expr.interp ctx) args vs /\ interp_fun f vs = Some v.
  Proof. intros ctx f args v H. inversion H; subst. eauto. Qed.

  Lemma clause_args_det : forall (ctx : context') c nf vs,
      clause.interp ctx c nf ->
      Forall2 (expr.interp ctx) c.(clause.args) vs ->
      nf.(normal_fact.args) = vs.
  Proof.
    intros ctx c nf vs [_ Hargs] Hvs.
    eapply TargetLang.Forall2_interp_det; [ exact Hargs | exact Hvs ].
  Qed.

  (* a hypothesis clause pins down the whole fact it matched: the relation
     comes from the clause, the arguments from the context *)
  Lemma dl_hyp : forall (ctx : context') c nf vs,
      clause.interp ctx c nf ->
      Forall2 (expr.interp ctx) (clause.args c) vs ->
      nf = {| normal_fact.rel := clause.rel c; normal_fact.args := vs |}.
  Proof.
    intros ctx c nf vs Hc Hvs.
    pose proof (clause_args_det _ _ _ _ Hc Hvs) as Hargs.
    destruct Hc as [Hrel _]. destruct nf as [r a].
    cbn [clause.rel normal_fact.rel normal_fact.args] in *.
    subst. reflexivity.
  Qed.

  (* the value a fact rule's literal argument interprets to *)
  Ltac dl_lit H :=
    let vs := fresh "vs" in let Hvs := fresh "Hvs" in let Hfn := fresh "Hfn" in
    apply interp_app_inv' in H;
    destruct H as [vs [Hvs Hfn]];
    inversion Hvs; subst; cbn in Hfn; injection Hfn as <-.

  (* refuting a rule whose conclusion is on the wrong relation; [Hrel0] is the
     equation between the rule's conclusion relation and the fact's *)
  Ltac rel_contra H :=
    first [ (apply glob_rel'_inj in H; discriminate H)
          | (apply aux_rel'_inj in H; destruct H as [? [? ?]]; congruence)
          | (exfalso; eapply glob_aux_disj; exact H)
          | (exfalso; eapply glob_aux_disj; symmetry; exact H)
          | (exfalso; eapply glob_res_disj; exact H)
          | (exfalso; eapply glob_res_disj; symmetry; exact H)
          | (exfalso; eapply aux_res_disj; exact H)
          | (exfalso; eapply aux_res_disj; symmetry; exact H) ].

  (* refute one candidate rule; fails (leaving the goal alone) when the rule's
     conclusion is on the right relation *)
  Ltac dl_kill Hi :=
    apply rule_impl_interp_inv in Hi;
    destruct Hi as [ctxK [fsK [HcK [HhK HlK]]]];
    destruct HcK as [HrelK HargsK];
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in HrelK, HargsK;
    rel_contra HrelK.

  (* split on which compiled rule fired, keeping only those whose conclusion is
     on the same relation as the fact at hand *)
  Ltac dl_rules Hin Hi :=
    cbv in Hin;
    repeat (first [ contradiction Hin
                  | (destruct Hin as [ <- | Hin ]; [ try (dl_kill Hi) | ]) ]).

  (* one rule application, backwards: [H] is a derivation of a normal fact, and
     the tactic replaces it by the interpretation of a compiled rule that could
     have concluded it, leaving one goal per rule whose conclusion is on the
     right relation.  In each goal [ctx] is that rule's context, [Hargs] its
     conclusion's arguments, [Hh] its hypothesis clauses and [Hall] the
     derivations of the facts they matched *)
  Ltac dl_back H ctx Hargs Hh Hall :=
    let rl := fresh "rl" in let l := fresh "l" in
    let Hin := fresh "Hin" in let Hi := fresh "Hi" in
    let fs := fresh "fs" in let Hc := fresh "Hc" in
    let Hl := fresh "Hl" in let Hrel := fresh "Hrel" in
    apply dl_invert in H;
    destruct H as [ [] | [rl [l [Hin [Hi Hall]]]] ];
    dl_rules Hin Hi;
    apply rule_impl_interp_inv in Hi;
    destruct Hi as [ctx [fs [Hc [Hh Hl]]]];
    destruct Hc as [Hrel Hargs];
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel, Hargs;
    rewrite Hl in Hall; rewrite Forall_map in Hall.

  (* a rule whose conclusion starts at time [0] cannot have concluded a fact at
     a successor time, and vice versa *)
  Ltac dl_not_init Hargs :=
    let Hz := fresh "Hz" in
    inversion Hargs as [ | ? ? ? ? Hz _ ]; subst;
    apply interp_zero in Hz; discriminate Hz.

  Ltac dl_not_step Hargs :=
    let Ht := fresh "Ht" in let n := fresh "n" in let Hn := fresh "Hn" in
    inversion Hargs as [ | ? ? ? ? Ht _ ]; subst;
    apply interp_one_plus in Ht; destruct Ht as [n [Hn _]]; discriminate Hn.

  Ltac wt := repeat (cbn; first [ reflexivity
                                | lia
                                | discriminate
                                | apply NoDup_nil
                                | apply NoDup_cons; [ cbn; intuition discriminate | ]
                                | apply Forall_nil | apply Forall_cons
                                | apply Forall2_nil | apply Forall2_cons
                                | constructor
                                | econstructor ]).

  (* ================================================================= *)
  (* Example 1: a filter over a stored table                            *)
  (* ================================================================= *)

  (* (1) the source program *)

  (* Two set-valued globals: [x0], a table of (age, name) rows, and [x1], the
     rows of [x0] whose age is over 18.  There is one block, which assigns both
     globals and returns:

       block 0:  x0, x1 := x0, (filter r from x0 where 18 < r.age)
                 return

     A block assigns every global at once, so a global that should keep its
     value is re-assigned from itself.  The initial store holds amy (20) and bob
     (15) in [x0], with [x1] empty. *)

  Definition person : list (string * type) := [("age", TInt); ("name", TString)].
  Definition mk_person (a : Z) (n : string) : Value.value :=
    VRecord [("age", VInt a); ("name", VString n)].

  Definition ex_filter : cfg :=
    {| sig_blks :=
         {| sig := [TSet (TRecord person); TSet (TRecord person)];
            blks := [ Blk [ ELoc 0;
                            EFilter (ELoc 0) "r" [PLt (AInt 18) (AAccess "r" "age")] ]
                        FRet ] |};
       str_ptr := {| str := [VSet [mk_person 20 "amy"; mk_person 15 "bob"];
                             VSet []];
                     ptr := Some 0 |} |}.

  Lemma ex_filter_wt : well_typed_cfg (tenv := tenv_ex) ex_filter.
  Proof. unfold well_typed_cfg, ex_filter. wt. Qed.

  (* (2) the Datalog program the compiler produces from it *)

  (* Twelve rules.  Writing [aux b x a] for the auxiliary relation
     [aux_rel' b (Some x) a], [t] for the timestamp column, and dropping the tag
     constructors:

       blk0(0).                                       (* initial program counter *)
       mut0(0, 20, "amy").                            (* initial store *)
       mut0(0, 15, "bob").
       mut0(t+1, V0, V1) :- aux 0 0 0(t, V0, V1), blk0(t).
       aux 0 0 0(t, age, name) :- mut0(t, age, name).         (* x0 := the table *)
       mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t).
       aux 0 1 0(t, R_age, R_name) :- aux 0 1 2(t, R_age, R_name),
                                      aux 0 1 1(t, 18 < R_age).   (* the filter *)
       aux 0 1 1(t, true).
       aux 0 1 2(t, age, name) :- mut0(t, age, name).
       terminate(t+1) :- blk0(t).
       res0(V0, V1) :- mut0(t, V0, V1), terminate(t).      (* the results *)
       res1(V0, V1) :- mut1(t, V0, V1), terminate(t).

     A guard is encoded by requiring the predicate's *value* to appear in the
     relation that holds only [true]; that is what makes bob underivable below,
     and it is the shape the proof of (5) inverts.
     [Compute (compile ex_filter).(program.rules)] prints them in full. *)

  Definition dl_filter : program := compile ex_filter.

  Lemma dl_filter_rule_count : List.length dl_filter.(program.rules) = 12.
  Proof. reflexivity. Qed.

  (* (3) a record in the output of the Datalog program, derived in Datalog.
         The result relation collects what a variable holds at termination, so
         the derivation has two halves: the row is in [mut1] at step one, and
         the program has stopped by then. *)

  Lemma dl_filter_mut1_amy :
    program.interp dl_filter (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args := [DVNat 1; DVInt 20; DVString "amy"] |}).
  Proof.
    (* mut1(t+1, M0, M1) :- aux 0 1 0(t, M0, M1), blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (mut_rel 1);
               clause.args := [one_plus time; expr.var (dvar' (mut_var 0));
                               expr.var (dvar' (mut_var 1))] |})
      (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                         (dvar' (mut_var 0)) (DVInt 20))
                (dvar' (mut_var 1)) (DVString "amy"))
      (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 1) 0;
                  normal_fact.args := [DVNat 0; DVInt 20; DVString "amy"] |};
               {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
    - (* aux 0 1 0(0, 20, "amy") :- aux 0 1 2(0, 20, "amy"), aux 0 1 1(0, 18 < 20) *)
      eapply dl_step with
        (c := {| clause.rel := aux_rel' 0 (Some 1) 0;
                 clause.args := [time; expr.var (dvar' (access_var "r" "age"));
                                 expr.var (dvar' (access_var "r" "name"))] |})
        (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                           (dvar' (access_var "r" "age")) (DVInt 20))
                  (dvar' (access_var "r" "name")) (DVString "amy"))
        (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 1) 2;
                    normal_fact.args := [DVNat 0; DVInt 20; DVString "amy"] |};
                 {| normal_fact.rel := aux_rel' 0 (Some 1) 1;
                    normal_fact.args := [DVNat 0; DVBool true] |} ]).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { repeat apply Forall2_cons; try apply Forall2_nil;
          split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
      apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
      + (* aux 0 1 2(0, 20, "amy") :- mut0(0, 20, "amy") *)
        eapply dl_step with
          (c := {| clause.rel := aux_rel' 0 (Some 1) 2;
                   clause.args := [time; expr.var (dvar' (attr_var "age"));
                                   expr.var (dvar' (attr_var "name"))] |})
          (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                             (dvar' (attr_var "age")) (DVInt 20))
                    (dvar' (attr_var "name")) (DVString "amy"))
          (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 0);
                      normal_fact.args := [DVNat 0; DVInt 20; DVString "amy"] |} ]).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_cons; [ | apply Forall2_nil ].
          split; [ reflexivity | dl_interp ]. }
        apply Forall_cons; [ | apply Forall_nil ].
        (* mut0(0, 20, "amy") is one of the initial-store rules *)
        eapply dl_step with
          (c := {| clause.rel := glob_rel' (mut_rel 0);
                   clause.args := [zero; expr.app (fnZ (fn_ZLit 20)) [];
                                   expr.app (fnS (fn_SLit "amy")) []] |})
          (ctx := map.empty) (fs := @nil normal_fact).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_nil. }
        apply Forall_nil.
      + (* aux 0 1 1(0, true) is the guard's own rule *)
        eapply dl_step with
          (c := {| clause.rel := aux_rel' 0 (Some 1) 1;
                   clause.args := [time; expr.app (fnB (fn_BLit true)) []] |})
          (ctx := map.put map.empty time_var (DVNat 0))
          (fs := @nil normal_fact).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_nil. }
        apply Forall_nil.
    - (* blk0(0) is the initial program counter *)
      eapply dl_step with
        (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
  Qed.

  Lemma dl_filter_terminates :
    program.interp dl_filter (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                      normal_fact.args := [DVNat 1] |}).
  Proof.
    (* terminate(t+1) :- blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' terminate_rel;
               clause.args := [one_plus time] |})
      (ctx := map.put map.empty time_var (DVNat 0))
      (fs := [ {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_cons; [ | apply Forall2_nil ].
      split; [ reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_nil ].
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
      (ctx := map.empty) (fs := @nil normal_fact).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_nil. }
    apply Forall_nil.
  Qed.

  (* the result relation collects the row, because the run has stopped *)
  Lemma dl_filter_has_amy :
    program.interp dl_filter (fun _ => False)
      (fact.normal {| normal_fact.rel := res_rel' 1;
                      normal_fact.args := [DVInt 20; DVString "amy"] |}).
  Proof.
    eapply dl_step with
      (c := {| clause.rel := res_rel' 1; clause.args := mut_args 2 |})
      (ctx := res_ctx (DVNat 1) [DVInt 20; DVString "amy"])
      (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 1);
                  normal_fact.args := [DVNat 1; DVInt 20; DVString "amy"] |};
               {| normal_fact.rel := glob_rel' terminate_rel;
                  normal_fact.args := [DVNat 1] |} ]).
    { dl_in. }
    { split; [ reflexivity | apply (res_ctx_args (DVNat 1)) ]. }
    { apply Forall2_cons.
      - split; [ reflexivity | ].
        apply Forall2_cons; [ | apply (res_ctx_args (DVNat 1)) ].
        constructor. apply res_ctx_time.
      - apply Forall2_cons; [ | apply Forall2_nil ].
        split; [ reflexivity | ].
        apply Forall2_cons; [ | apply Forall2_nil ].
        constructor. apply res_ctx_time. }
    apply Forall_cons; [ exact dl_filter_mut1_amy | ].
    apply Forall_cons; [ exact dl_filter_terminates | apply Forall_nil ].
  Qed.

  (* (4) hence the source program stops, and its table holds that row -- by
         soundness, with no appeal to the source semantics *)

  Corollary src_filter_has_amy :
    exists ts g_d v,
      cfg_steps (venv := venv_ex) ex_filter.(sig_blks) ex_filter.(str_ptr) ts
      = Some g_d /\
        g_d.(ptr) = None /\
        nth_error g_d.(str) 1 = Some v /\
        In [DVInt 20; DVString "amy"] (lower_value v).
  Proof.
    eapply compile_result_sound; [ apply ex_filter_wt | exact dl_filter_has_amy ].
  Qed.

  (* (5) a record *not* in the output of the Datalog program: bob fails the
         guard, and no rule can produce him *)

  Lemma dl_filter_no_bob_at : forall w,
    ~ program.interp dl_filter (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := w :: [DVInt 15; DVString "bob"] |}).
  Proof.
    intros w H1.
    (* the only rule concluding [mut1] is the store update, so bob's columns
       must already sit in the filter's output relation one step earlier *)
    apply dl_invert in H1. destruct H1 as [ [] | [rl1 [l1 [Hin1 [Hi1 Hall1]]]] ].
    dl_rules Hin1 Hi1.
    apply rule_impl_interp_inv in Hi1.
    destruct Hi1 as [ctx1 [fs1 [Hc1 [Hh1 Hl1]]]].
    destruct Hc1 as [Hrel1 Hargs1].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel1, Hargs1.
    rewrite Hl1 in Hall1. rewrite Forall_map in Hall1.
    inversion Hargs1 as [ | ? ? ? ? Ht1 Hq1 ]; subst.
    inversion Hq1 as [ | ? ? ? ? Hm0 Hq1' ]; subst.
    inversion Hq1' as [ | ? ? ? ? Hm1 _ ]; subst.
    apply interp_one_plus in Ht1. destruct Ht1 as [n1 [Hn1 Ht1]]. subst w.
    inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
    pose proof (Forall_inv Hall1) as HdA.
    assert (HargsA : nfA.(normal_fact.args) = [DVNat n1; DVInt 15; DVString "bob"]).
    { eapply clause_args_det; [ exact HcA | ]. cbn [clause.args].
      repeat apply Forall2_cons; try apply Forall2_nil; assumption. }
    destruct HcA as [HrelA _].
    destruct nfA as [relA argsA].
    cbn [clause.rel normal_fact.rel normal_fact.args] in HrelA, HargsA.
    subst relA argsA.
    (* the filter rule fires only if the guard [18 < 15] is in the "true" relation *)
    apply dl_invert in HdA. destruct HdA as [ [] | [rl2 [l2 [Hin2 [Hi2 Hall2]]]] ].
    dl_rules Hin2 Hi2.
    apply rule_impl_interp_inv in Hi2.
    destruct Hi2 as [ctx2 [fs2 [Hc2 [Hh2 Hl2]]]].
    destruct Hc2 as [Hrel2 Hargs2].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel2, Hargs2.
    rewrite Hl2 in Hall2. rewrite Forall_map in Hall2.
    inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
    inversion Hq2 as [ | ? ? ? ? Hage Hq2' ]; subst.
    inversion Hh2 as [ | ? nfB' ? fsB' HcB' Hh2' ]; subst.
    inversion Hh2' as [ | ? nfB ? fsB HcB _ ]; subst.
    pose proof (Forall_inv (Forall_inv_tail Hall2)) as HdB.
    destruct HcB as [HrelB HargsB].
    destruct nfB as [relB argsB].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in HrelB, HargsB.
    subst relB.
    inversion HargsB as [ | ? ? ? ? HtB Hq3 ]; subst.
    inversion Hq3 as [ | ? w ? ? Hguard _ ]; subst.
    (* the "true" relation holds nothing but [true] *)
    apply dl_invert in HdB. destruct HdB as [ [] | [rl3 [l3 [Hin3 [Hi3 Hall3]]]] ].
    dl_rules Hin3 Hi3.
    apply rule_impl_interp_inv in Hi3.
    destruct Hi3 as [ctx3 [fs3 [Hc3 [Hh3 Hl3]]]].
    destruct Hc3 as [Hrel3 Hargs3].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel3, Hargs3.
    inversion Hargs3 as [ | ? ? ? ? Ht3 Hq4 ]; subst.
    inversion Hq4 as [ | ? ? ? ? Htrue _ ]; subst.
    apply interp_blit in Htrue. subst w.
    (* so [18 < 15] would have to evaluate to [true] *)
    apply interp_app_inv' in Hguard. destruct Hguard as [vs [Hvs Hfn]].
    inversion Hvs as [ | ? ? ? ? H18 Hq5 ]; subst.
    inversion Hq5 as [ | ? vage ? ? Hage' Hq6 ]; subst.
    inversion Hq6; subst.
    apply interp_var_inv' in Hage. apply interp_var_inv' in Hage'.
    assert (vage = DVInt 15) by congruence. subst vage.
    apply interp_app_inv' in H18. destruct H18 as [vs18 [Hvs18 Hfn18]].
    inversion Hvs18; subst. cbn in Hfn18. injection Hfn18 as <-.
    cbn in Hfn. discriminate Hfn.
  Qed.

  (* no run of the program can put bob in the result relation either *)
  Lemma dl_filter_no_bob :
    ~ program.interp dl_filter (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 1;
                        normal_fact.args := [DVInt 15; DVString "bob"] |}).
  Proof.
    intros H. unfold dl_filter, compile in H.
    apply result_fact_inv in H; [ | apply lower_dprog_core_res_free ].
    destruct H as [n [w [_ [_ [Hmut _]]]]].
    eapply dl_filter_no_bob_at.
    eapply interp_incl_tgt; [ | exact Hmut ].
    unfold lower_dprog, with_results. apply incl_appl, incl_refl.
  Qed.

  (* (6) hence no terminating state of the source program holds that row -- by
         completeness, again with no appeal to the source semantics *)

  Corollary src_filter_no_bob :
    forall ts g_d v,
      cfg_steps (venv := venv_ex) ex_filter.(sig_blks) ex_filter.(str_ptr) ts
      = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) 1 = Some v ->
      ~ In [DVInt 15; DVString "bob"] (lower_value v).
  Proof.
    intros ts g_d v Hsteps Hptr Hnth Hin.
    apply dl_filter_no_bob.
    eapply compile_result_complete; try eassumption. apply ex_filter_wt.
  Qed.

  (* ================================================================= *)
  (* Example 2: a join of two tables, projected onto a report record    *)
  (* ================================================================= *)

  (* (1) the source program *)

  (* Three set-valued globals: employees [x0] as (did, name), departments [x1]
     as (did, dname), and a report [x2] as (dept, who).  One block:

       block 0:  x0, x1, x2 := x0, x1,
                   (join p from x0, d from x1 where p.did = d.did
                      produce { who = p.name, dept = d.dname })
                 return

     amy sits in department 1 and bob in department 2, and only department 1
     exists, so exactly one pair matches.  The produced record's fields are
     sorted by name, so the report's columns are (dept, who). *)

  Definition emp : list (string * type) := [("did", TInt); ("name", TString)].
  Definition dept : list (string * type) := [("did", TInt); ("dname", TString)].
  Definition rpt : list (string * type) := [("dept", TString); ("who", TString)].

  Definition mk_emp (d : Z) (n : string) : Value.value :=
    VRecord [("did", VInt d); ("name", VString n)].
  Definition mk_dept (d : Z) (n : string) : Value.value :=
    VRecord [("did", VInt d); ("dname", VString n)].

  Definition ex_join : cfg :=
    {| sig_blks :=
         {| sig := [TSet (TRecord emp); TSet (TRecord dept); TSet (TRecord rpt)];
            blks := [ Blk [ ELoc 0; ELoc 1;
                            EJoin (ELoc 0) (ELoc 1) "p" "d"
                              [ PEq (AAccess "p" "did") (AAccess "d" "did") ]
                              (RRecord [ ("who", AAccess "p" "name");
                                         ("dept", AAccess "d" "dname") ]) ]
                        FRet ] |};
       str_ptr := {| str := [ VSet [mk_emp 1 "amy"; mk_emp 2 "bob"];
                              VSet [mk_dept 1 "eng"];
                              VSet [] ];
                     ptr := Some 0 |} |}.

  Lemma ex_join_wt : well_typed_cfg (tenv := tenv_ex) ex_join.
  Proof. unfold well_typed_cfg, ex_join. wt. Qed.

  (* (2) the Datalog program the compiler produces from it *)

  (* Seventeen rules, in the same notation as above:

       blk0(0).
       mut0(0, 1, "amy").                             (* initial employees *)
       mut0(0, 2, "bob").
       mut1(0, 1, "eng").                             (* initial departments *)
       mut0(t+1, V0, V1) :- aux 0 0 0(t, V0, V1), blk0(t).
       aux 0 0 0(t, did, name) :- mut0(t, did, name).            (* x0 := x0 *)
       mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t).
       aux 0 1 0(t, did, dname) :- mut1(t, did, dname).          (* x1 := x1 *)
       mut2(t+1, V0, V1) :- aux 0 2 0(t, V0, V1), blk0(t).
       aux 0 2 0(t, D_dname, P_name) :- aux 0 2 2(t, P_did, P_name),
                                        aux 0 2 4(t, D_did, D_dname),
                                        aux 0 2 1(t, P_did = D_did).
       aux 0 2 1(t, true).
       aux 0 2 2(t, did, name) :- mut0(t, did, name).      (* the left operand *)
       aux 0 2 4(t, did, dname) :- mut1(t, did, dname).    (* the right operand *)
       terminate(t+1) :- blk0(t).
       res0(V0, V1) :- mut0(t, V0, V1), terminate(t).      (* the results *)
       res1(V0, V1) :- mut1(t, V0, V1), terminate(t).
       res2(V0, V1) :- mut2(t, V0, V1), terminate(t).

     The join's two operands get their own relations (2 and 4), the key test
     goes through the "true" relation (1) like a filter's guard, and the head
     builds the projected record directly. *)

  Definition dl_join : program := compile ex_join.

  Lemma dl_join_rule_count : List.length dl_join.(program.rules) = 17.
  Proof. reflexivity. Qed.

  (* (3) a record in the output of the Datalog program: amy works in
         engineering, so the join pairs her row with that department.  As in
         example 1 the result relation takes two halves: the row in [mut2] at
         step one, and the fact that the run has terminated by then *)

  Lemma dl_join_mut2_pair :
    program.interp dl_join (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 2);
                      normal_fact.args :=
                        [DVNat 1; DVString "eng"; DVString "amy"] |}).
  Proof.
    (* mut2(t+1, M0, M1) :- aux 0 2 0(t, M0, M1), blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (mut_rel 2);
               clause.args := [one_plus time; expr.var (dvar' (mut_var 0));
                               expr.var (dvar' (mut_var 1))] |})
      (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                         (dvar' (mut_var 0)) (DVString "eng"))
                (dvar' (mut_var 1)) (DVString "amy"))
      (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 2) 0;
                  normal_fact.args :=
                    [DVNat 0; DVString "eng"; DVString "amy"] |};
               {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
    - (* the join rule: both rows, and the key test *)
      eapply dl_step with
        (c := {| clause.rel := aux_rel' 0 (Some 2) 0;
                 clause.args := [time; expr.var (dvar' (access_var "d" "dname"));
                                 expr.var (dvar' (access_var "p" "name"))] |})
        (ctx := map.put (map.put (map.put (map.put
                   (map.put map.empty time_var (DVNat 0))
                   (dvar' (access_var "p" "did")) (DVInt 1))
                   (dvar' (access_var "p" "name")) (DVString "amy"))
                   (dvar' (access_var "d" "did")) (DVInt 1))
                   (dvar' (access_var "d" "dname")) (DVString "eng"))
        (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 2) 2;
                    normal_fact.args := [DVNat 0; DVInt 1; DVString "amy"] |};
                 {| normal_fact.rel := aux_rel' 0 (Some 2) 4;
                    normal_fact.args := [DVNat 0; DVInt 1; DVString "eng"] |};
                 {| normal_fact.rel := aux_rel' 0 (Some 2) 1;
                    normal_fact.args := [DVNat 0; DVBool true] |} ]).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { repeat apply Forall2_cons; try apply Forall2_nil;
          split; [ reflexivity | dl_interp | reflexivity | dl_interp
                 | reflexivity | dl_interp ]. }
      apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_cons;
        [ | apply Forall_nil ] ] ].
      + (* amy's row, read out of the first table *)
        eapply dl_step with
          (c := {| clause.rel := aux_rel' 0 (Some 2) 2;
                   clause.args := [time; expr.var (dvar' (attr_var "did"));
                                   expr.var (dvar' (attr_var "name"))] |})
          (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                             (dvar' (attr_var "did")) (DVInt 1))
                    (dvar' (attr_var "name")) (DVString "amy"))
          (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 0);
                      normal_fact.args := [DVNat 0; DVInt 1; DVString "amy"] |} ]).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_cons; [ | apply Forall2_nil ].
          split; [ reflexivity | dl_interp ]. }
        apply Forall_cons; [ | apply Forall_nil ].
        eapply dl_step with
          (c := {| clause.rel := glob_rel' (mut_rel 0);
                   clause.args := [zero; expr.app (fnZ (fn_ZLit 1)) [];
                                   expr.app (fnS (fn_SLit "amy")) []] |})
          (ctx := map.empty) (fs := @nil normal_fact).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_nil. }
        apply Forall_nil.
      + (* the engineering department, read out of the second table *)
        eapply dl_step with
          (c := {| clause.rel := aux_rel' 0 (Some 2) 4;
                   clause.args := [time; expr.var (dvar' (attr_var "did"));
                                   expr.var (dvar' (attr_var "dname"))] |})
          (ctx := map.put (map.put (map.put map.empty time_var (DVNat 0))
                             (dvar' (attr_var "did")) (DVInt 1))
                    (dvar' (attr_var "dname")) (DVString "eng"))
          (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args := [DVNat 0; DVInt 1; DVString "eng"] |} ]).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_cons; [ | apply Forall2_nil ].
          split; [ reflexivity | dl_interp ]. }
        apply Forall_cons; [ | apply Forall_nil ].
        eapply dl_step with
          (c := {| clause.rel := glob_rel' (mut_rel 1);
                   clause.args := [zero; expr.app (fnZ (fn_ZLit 1)) [];
                                   expr.app (fnS (fn_SLit "eng")) []] |})
          (ctx := map.empty) (fs := @nil normal_fact).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_nil. }
        apply Forall_nil.
      + (* the key test holds *)
        eapply dl_step with
          (c := {| clause.rel := aux_rel' 0 (Some 2) 1;
                   clause.args := [time; expr.app (fnB (fn_BLit true)) []] |})
          (ctx := map.put map.empty time_var (DVNat 0))
          (fs := @nil normal_fact).
        { dl_in. }
        { split; [ reflexivity | dl_interp ]. }
        { apply Forall2_nil. }
        apply Forall_nil.
    - eapply dl_step with
        (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
  Qed.

  Lemma dl_join_terminates :
    program.interp dl_join (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                      normal_fact.args := [DVNat 1] |}).
  Proof.
    (* terminate(t+1) :- blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' terminate_rel;
               clause.args := [one_plus time] |})
      (ctx := map.put map.empty time_var (DVNat 0))
      (fs := [ {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_cons; [ | apply Forall2_nil ].
      split; [ reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_nil ].
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
      (ctx := map.empty) (fs := @nil normal_fact).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_nil. }
    apply Forall_nil.
  Qed.

  Lemma dl_join_has_pair :
    program.interp dl_join (fun _ => False)
      (fact.normal {| normal_fact.rel := res_rel' 2;
                      normal_fact.args := [DVString "eng"; DVString "amy"] |}).
  Proof.
    (* res2(V0, V1) :- mut2(t, V0, V1), terminate(t) *)
    eapply dl_step with
      (c := {| clause.rel := res_rel' 2; clause.args := mut_args 2 |})
      (ctx := res_ctx (DVNat 1) [DVString "eng"; DVString "amy"])
      (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 2);
                  normal_fact.args :=
                    [DVNat 1; DVString "eng"; DVString "amy"] |};
               {| normal_fact.rel := glob_rel' terminate_rel;
                  normal_fact.args := [DVNat 1] |} ]).
    { dl_in. }
    { split; [ reflexivity | apply (res_ctx_args (DVNat 1)) ]. }
    { apply Forall2_cons.
      - split; [ reflexivity | ].
        apply Forall2_cons; [ | apply (res_ctx_args (DVNat 1)) ].
        constructor. apply res_ctx_time.
      - apply Forall2_cons; [ | apply Forall2_nil ].
        split; [ reflexivity | ].
        apply Forall2_cons; [ | apply Forall2_nil ].
        constructor. apply res_ctx_time. }
    apply Forall_cons; [ exact dl_join_mut2_pair | ].
    apply Forall_cons; [ exact dl_join_terminates | apply Forall_nil ].
  Qed.

  (* (4) hence the source program stops, and its report table holds that row *)

  Corollary src_join_has_pair :
    exists ts g_d v,
      cfg_steps (venv := venv_ex) ex_join.(sig_blks) ex_join.(str_ptr) ts
      = Some g_d /\
        g_d.(ptr) = None /\
        nth_error g_d.(str) 2 = Some v /\
        In [DVString "eng"; DVString "amy"] (lower_value v).
  Proof.
    eapply compile_result_sound; [ apply ex_join_wt | exact dl_join_has_pair ].
  Qed.

  (* (5) a record *not* in the output of the Datalog program.  Unlike example
         1, refuting this one needs to know what the two tables hold, so the
         proof first shows that block 0 copies them through unchanged, by
         induction on the timestamp, and only then refutes the key test *)

  (* block 0 assigns the employee table to itself, so its rows never change *)
  Lemma dl_join_mut0_back : forall t a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 0);
                        normal_fact.args := [DVNat (S t); a; b] |}) ->
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 0);
                        normal_fact.args := [DVNat t; a; b] |}).
  Proof.
    intros t a b H.
    dl_back H ctx1 Hargs1 Hh1 Hall1.
    - (* amy's initial row is at time 0 *) dl_not_init Hargs1.
    - (* and so is bob's *) dl_not_init Hargs1.
    - (* mut0(t+1, V0, V1) :- aux 0 0 0(t, V0, V1), blk0(t) *)
      inversion Hargs1 as [ | ? ? ? ? Ht Hq ]; subst.
      inversion Hq as [ | ? ? ? ? Ha Hq' ]; subst.
      inversion Hq' as [ | ? ? ? ? Hb _ ]; subst.
      apply interp_one_plus in Ht. destruct Ht as [n [Hn Ht]]. injection Hn as <-.
      inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
      apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcA;
        [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
      cbn [clause.rel] in HcA. subst nfA.
      pose proof (Forall_inv Hall1) as HdA.
      (* aux 0 0 0(t, did, name) :- mut0(t, did, name) *)
      dl_back HdA ctx2 Hargs2 Hh2 Hall2.
      inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
      inversion Hq2 as [ | ? ? ? ? Ha2 Hq2' ]; subst.
      inversion Hq2' as [ | ? ? ? ? Hb2 _ ]; subst.
      inversion Hh2 as [ | ? nfB ? fsB HcB _ ]; subst.
      apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcB;
        [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
      cbn [clause.rel] in HcB. subst nfB.
      exact (Forall_inv Hall2).
  Qed.

  Lemma dl_join_mut0_at_0 : forall a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 0);
                        normal_fact.args := [DVNat 0; a; b] |}) ->
      (a = DVInt 1 /\ b = DVString "amy") \/ (a = DVInt 2 /\ b = DVString "bob").
  Proof.
    intros a b H.
    dl_back H ctx1 Hargs1 Hh1 Hall1.
    - (* amy's initial row *)
      inversion Hargs1 as [ | ? ? ? ? Ht Hq ]; subst.
      inversion Hq as [ | ? ? ? ? Ha Hq' ]; subst.
      inversion Hq' as [ | ? ? ? ? Hb _ ]; subst.
      dl_lit Ha. dl_lit Hb. left. split; reflexivity.
    - (* bob's initial row *)
      inversion Hargs1 as [ | ? ? ? ? Ht Hq ]; subst.
      inversion Hq as [ | ? ? ? ? Ha Hq' ]; subst.
      inversion Hq' as [ | ? ? ? ? Hb _ ]; subst.
      dl_lit Ha. dl_lit Hb. right. split; reflexivity.
    - (* the store update concludes at a successor time *) dl_not_step Hargs1.
  Qed.

  (* so the employee table never holds anything else, at any time *)
  Lemma dl_join_mut0_inv : forall t a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 0);
                        normal_fact.args := [DVNat t; a; b] |}) ->
      (a = DVInt 1 /\ b = DVString "amy") \/ (a = DVInt 2 /\ b = DVString "bob").
  Proof.
    induction t; intros a b H.
    - apply dl_join_mut0_at_0, H.
    - apply IHt, dl_join_mut0_back, H.
  Qed.

  (* the same for the department table *)
  Lemma dl_join_mut1_back : forall t a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat (S t); a; b] |}) ->
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat t; a; b] |}).
  Proof.
    intros t a b H.
    dl_back H ctx1 Hargs1 Hh1 Hall1.
    - (* the initial department is at time 0 *) dl_not_init Hargs1.
    - (* mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t) *)
      inversion Hargs1 as [ | ? ? ? ? Ht Hq ]; subst.
      inversion Hq as [ | ? ? ? ? Ha Hq' ]; subst.
      inversion Hq' as [ | ? ? ? ? Hb _ ]; subst.
      apply interp_one_plus in Ht. destruct Ht as [n [Hn Ht]]. injection Hn as <-.
      inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
      apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcA;
        [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
      cbn [clause.rel] in HcA. subst nfA.
      pose proof (Forall_inv Hall1) as HdA.
      (* aux 0 1 0(t, did, dname) :- mut1(t, did, dname) *)
      dl_back HdA ctx2 Hargs2 Hh2 Hall2.
      inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
      inversion Hq2 as [ | ? ? ? ? Ha2 Hq2' ]; subst.
      inversion Hq2' as [ | ? ? ? ? Hb2 _ ]; subst.
      inversion Hh2 as [ | ? nfB ? fsB HcB _ ]; subst.
      apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcB;
        [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
      cbn [clause.rel] in HcB. subst nfB.
      exact (Forall_inv Hall2).
  Qed.

  Lemma dl_join_mut1_at_0 : forall a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat 0; a; b] |}) ->
      a = DVInt 1 /\ b = DVString "eng".
  Proof.
    intros a b H.
    dl_back H ctx1 Hargs1 Hh1 Hall1.
    - inversion Hargs1 as [ | ? ? ? ? Ht Hq ]; subst.
      inversion Hq as [ | ? ? ? ? Ha Hq' ]; subst.
      inversion Hq' as [ | ? ? ? ? Hb _ ]; subst.
      dl_lit Ha. dl_lit Hb. split; reflexivity.
    - dl_not_step Hargs1.
  Qed.

  Lemma dl_join_mut1_inv : forall t a b,
      program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat t; a; b] |}) ->
      a = DVInt 1 /\ b = DVString "eng".
  Proof.
    induction t; intros a b H.
    - apply dl_join_mut1_at_0, H.
    - apply IHt, dl_join_mut1_back, H.
  Qed.

  (* so the join can never pair bob with engineering: his department is 2 and
     engineering is 1, and the key test rejects the pair at every time *)
  Lemma dl_join_no_eng_bob_at : forall w,
    ~ program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 2);
                        normal_fact.args :=
                          w :: [DVString "eng"; DVString "bob"] |}).
  Proof.
    intros w H.
    (* mut2(t+1, V0, V1) :- aux 0 2 0(t, V0, V1), blk0(t) *)
    dl_back H ctx1 Hargs1 Hh1 Hall1.
    inversion Hargs1 as [ | ? ? ? ? Ht1 Hq1 ]; subst.
    inversion Hq1 as [ | ? ? ? ? Hd1 Hq1' ]; subst.
    inversion Hq1' as [ | ? ? ? ? Hp1 _ ]; subst.
    apply interp_one_plus in Ht1. destruct Ht1 as [n [Hn Ht1]]. subst w.
    inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
    apply (dl_hyp _ _ _ [DVNat n; DVString "eng"; DVString "bob"]) in HcA;
      [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
    cbn [clause.rel] in HcA. subst nfA.
    pose proof (Forall_inv Hall1) as HdA.
    (* the join rule: the two operands and the key test *)
    dl_back HdA ctx2 Hargs2 Hh2 Hall2.
    inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
    inversion Hq2 as [ | ? ? ? ? Hdn2 Hq2' ]; subst.
    inversion Hq2' as [ | ? ? ? ? Hpn2 _ ]; subst.
    inversion Hh2 as [ | ? nfP ? fsP HcP Hh2' ]; subst.
    inversion Hh2' as [ | ? nfD ? fsD HcD Hh2'' ]; subst.
    inversion Hh2'' as [ | ? nfG ? fsG HcG _ ]; subst.
    pose proof (Forall_inv Hall2) as HdP.
    pose proof (Forall_inv (Forall_inv_tail Hall2)) as HdD.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail Hall2))) as HdG.
    (* the employee operand reads a row whose name is bob *)
    destruct HcP as [HrelP HargsP]. destruct nfP as [relP argsP].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in HrelP, HargsP.
    subst relP.
    inversion HargsP as [ | ? vtP ? ? HtP HqP ]; subst.
    inversion HqP as [ | ? pd ? ? HpdP HqP' ]; subst.
    inversion HqP' as [ | ? pn ? ? HpnP _ ]; subst.
    assert (vtP = DVNat n) by (eapply expr.interp_det; eassumption). subst vtP.
    assert (pn = DVString "bob") by (eapply expr.interp_det; eassumption).
    subst pn.
    (* aux 0 2 2(t, did, name) :- mut0(t, did, name), so bob's did is 2 *)
    dl_back HdP ctx3 Hargs3 Hh3 Hall3.
    inversion Hargs3 as [ | ? ? ? ? Ht3 Hq3 ]; subst.
    inversion Hq3 as [ | ? ? ? ? Ha3 Hq3' ]; subst.
    inversion Hq3' as [ | ? ? ? ? Hb3 _ ]; subst.
    inversion Hh3 as [ | ? nfM ? fsM HcM _ ]; subst.
    apply (dl_hyp _ _ _ [DVNat n; pd; DVString "bob"]) in HcM;
      [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
    cbn [clause.rel] in HcM. subst nfM.
    pose proof (dl_join_mut0_inv _ _ _ (Forall_inv Hall3)) as Hpd.
    destruct Hpd as [ [_ Hbad] | [Hpd _] ]; [ discriminate Hbad | subst pd ].
    (* the department operand reads a row named engineering *)
    destruct HcD as [HrelD HargsD]. destruct nfD as [relD argsD].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in HrelD, HargsD.
    subst relD.
    inversion HargsD as [ | ? vtD ? ? HtD HqD ]; subst.
    inversion HqD as [ | ? dd ? ? HddD HqD' ]; subst.
    inversion HqD' as [ | ? dn ? ? HdnD _ ]; subst.
    assert (vtD = DVNat n) by (eapply expr.interp_det; eassumption). subst vtD.
    assert (dn = DVString "eng") by (eapply expr.interp_det; eassumption).
    subst dn.
    (* aux 0 2 4(t, did, dname) :- mut1(t, did, dname), so engineering is 1 *)
    dl_back HdD ctx4 Hargs4 Hh4 Hall4.
    inversion Hargs4 as [ | ? ? ? ? Ht4 Hq4 ]; subst.
    inversion Hq4 as [ | ? ? ? ? Ha4 Hq4' ]; subst.
    inversion Hq4' as [ | ? ? ? ? Hb4 _ ]; subst.
    inversion Hh4 as [ | ? nfN ? fsN HcN _ ]; subst.
    apply (dl_hyp _ _ _ [DVNat n; dd; DVString "eng"]) in HcN;
      [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
    cbn [clause.rel] in HcN. subst nfN.
    pose proof (dl_join_mut1_inv _ _ _ (Forall_inv Hall4)) as Hdd.
    destruct Hdd as [Hdd _]. subst dd.
    (* so the key test would have to make [2 = 1] true *)
    destruct HcG as [HrelG HargsG]. destruct nfG as [relG argsG].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in HrelG, HargsG.
    subst relG.
    inversion HargsG as [ | ? vtG ? ? HtG HqG ]; subst.
    inversion HqG as [ | ? vg ? ? HvG _ ]; subst.
    dl_back HdG ctx5 Hargs5 Hh5 Hall5.
    inversion Hargs5 as [ | ? ? ? ? Ht5 Hq5 ]; subst.
    inversion Hq5 as [ | ? ? ? ? Htrue _ ]; subst.
    apply interp_blit in Htrue. subst vg.
    apply interp_app_inv' in HvG. destruct HvG as [vs [Hvs Hfn]].
    inversion Hvs as [ | ? v1 ? ? Hv1 Hvs' ]; subst.
    inversion Hvs' as [ | ? v2 ? ? Hv2 Hvs'' ]; subst.
    inversion Hvs''; subst.
    assert (v1 = DVInt 2) by (eapply expr.interp_det; eassumption). subst v1.
    assert (v2 = DVInt 1) by (eapply expr.interp_det; eassumption). subst v2.
    cbn in Hfn. discriminate Hfn.
  Qed.

  Lemma dl_join_no_eng_bob :
    ~ program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 2;
                        normal_fact.args :=
                          [DVString "eng"; DVString "bob"] |}).
  Proof.
    intros H. unfold dl_join, compile in H.
    apply result_fact_inv in H; [ | apply lower_dprog_core_res_free ].
    destruct H as [n [w [_ [_ [Hmut _]]]]].
    eapply dl_join_no_eng_bob_at.
    eapply interp_incl_tgt; [ | exact Hmut ].
    unfold lower_dprog, with_results. apply incl_appl, incl_refl.
  Qed.

  (* (6) hence no terminating state of the source program reports bob in
         engineering *)

  Corollary src_join_no_eng_bob :
    forall ts g_d v,
      cfg_steps (venv := venv_ex) ex_join.(sig_blks) ex_join.(str_ptr) ts
      = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) 2 = Some v ->
      ~ In [DVString "eng"; DVString "bob"] (lower_value v).
  Proof.
    intros ts g_d v Hsteps Hptr Hnth Hin.
    apply dl_join_no_eng_bob.
    eapply compile_result_complete; try eassumption. apply ex_join_wt.
  Qed.

  (* ================================================================= *)
  (* Example 3: a loop -- the flag alternates, then the program exits    *)
  (* ================================================================= *)

  (* (1) the source program *)

  (* A boolean flag [x0] and a set [x1].  Block 0 flips the flag, inserts a row
     into the set, and branches on the flag; block 1 keeps both and returns:

       block 0:  x0, x1 := (not x0), (insert {age = 1, name = "a"} into x1)
                 if x0 then goto 0 else goto 1
       block 1:  x0, x1 := x0, x1
                 return

     Both the assignments and the branch read the store from *before* the step,
     so the branch tests the old flag.  Starting from [x0 = true] with [x1]
     empty: block 0 runs, the flag becomes false and the row is inserted, and
     control returns to block 0; it runs again, the flag becomes true, the
     second insertion changes nothing, and control leaves the loop for block 1,
     which returns. *)

  Definition ex_loop : cfg :=
    {| sig_blks :=
         {| sig := [TBool; TSet (TRecord person)];
            blks :=
              [ Blk [ EAtom (ANot (ALoc 0));
                      ESetInsert (RRecord [("age", AInt 1); ("name", AString "a")])
                        (ELoc 1) ]
                  (FIf (EAtom (ALoc 0)) 0 1);
                Blk [ EAtom (ALoc 0); ELoc 1 ] FRet ] |};
       str_ptr := {| str := [VBool true; VSet []]; ptr := Some 0 |} |}.

  Lemma ex_loop_wt : well_typed_cfg (tenv := tenv_ex) ex_loop.
  Proof. unfold well_typed_cfg, ex_loop. wt. Qed.

  (* (2) the Datalog program the compiler produces from it *)

  (* Eighteen rules -- two blocks, so the auxiliary relations carry the block
     number as well; [aux b _ a] is the relation for block [b]'s branch
     condition, [aux_rel' b None a]:

       blk0(0).                                       (* initial program counter *)
       mut0(0, true).                                 (* initial flag; x1 is empty *)
       mut0(t+1, V) :- aux 0 0 0(t, V), blk0(t).
       aux 0 0 0(t, not V) :- mut0(t, V).                       (* x0 := not x0 *)
       mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t).
       aux 0 1 0(t, 1, "a").                              (* the inserted row *)
       aux 0 1 0(t, age, name) :- aux 0 1 1(t, age, name).   (* and the old rows *)
       aux 0 1 1(t, age, name) :- mut1(t, age, name).
       aux 0 _ 0(t, V) :- mut0(t, V).                    (* the branch condition *)
       blk0(t+1) :- blk0(t), aux 0 _ 0(t, true).                  (* back edge *)
       blk1(t+1) :- blk0(t), aux 0 _ 0(t, false).                 (* exit edge *)
       mut0(t+1, V) :- aux 1 0 0(t, V), blk1(t).
       aux 1 0 0(t, V) :- mut0(t, V).
       mut1(t+1, V0, V1) :- aux 1 1 0(t, V0, V1), blk1(t).
       aux 1 1 0(t, age, name) :- mut1(t, age, name).
       terminate(t+1) :- blk1(t).
       res0(V) :- mut0(t, V), terminate(t).                (* the results *)
       res1(V0, V1) :- mut1(t, V0, V1), terminate(t).

     Set insertion becomes two rules for one relation: the new row, and a copy
     of whatever the old set held.  Termination is reachable only through
     block 1, which is what the proof of (5) exploits. *)

  Definition dl_loop : program := compile ex_loop.

  Lemma dl_loop_rule_count : List.length dl_loop.(program.rules) = 18.
  Proof. reflexivity. Qed.

  (* (3) a record in the output of the Datalog program: the flag starts [true],
         so after one step control is back at the head of the loop.  That is a
         statement about one step, so it is timestamped; the result-level fact
         for this program follows it below *)

  Lemma dl_loop_repeats :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (blk_rel 0);
                      normal_fact.args := [DVNat 1] |}).
  Proof.
    (* blk0(t+1) :- blk0(t), aux 0 _ 0(t, true) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (blk_rel 0);
               clause.args := [one_plus time] |})
      (ctx := map.put map.empty time_var (DVNat 0))
      (fs := [ {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |};
               {| normal_fact.rel := aux_rel' 0 None 0;
                  normal_fact.args := [DVNat 0; DVBool true] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
    - (* the initial program counter *)
      eapply dl_step with
        (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
    - (* the branch condition reads the flag *)
      eapply dl_step with
        (c := {| clause.rel := aux_rel' 0 None 0;
                 clause.args := [time; expr.var (dvar' (mut_var 0))] |})
        (ctx := map.put (map.put map.empty time_var (DVNat 0))
                  (dvar' (mut_var 0)) (DVBool true))
        (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 0);
                    normal_fact.args := [DVNat 0; DVBool true] |} ]).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_cons; [ | apply Forall2_nil ].
        split; [ reflexivity | dl_interp ]. }
      apply Forall_cons; [ | apply Forall_nil ].
      (* the initial store *)
      eapply dl_step with
        (c := {| clause.rel := glob_rel' (mut_rel 0);
                 clause.args := [zero; expr.app (fnB (fn_BLit true)) []] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
  Qed.

  (* (4) hence the source program is back at block 0 after one step, and --
         via the result relation -- it does eventually stop with the inserted
         row in its set *)

  Corollary src_loop_repeats :
    match cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) 1 with
    | Some g_d => g_d.(ptr) = Some 0
    | None => False
    end.
  Proof.
    pose proof (compile_sound ex_loop ex_loop_wt (blk_rel 0) [] 1
                  dl_loop_repeats) as Hst.
    destruct_match_hyp; intuition idtac.
    unfold lower_state, lower_str, lower_ptr in *; cbn in *.
    intuition idtac; cbn in *.
    - repeat destruct_exists; intuition idtac.
      discriminate.
    - destruct_match_hyp; try discriminate.
      injection H; intros; subst; reflexivity.
  Qed.

  (* and the whole run, at the result level: the flag is false at step one, so
     the second pass through block 0 leaves the loop, block 1 returns, and the
     row inserted on the first pass survives into the result relation.  The
     chain below follows that trace fact by fact *)

  (* x0 := not x0, so the flag is false one step in *)
  Lemma dl_loop_flag_false_at_1 :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 0);
                      normal_fact.args := [DVNat 1; DVBool false] |}).
  Proof.
    (* mut0(t+1, V) :- aux 0 0 0(t, V), blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (mut_rel 0);
               clause.args := [one_plus time; expr.var (dvar' (mut_var 0))] |})
      (hyps := [ {| clause.rel := aux_rel' 0 (Some 0) 0;
                    clause.args := [time; expr.var (dvar' (mut_var 0))] |};
                 {| clause.rel := glob_rel' (blk_rel 0);
                    clause.args := [time] |} ])
      (ctx := map.put (map.put map.empty time_var (DVNat 0))
                (dvar' (mut_var 0)) (DVBool false))
      (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 0) 0;
                  normal_fact.args := [DVNat 0; DVBool false] |};
               {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 0] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
    - (* aux 0 0 0(t, not V) :- mut0(t, V), with V the initial [true] *)
      eapply dl_step with
        (c := {| clause.rel := aux_rel' 0 (Some 0) 0;
                 clause.args := [time;
                                 expr.app (fnB fn_Not)
                                   [expr.var (dvar' (mut_var 0))]] |})
        (ctx := map.put (map.put map.empty time_var (DVNat 0))
                  (dvar' (mut_var 0)) (DVBool true))
        (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 0);
                    normal_fact.args := [DVNat 0; DVBool true] |} ]).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_cons; [ | apply Forall2_nil ].
        split; [ reflexivity | dl_interp ]. }
      apply Forall_cons; [ | apply Forall_nil ].
      eapply dl_step with
        (c := {| clause.rel := glob_rel' (mut_rel 0);
                 clause.args := [zero; expr.app (fnB (fn_BLit true)) []] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
    - eapply dl_step with
        (c := {| clause.rel := glob_rel' (blk_rel 0); clause.args := [zero] |})
        (ctx := map.empty) (fs := @nil normal_fact).
      { dl_in. }
      { split; [ reflexivity | dl_interp ]. }
      { apply Forall2_nil. }
      apply Forall_nil.
  Qed.

  (* so the second pass through block 0 takes the exit edge *)
  Lemma dl_loop_exits :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (blk_rel 1);
                      normal_fact.args := [DVNat 2] |}).
  Proof.
    (* blk1(t+1) :- blk0(t), aux 0 _ 0(t, false) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (blk_rel 1);
               clause.args := [one_plus time] |})
      (ctx := map.put map.empty time_var (DVNat 1))
      (fs := [ {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 1] |};
               {| normal_fact.rel := aux_rel' 0 None 0;
                  normal_fact.args := [DVNat 1; DVBool false] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ exact dl_loop_repeats | ].
    apply Forall_cons; [ | apply Forall_nil ].
    (* the branch condition reads the flag, which is now false *)
    eapply dl_step with
      (c := {| clause.rel := aux_rel' 0 None 0;
               clause.args := [time; expr.var (dvar' (mut_var 0))] |})
      (ctx := map.put (map.put map.empty time_var (DVNat 1))
                (dvar' (mut_var 0)) (DVBool false))
      (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 0);
                  normal_fact.args := [DVNat 1; DVBool false] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_cons; [ | apply Forall2_nil ].
      split; [ reflexivity | dl_interp ]. }
    apply Forall_cons; [ exact dl_loop_flag_false_at_1 | apply Forall_nil ].
  Qed.

  (* block 1 returns, so the run is over at step three *)
  Lemma dl_loop_terminates :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                      normal_fact.args := [DVNat 3] |}).
  Proof.
    (* terminate(t+1) :- blk1(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' terminate_rel;
               clause.args := [one_plus time] |})
      (ctx := map.put map.empty time_var (DVNat 2))
      (fs := [ {| normal_fact.rel := glob_rel' (blk_rel 1);
                  normal_fact.args := [DVNat 2] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_cons; [ | apply Forall2_nil ].
      split; [ reflexivity | dl_interp ]. }
    apply Forall_cons; [ exact dl_loop_exits | apply Forall_nil ].
  Qed.

  (* the insertion on the first pass *)
  Lemma dl_loop_row_at_2 :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args :=
                        [DVNat 2; DVInt 1; DVString "a"] |}).
  Proof.
    (* mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (mut_rel 1);
               clause.args := [one_plus time; expr.var (dvar' (mut_var 0));
                               expr.var (dvar' (mut_var 1))] |})
      (hyps := [ {| clause.rel := aux_rel' 0 (Some 1) 0;
                    clause.args := [time; expr.var (dvar' (mut_var 0));
                                    expr.var (dvar' (mut_var 1))] |};
                 {| clause.rel := glob_rel' (blk_rel 0);
                    clause.args := [time] |} ])
      (ctx := map.put (map.put (map.put map.empty time_var (DVNat 1))
                         (dvar' (mut_var 0)) (DVInt 1))
                (dvar' (mut_var 1)) (DVString "a"))
      (fs := [ {| normal_fact.rel := aux_rel' 0 (Some 1) 0;
                  normal_fact.args := [DVNat 1; DVInt 1; DVString "a"] |};
               {| normal_fact.rel := glob_rel' (blk_rel 0);
                  normal_fact.args := [DVNat 1] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ exact dl_loop_repeats
                                              | apply Forall_nil ] ].
    (* the inserted row is a fact rule, at every time *)
    eapply dl_step with
      (c := {| clause.rel := aux_rel' 0 (Some 1) 0;
               clause.args := [time; expr.app (fnZ (fn_ZLit 1)) [];
                               expr.app (fnS (fn_SLit "a")) []] |})
      (ctx := map.put map.empty time_var (DVNat 1))
      (fs := @nil normal_fact).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_nil. }
    apply Forall_nil.
  Qed.

  (* block 1 copies the set through, so the row is still there when the run
     stops *)
  Lemma dl_loop_row_at_3 :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args :=
                        [DVNat 3; DVInt 1; DVString "a"] |}).
  Proof.
    (* mut1(t+1, V0, V1) :- aux 1 1 0(t, V0, V1), blk1(t) *)
    eapply dl_step with
      (c := {| clause.rel := glob_rel' (mut_rel 1);
               clause.args := [one_plus time; expr.var (dvar' (mut_var 0));
                               expr.var (dvar' (mut_var 1))] |})
      (hyps := [ {| clause.rel := aux_rel' 1 (Some 1) 0;
                    clause.args := [time; expr.var (dvar' (mut_var 0));
                                    expr.var (dvar' (mut_var 1))] |};
                 {| clause.rel := glob_rel' (blk_rel 1);
                    clause.args := [time] |} ])
      (ctx := map.put (map.put (map.put map.empty time_var (DVNat 2))
                         (dvar' (mut_var 0)) (DVInt 1))
                (dvar' (mut_var 1)) (DVString "a"))
      (fs := [ {| normal_fact.rel := aux_rel' 1 (Some 1) 0;
                  normal_fact.args := [DVNat 2; DVInt 1; DVString "a"] |};
               {| normal_fact.rel := glob_rel' (blk_rel 1);
                  normal_fact.args := [DVNat 2] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { repeat apply Forall2_cons; try apply Forall2_nil;
        split; [ reflexivity | dl_interp | reflexivity | dl_interp ]. }
    apply Forall_cons; [ | apply Forall_cons; [ exact dl_loop_exits
                                              | apply Forall_nil ] ].
    (* aux 1 1 0(t, age, name) :- mut1(t, age, name) *)
    eapply dl_step with
      (c := {| clause.rel := aux_rel' 1 (Some 1) 0;
               clause.args := [time; expr.var (dvar' (attr_var "age"));
                               expr.var (dvar' (attr_var "name"))] |})
      (ctx := map.put (map.put (map.put map.empty time_var (DVNat 2))
                         (dvar' (attr_var "age")) (DVInt 1))
                (dvar' (attr_var "name")) (DVString "a"))
      (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 1);
                  normal_fact.args := [DVNat 2; DVInt 1; DVString "a"] |} ]).
    { dl_in. }
    { split; [ reflexivity | dl_interp ]. }
    { apply Forall2_cons; [ | apply Forall2_nil ].
      split; [ reflexivity | dl_interp ]. }
    apply Forall_cons; [ exact dl_loop_row_at_2 | apply Forall_nil ].
  Qed.

  Lemma dl_loop_has_row :
    program.interp dl_loop (fun _ => False)
      (fact.normal {| normal_fact.rel := res_rel' 1;
                      normal_fact.args := [DVInt 1; DVString "a"] |}).
  Proof.
    (* res1(V0, V1) :- mut1(t, V0, V1), terminate(t) *)
    eapply dl_step with
      (c := {| clause.rel := res_rel' 1; clause.args := mut_args 2 |})
      (ctx := res_ctx (DVNat 3) [DVInt 1; DVString "a"])
      (fs := [ {| normal_fact.rel := glob_rel' (mut_rel 1);
                  normal_fact.args := [DVNat 3; DVInt 1; DVString "a"] |};
               {| normal_fact.rel := glob_rel' terminate_rel;
                  normal_fact.args := [DVNat 3] |} ]).
    { dl_in. }
    { split; [ reflexivity | apply (res_ctx_args (DVNat 3)) ]. }
    { apply Forall2_cons.
      - split; [ reflexivity | ].
        apply Forall2_cons; [ | apply (res_ctx_args (DVNat 3)) ].
        constructor. apply res_ctx_time.
      - apply Forall2_cons; [ | apply Forall2_nil ].
        split; [ reflexivity | ].
        apply Forall2_cons; [ | apply Forall2_nil ].
        constructor. apply res_ctx_time. }
    apply Forall_cons; [ exact dl_loop_row_at_3 | ].
    apply Forall_cons; [ exact dl_loop_terminates | apply Forall_nil ].
  Qed.

  (* hence the loop does stop, with that row in its set *)

  Corollary src_loop_has_row :
    exists ts g_d v,
      cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) ts
      = Some g_d /\
        g_d.(ptr) = None /\
        nth_error g_d.(str) 1 = Some v /\
        In [DVInt 1; DVString "a"] (lower_value v).
  Proof.
    eapply compile_result_sound; [ apply ex_loop_wt | exact dl_loop_has_row ].
  Qed.

  (* (5) a record *not* in the output of the Datalog program: whatever the run
         does, the set only ever holds the one inserted row, so no other row
         can reach the result relation *)

  (* the loop invariant: the set never holds anything but the inserted row.
     Block 0 either inserts that row or copies the set through, and block 1
     copies it through, so induction on the timestamp suffices *)
  Lemma dl_loop_mut1_inv : forall t a b,
      program.interp dl_loop (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat t; a; b] |}) ->
      a = DVInt 1 /\ b = DVString "a".
  Proof.
    induction t; intros a b H.
    - (* the set starts empty, so nothing concludes [mut1] at time 0 *)
      dl_back H ctx1 Hargs1 Hh1 Hall1; dl_not_step Hargs1.
    - dl_back H ctx1 Hargs1 Hh1 Hall1.
      + (* mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t) *)
        inversion Hargs1 as [ | ? ? ? ? Ht1 Hq1 ]; subst.
        inversion Hq1 as [ | ? ? ? ? Ha1 Hq1' ]; subst.
        inversion Hq1' as [ | ? ? ? ? Hb1 _ ]; subst.
        apply interp_one_plus in Ht1. destruct Ht1 as [n [Hn Ht1]].
        injection Hn as <-.
        inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
        apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcA;
          [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
        cbn [clause.rel] in HcA. subst nfA.
        pose proof (Forall_inv Hall1) as HdA.
        dl_back HdA ctx2 Hargs2 Hh2 Hall2.
        * (* the inserted row is a fact rule *)
          inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
          inversion Hq2 as [ | ? ? ? ? Ha2 Hq2' ]; subst.
          inversion Hq2' as [ | ? ? ? ? Hb2 _ ]; subst.
          dl_lit Ha2. dl_lit Hb2. split; reflexivity.
        * (* the old rows come from the set one step earlier *)
          inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
          inversion Hq2 as [ | ? ? ? ? Ha2 Hq2' ]; subst.
          inversion Hq2' as [ | ? ? ? ? Hb2 _ ]; subst.
          inversion Hh2 as [ | ? nfB ? fsB HcB _ ]; subst.
          apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcB;
            [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
          cbn [clause.rel] in HcB. subst nfB.
          pose proof (Forall_inv Hall2) as HdB.
          dl_back HdB ctx3 Hargs3 Hh3 Hall3.
          inversion Hargs3 as [ | ? ? ? ? Ht3 Hq3 ]; subst.
          inversion Hq3 as [ | ? ? ? ? Ha3 Hq3' ]; subst.
          inversion Hq3' as [ | ? ? ? ? Hb3 _ ]; subst.
          inversion Hh3 as [ | ? nfC ? fsC HcC _ ]; subst.
          apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcC;
            [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
          cbn [clause.rel] in HcC. subst nfC.
          exact (IHt _ _ (Forall_inv Hall3)).
      + (* mut1(t+1, V0, V1) :- aux 1 1 0(t, V0, V1), blk1(t) *)
        inversion Hargs1 as [ | ? ? ? ? Ht1 Hq1 ]; subst.
        inversion Hq1 as [ | ? ? ? ? Ha1 Hq1' ]; subst.
        inversion Hq1' as [ | ? ? ? ? Hb1 _ ]; subst.
        apply interp_one_plus in Ht1. destruct Ht1 as [n [Hn Ht1]].
        injection Hn as <-.
        inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
        apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcA;
          [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
        cbn [clause.rel] in HcA. subst nfA.
        pose proof (Forall_inv Hall1) as HdA.
        (* aux 1 1 0(t, age, name) :- mut1(t, age, name) *)
        dl_back HdA ctx2 Hargs2 Hh2 Hall2.
        inversion Hargs2 as [ | ? ? ? ? Ht2 Hq2 ]; subst.
        inversion Hq2 as [ | ? ? ? ? Ha2 Hq2' ]; subst.
        inversion Hq2' as [ | ? ? ? ? Hb2 _ ]; subst.
        inversion Hh2 as [ | ? nfB ? fsB HcB _ ]; subst.
        apply (dl_hyp _ _ _ [DVNat t; a; b]) in HcB;
          [ | repeat apply Forall2_cons; try apply Forall2_nil; assumption ].
        cbn [clause.rel] in HcB. subst nfB.
        exact (IHt _ _ (Forall_inv Hall2)).
  Qed.

  (* [result_fact_inv] hands back an arbitrary [dvalue] for the timestamp; both
     rules concluding [mut1] put a successor there, so it is a number *)
  Lemma dl_loop_mut1_nat : forall w a b,
      program.interp dl_loop (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [w; a; b] |}) ->
      exists t, w = DVNat t.
  Proof.
    intros w a b H.
    dl_back H ctx1 Hargs1 Hh1 Hall1;
      inversion Hargs1 as [ | ? ? ? ? Ht1 _ ]; subst;
      apply interp_one_plus in Ht1; destruct Ht1 as [n [Hn _]]; subst w;
      eexists; reflexivity.
  Qed.

  Lemma dl_loop_no_other_row :
    ~ program.interp dl_loop (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 1;
                        normal_fact.args := [DVInt 2; DVString "b"] |}).
  Proof.
    intros H. unfold dl_loop, compile in H.
    apply result_fact_inv in H; [ | apply lower_dprog_core_res_free ].
    destruct H as [n [w [_ [_ [Hmut _]]]]].
    assert (Hmut' : program.interp dl_loop (fun _ => False)
                      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                                      normal_fact.args :=
                                        [w; DVInt 2; DVString "b"] |})).
    { unfold dl_loop, compile. eapply interp_incl_tgt; [ | exact Hmut ].
      unfold lower_dprog, with_results. apply incl_appl, incl_refl. }
    destruct (dl_loop_mut1_nat _ _ _ Hmut') as [t Hw]. subst w.
    apply dl_loop_mut1_inv in Hmut'. destruct Hmut' as [Hbad _]. discriminate.
  Qed.

  (* (6) hence no terminating state of the source program holds that row *)

  Corollary src_loop_no_other_row :
    forall ts g_d v,
      cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) ts
      = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) 1 = Some v ->
      ~ In [DVInt 2; DVString "b"] (lower_value v).
  Proof.
    intros ts g_d v Hsteps Hptr Hnth Hin.
    apply dl_loop_no_other_row.
    eapply compile_result_complete; try eassumption. apply ex_loop_wt.
  Qed.

  (* the timestamped completeness theorem is still the one to use for facts
     about a particular step.  For instance the program has not terminated
     after one step, because terminating needs control to have reached block 1,
     which cannot happen at time 0 *)

  Lemma dl_loop_not_done_at_1 :
    ~ program.interp dl_loop (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                        normal_fact.args := [DVNat 1] |}).
  Proof.
    intros H1.
    apply dl_invert in H1. destruct H1 as [ [] | [rl1 [l1 [Hin1 [Hi1 Hall1]]]] ].
    dl_rules Hin1 Hi1.
    apply rule_impl_interp_inv in Hi1.
    destruct Hi1 as [ctx1 [fs1 [Hc1 [Hh1 Hl1]]]].
    destruct Hc1 as [Hrel1 Hargs1].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel1, Hargs1.
    rewrite Hl1 in Hall1. rewrite Forall_map in Hall1.
    inversion Hargs1 as [ | ? ? ? ? Ht1 _ ]; subst.
    apply interp_one_plus in Ht1. destruct Ht1 as [n1 [Hn1 Ht1]].
    injection Hn1 as <-.
    inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
    pose proof (Forall_inv Hall1) as HdA.
    assert (HargsA : nfA.(normal_fact.args) = [DVNat 0]).
    { eapply clause_args_det; [ exact HcA | ]. cbn [clause.args].
      apply Forall2_cons; [ exact Ht1 | apply Forall2_nil ]. }
    destruct HcA as [HrelA _].
    destruct nfA as [relA argsA].
    cbn [clause.rel normal_fact.rel normal_fact.args] in HrelA, HargsA.
    subst relA argsA.
    (* control reaches block 1 only at a successor time *)
    apply dl_invert in HdA. destruct HdA as [ [] | [rl2 [l2 [Hin2 [Hi2 Hall2]]]] ].
    dl_rules Hin2 Hi2.
    apply rule_impl_interp_inv in Hi2.
    destruct Hi2 as [ctx2 [fs2 [Hc2 [Hh2 Hl2]]]].
    destruct Hc2 as [Hrel2 Hargs2].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel2, Hargs2.
    inversion Hargs2 as [ | ? ? ? ? Ht2 _ ]; subst.
    apply interp_one_plus in Ht2. destruct Ht2 as [n2 [Hn2 _]]. discriminate Hn2.
  Qed.

  Corollary src_loop_not_done_at_1 :
    forall g_d,
      cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) 1
      = Some g_d ->
      g_d.(ptr) <> None.
  Proof.
    intros g_d Hsteps Hptr.
    apply dl_loop_not_done_at_1.
    eapply compile_complete; [ apply ex_loop_wt | exact Hsteps | ].
    right. rewrite Hptr. reflexivity.
  Qed.
End Examples.
