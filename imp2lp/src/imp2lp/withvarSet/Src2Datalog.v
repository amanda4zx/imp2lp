From imp2lp.withvarSet Require Import SrcLang Intermediate Utils TargetLang Src2IR IR2Datalog Results.
From imp2lp Require Import Value MyTactics.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.
From coqutil Require Map.SortedListString.

Import ListNotations.

(* Composition of the two phases: from the CFG source language to plain
   Datalog.  This is the only file that depends on both phases.

   Definitions and correctness criteria only; no proofs yet. *)

(* The arity of each mutable variable's relation, read off the source signature *)
Definition arities_of (g_sig : list type) : list nat :=
  List.map (fun t => List.length (args_of_type t)) g_sig.

Section WithMap.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.
  Context {tenv : map.map String.string type} {tenv_ok : map.ok tenv}.
  Context {venv : map.map String.string Value.value} {venv_ok : map.ok venv}.

  Definition compile (g : cfg) : program :=
    tgt_program (lower_dprog (arities_of g.(sig_blks).(sig)) (lower_cfg g.(sig_blks).(sig) g)).

  (* Phase 1 produces a well-formed IR program, so that phase 2's criteria apply
     to it.  The witness is the assembled family of auxiliary-relation arities. *)
  Lemma lower_cfg_dprog_wf :
    forall (g : cfg),
      well_typed_cfg g ->
      exists aux,
        dprog_wf (arities_of g.(sig_blks).(sig)) aux (lower_cfg g.(sig_blks).(sig) g).
  Proof.
    intros g Hwt.
    pose proof Hwt as Hwt'. unfold well_typed_cfg in Hwt'.
    destruct Hwt' as (Hsig & Hblks & Hstr & Hptr).
    exists (fun b x a =>
         match nth_error g.(sig_blks).(blks) b with
         | Some (Blk asgns fl) =>
             match x with
             | Some i =>
                 match nth_error asgns i with
                 | Some e => aux_arity g.(sig_blks).(sig) map.empty 0 e a
                 | None => 0
                 end
             | None =>
                 match fl with
                 | FIf q _ _ => aux_arity g.(sig_blks).(sig) map.empty 0 q a
                 | _ => 0
                 end
             end
         | None => 0
         end).
    split.
    - (* the init module *)
      unfold init_module_wf. split; [ | reflexivity ].
      cbn [lower_cfg mk_dprog dprog_init mk_module program.rules].
      apply Forall_cons.
      { destruct (ptr (str_ptr g)); cbn [lower_init_ptr mk_rule mk_clause]; reflexivity. }
      unfold lower_init_str. apply Forall_apply_with_idx.
      intros i v Hnth.
      rewrite Forall_map.
      edestruct Forall2_nth_error_l as [t [Hsigt Hvt]]; [ exact Hstr | exact Hnth | ].
      assert (Hwf : type_wf t).
      { unfold sig_wf in Hsig. rewrite Forall_forall in Hsig.
        apply Hsig. eapply nth_error_In. exact Hsigt. }
      pose proof (lower_value_reified_length _ _ Hwf Hvt) as Hlen.
      eapply Forall_impl; [ | exact Hlen ].
      intros vs' Hvs'. cbn [mk_rule mk_clause clause.rel clause.args].
      cbn [glob_arity]. rewrite Hvs'.
      unfold arities_of. erewrite nth_error_nth; [ reflexivity | ].
      rewrite nth_error_map, Hsigt. reflexivity.
    - (* the blocks *)
      intros b blk Hnth.
      cbn [lower_cfg mk_dprog dprog_blks] in Hnth.
      rewrite nth_error_map in Hnth.
      destruct (nth_error (blks (sig_blks g)) b) as [blk0 | ] eqn:Eblk;
        cbn in Hnth; [ | discriminate ].
      injection Hnth as <-.
      destruct blk0 as [asgns fl].
      rewrite Forall_forall in Hblks.
      specialize (Hblks _ (nth_error_In _ _ Eblk)).
      unfold well_typed_block in Hblks. destruct Hblks as [Hasgns Hflow].
      unfold well_typed_asgns in Hasgns.
      unfold dblock_wf. cbn [lower_block mk_dblock dblock_asgns dblock_fl].
      split; [ | split ].
      + rewrite length_map. unfold arities_of. rewrite length_map.
        eapply Forall2_length. eassumption.
      + intros x m n Hm Hn.
        rewrite nth_error_map in Hm.
        destruct (nth_error asgns x) as [e | ] eqn:Ex; cbn in Hm; [ | discriminate ].
        injection Hm as <-.
        edestruct Forall2_nth_error_l as [t [Hsigx Htyx]]; [ exact Hasgns | exact Ex | ].
        assert (Hn' : n = List.length (args_of_type t)).
        { unfold arities_of in Hn. rewrite nth_error_map, Hsigx in Hn.
          cbn in Hn. injection Hn as <-. reflexivity. }
        cbn beta.
        split.
        * unfold module_wf. split; [ | reflexivity ].
          cbn [lower_expr mk_module program.rules].
          eapply lower_expr'_shape; [ exact Htyx | apply surjective_pairing ].
        * rewrite (aux_arity_out _ _ _ _ _ Htyx). auto.
      + destruct fl; cbn [lower_flow dblock_fl mk_dblock]; [ exact I | | exact I ].
        inversion Hflow; subst.
        cbn beta.
        split.
        * unfold module_wf. split; [ | reflexivity ].
          cbn [lower_expr mk_module program.rules].
          eapply lower_expr'_shape; [ eassumption | apply surjective_pairing ].
        * erewrite aux_arity_out by eassumption. reflexivity.
  Qed.

  (* ===== End-to-end criteria =====

     A global fact derived at timestamp [ts] by the compiled Datalog program
     corresponds to the source state after [ts] steps. *)

  Theorem compile_sound :
    forall (g : cfg),
      well_typed_cfg g ->
      forall (r : global_rel) (us : list dvalue) (ts : nat),
        program.interp (compile g) (fun _ => False)
          (fact.normal {| normal_fact.rel := glob_rel' r;
                          normal_fact.args := DVNat ts :: us |}) ->
        match cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts with
        | Some g_d => lower_state g_d (mk_fact (glob_rel r) us)
        | None => False
        end.
  Proof.
    intros g Hwt r us ts H.
    destruct (lower_cfg_dprog_wf _ Hwt) as [aux Hwf].
    unfold compile in H.
    apply (lower_dprog_sound _ aux _ _ _ _ Hwf) in H.
    apply (lower_cfg_sound _ ts Hwt) in H.
    unfold lower_option_state in H.
    destruct (cfg_steps _ _ _); assumption.
  Qed.

  Theorem compile_complete :
    forall (g : cfg) (ts : nat) (g_d : cfg_dynamic),
      well_typed_cfg g ->
      cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d ->
      forall (r : global_rel) (us : list dvalue),
        lower_state g_d (mk_fact (glob_rel r) us) ->
        program.interp (compile g) (fun _ => False)
          (fact.normal {| normal_fact.rel := glob_rel' r;
                          normal_fact.args := DVNat ts :: us |}).
  Proof.
    intros g ts g_d Hwt Hsteps r us Hst.
    destruct (lower_cfg_dprog_wf _ Hwt) as [aux Hwf].
    unfold compile.
    eapply (lower_dprog_complete _ aux _ _ _ _ Hwf).
    eapply lower_cfg_complete; eauto.
  Qed.



  (* ===== The observable output =====

     The result relations hold the values the mutable variables have when the
     program stops, with no timestamp column: this is what a consumer of the
     compiled program reads, and it needs to know nothing about the encoding of
     steps.  Both directions are corollaries of the timestamped theorems above,
     since a run reaches [terminate] exactly at the step where it stops. *)

  Theorem compile_result_sound :
    forall (g : cfg) (x : nat) (vs : list dvalue),
      well_typed_cfg g ->
      program.interp (compile g) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x;
                        normal_fact.args := vs |}) ->
      exists ts g_d v,
        cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d /\
          g_d.(ptr) = None /\
          nth_error g_d.(str) x = Some v /\
          In vs (lower_value v).
  Proof.
    intros g x vs Hwt Hd.
    destruct (lower_cfg_dprog_wf _ Hwt) as [aux Hwf].
    unfold compile in Hd.
    apply (lower_dprog_res_sound _ aux _ _ _ Hwf) in Hd.
    destruct Hd as [n [ts [Hn [Hlen [Hmut Hterm]]]]].
    pose proof (lower_cfg_sound _ ts Hwt _ Hmut) as Hs1.
    pose proof (lower_cfg_sound _ ts Hwt _ Hterm) as Hs2.
    unfold lower_option_state in Hs1, Hs2.
    destruct (cfg_steps _ _ _) as [g_d | ] eqn:Hsteps; [ | contradiction ].
    assert (Hptr : g_d.(ptr) = None).
    { destruct Hs2 as [Hstr | Hptr].
      - exfalso. destruct Hstr as [x0 [v [vs' [_ [_ Heq]]]]].
        apply mk_fact_inj_ir in Heq. destruct Heq as [Hr _].
        apply glob_rel_inj_ir in Hr. discriminate Hr.
      - destruct (ptr g_d) as [k | ]; [ | reflexivity ].
        exfalso. cbn [lower_ptr] in Hptr.
        apply mk_fact_inj_ir in Hptr. destruct Hptr as [Hr _].
        apply glob_rel_inj_ir in Hr. discriminate Hr. }
    destruct Hs1 as [Hstr | Hptr'].
    - destruct Hstr as [x0 [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. injection Hr as <-. subst vs'.
      exists ts, g_d, v. auto.
    - exfalso. destruct (ptr g_d) as [k | ]; cbn [lower_ptr] in Hptr';
        apply mk_fact_inj_ir in Hptr'; destruct Hptr' as [Hr _];
        apply glob_rel_inj_ir in Hr; discriminate Hr.
  Qed.

  Theorem compile_result_complete :
    forall (g_s : cfg_static) (g_d0 : cfg_dynamic) (ts : nat) (g_d : cfg_dynamic)
      (x : nat) v vs,
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d0 |} ->
      cfg_steps (venv:=venv) g_s g_d0 ts = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) x = Some v ->
      In vs (lower_value v) ->
      program.interp (compile {| sig_blks := g_s; str_ptr := g_d0 |})
        (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x;
                        normal_fact.args := vs |}).
  Proof.
    intros g_s g_d0 ts g_d x v vs Hwt Hsteps Hptr Hnth Hin.
    destruct (lower_cfg_dprog_wf _ Hwt) as [aux Hwf].
    pose proof Hwt as Hwt'. unfold well_typed_cfg in Hwt'.
    cbn [sig_blks str_ptr] in Hwt'. destruct Hwt' as (Hsig & _ & _ & _).
    pose proof (cfg_steps_preservation _ _ _ _ Hwt Hsteps) as Hwt1.
    pose proof Hwt1 as Hwt1'. unfold well_typed_cfg in Hwt1'.
    cbn [sig_blks str_ptr] in Hwt1'. destruct Hwt1' as (_ & _ & Hstr1 & _).
    unfold str_wf in Hstr1.
    edestruct Forall2_nth_error_l as [t [Hsigt Hvt]];
      [ exact Hstr1 | exact Hnth | ].
    assert (Hwft : type_wf t).
    { unfold sig_wf in Hsig. rewrite Forall_forall in Hsig.
      apply Hsig. eapply nth_error_In. exact Hsigt. }
    unfold compile. cbn [sig_blks str_ptr].
    eapply lower_dprog_res_complete with
      (aux := aux) (n := List.length (args_of_type t)) (ts := ts).
    - exact Hwf.
    - unfold arities_of.
      apply (map_nth_error (fun t => List.length (args_of_type t))).
      exact Hsigt.
    - eapply lower_value_length; eassumption.
    - eapply lower_cfg_complete; [ exact Hsteps | exact Hwt | ].
      left. exists x, v, vs. split; [ exact Hnth | ].
      split; [ exact Hin | reflexivity ].
    - eapply lower_cfg_complete; [ exact Hsteps | exact Hwt | ].
      right. cbn [ptr] in Hptr |- *. rewrite Hptr. reflexivity.
  Qed.
End WithMap.

(* ===== Worked examples =====

   Three source programs, each presented the same way:

     (1) the source program, and a proof that it is well typed;
     (2) the Datalog program the compiler produces from it;
     (3) a record in the output of the Datalog program, derived *in Datalog*:
         the proof builds the derivation out of the compiled rules and never
         mentions the source semantics;
     (4) the corresponding record in the output of the source program, obtained
         from (3) by [compile_sound] -- again without running the source;
     (5) a record *not* in the output of the Datalog program, proved by
         inverting the compiled rules: only rules whose conclusion is on the
         right relation can fire, and each of those is refuted in turn;
     (6) the corresponding record is not in the output of the source program,
         obtained from (5) by [compile_complete].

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

  (* (3) a record in the output of the Datalog program, derived in Datalog *)

  Lemma dl_filter_has_amy :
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

  (* (4) hence the source program's table holds that row -- by soundness, with
         no appeal to the source semantics *)

  Corollary src_filter_has_amy :
    forall g_d,
      cfg_steps (venv := venv_ex) ex_filter.(sig_blks) ex_filter.(str_ptr) 1
      = Some g_d ->
      exists v, nth_error g_d.(str) 1 = Some v /\
             In [DVInt 20; DVString "amy"] (lower_value v).
  Proof.
    intros g_d Hsteps.
    pose proof (compile_sound ex_filter ex_filter_wt (mut_rel 1)
                  [DVInt 20; DVString "amy"] 1 dl_filter_has_amy) as Hst.
    rewrite Hsteps in Hst.
    destruct Hst as [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. injection Hr as <-. subst vs'. eauto.
    - exfalso. destruct (ptr g_d) as [n | ]; cbn [lower_ptr] in Hptr;
        apply mk_fact_inj_ir in Hptr; destruct Hptr as [Hr _];
        apply glob_rel_inj_ir in Hr; discriminate Hr.
  Qed.

  (* (5) a record *not* in the output of the Datalog program: bob fails the
         guard, and no rule can produce him *)

  Lemma dl_filter_no_bob :
    ~ program.interp dl_filter (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                        normal_fact.args := [DVNat 1; DVInt 15; DVString "bob"] |}).
  Proof.
    intros H1.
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
    apply interp_one_plus in Ht1. destruct Ht1 as [n1 [Hn1 Ht1]].
    injection Hn1 as <-.
    inversion Hh1 as [ | ? nfA ? fsA HcA _ ]; subst.
    pose proof (Forall_inv Hall1) as HdA.
    assert (HargsA : nfA.(normal_fact.args) = [DVNat 0; DVInt 15; DVString "bob"]).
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

  (* (6) hence the source program's table does not hold that row -- by
         completeness, again with no appeal to the source semantics *)

  Corollary src_filter_no_bob :
    forall g_d v,
      cfg_steps (venv := venv_ex) ex_filter.(sig_blks) ex_filter.(str_ptr) 1
      = Some g_d ->
      nth_error g_d.(str) 1 = Some v ->
      ~ In [DVInt 15; DVString "bob"] (lower_value v).
  Proof.
    intros g_d v Hsteps Hnth Hin.
    apply dl_filter_no_bob.
    eapply compile_complete; [ apply ex_filter_wt | exact Hsteps | ].
    left. exists 1, v, [DVInt 15; DVString "bob"]. auto.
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
         engineering, so the join pairs her row with that department *)

  Lemma dl_join_has_pair :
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

  (* (4) hence the source program's report table holds that row *)

  Corollary src_join_has_pair :
    forall g_d,
      cfg_steps (venv := venv_ex) ex_join.(sig_blks) ex_join.(str_ptr) 1
      = Some g_d ->
      exists v, nth_error g_d.(str) 2 = Some v /\
             In [DVString "eng"; DVString "amy"] (lower_value v).
  Proof.
    intros g_d Hsteps.
    pose proof (compile_sound ex_join ex_join_wt (mut_rel 2)
                  [DVString "eng"; DVString "amy"] 1 dl_join_has_pair) as Hst.
    rewrite Hsteps in Hst.
    destruct Hst as [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. injection Hr as <-. subst vs'. eauto.
    - exfalso. destruct (ptr g_d) as [n | ]; cbn [lower_ptr] in Hptr;
        apply mk_fact_inj_ir in Hptr; destruct Hptr as [Hr _];
        apply glob_rel_inj_ir in Hr; discriminate Hr.
  Qed.

  (* (5) a record *not* in the output of the Datalog program: nothing is in the
         report before the block has run, because the only rule concluding
         [mut2] concludes it at a successor time *)

  Lemma dl_join_no_report_at_0 :
    ~ program.interp dl_join (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 2);
                        normal_fact.args :=
                          [DVNat 0; DVString "eng"; DVString "amy"] |}).
  Proof.
    intros H1.
    apply dl_invert in H1. destruct H1 as [ [] | [rl1 [l1 [Hin1 [Hi1 Hall1]]]] ].
    dl_rules Hin1 Hi1.
    apply rule_impl_interp_inv in Hi1.
    destruct Hi1 as [ctx1 [fs1 [Hc1 [Hh1 Hl1]]]].
    destruct Hc1 as [Hrel1 Hargs1].
    cbn [clause.rel clause.args normal_fact.rel normal_fact.args] in Hrel1, Hargs1.
    inversion Hargs1 as [ | ? ? ? ? Ht1 _ ]; subst.
    apply interp_one_plus in Ht1. destruct Ht1 as [n1 [Hn1 _]]. discriminate Hn1.
  Qed.

  (* (6) hence the source program's report table is empty at that point *)

  Corollary src_join_no_report_at_0 :
    forall g_d v,
      cfg_steps (venv := venv_ex) ex_join.(sig_blks) ex_join.(str_ptr) 0
      = Some g_d ->
      nth_error g_d.(str) 2 = Some v ->
      ~ In [DVString "eng"; DVString "amy"] (lower_value v).
  Proof.
    intros g_d v Hsteps Hnth Hin.
    apply dl_join_no_report_at_0.
    eapply compile_complete; [ apply ex_join_wt | exact Hsteps | ].
    left. exists 2, v, [DVString "eng"; DVString "amy"]. auto.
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
         so after one step control is back at the head of the loop *)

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

  (* (4) hence the source program is back at block 0 after one step *)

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

  (* (5) a record *not* in the output of the Datalog program: the program has
         not terminated after one step, because terminating needs control to
         have reached block 1, which cannot happen at time 0 *)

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

  (* (6) hence the source program has not terminated after one step *)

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
