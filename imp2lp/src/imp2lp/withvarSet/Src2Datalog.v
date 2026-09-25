From imp2lp.withvarSet Require Import SrcLang Intermediate Utils Src2IR IR2Datalog.
From imp2lp Require Import Value.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface Map.SortedListString.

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
    apply (lower_dprog_sound _ aux _ Hwf) in H.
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
    apply (lower_dprog_complete _ aux _ Hwf).
    eapply lower_cfg_complete; eauto.
  Qed.
End WithMap.


(* ===== Worked examples =====

   Three source programs, their runs, and the facts the compiled Datalog
   program derives, tied together by the two theorems above.  The source
   language assigns every mutable variable in each block simultaneously, so a
   variable that should keep its value is re-assigned from itself.

   The filter example compiles to ten rules.  Writing [aux b x a] for the
   auxiliary relation [aux_rel' b (Some x) a] and dropping the tag
   constructors, they read:

     blk0(0).                                        (* initial program counter *)
     mut0(0, 20, "amy").                             (* initial store *)
     mut0(0, 15, "bob").
     mut0(t+1, V0, V1) :- aux 0 0 0(t, V0, V1), blk0(t).
     aux 0 0 0(t, age, name) :- mut0(t, age, name).          (* x0 := the table *)
     mut1(t+1, V0, V1) :- aux 0 1 0(t, V0, V1), blk0(t).
     aux 0 1 0(t, R_age, R_name) :- aux 0 1 2(t, R_age, R_name),
                                    aux 0 1 1(t, 18 < R_age).  (* x1 := filter ... *)
     aux 0 1 1(t, true).
     aux 0 1 2(t, age, name) :- mut0(t, age, name).
     terminate(t+1) :- blk0(t).

   The guard is encoded by requiring the predicate's *value* to appear in the
   relation that holds only [true]; [Compute (compile ex_filter).(program.rules)]
   prints the rules above in full. *)

Section Examples.
  Local Open Scope string_scope.

  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.

  #[local] Instance tenv_ex : map.map string type := SortedListString.map _.
  #[local] Instance tenv_ex_ok : map.ok tenv_ex := SortedListString.ok _.
  #[local] Instance venv_ex : map.map string Value.value := SortedListString.map _.
  #[local] Instance venv_ex_ok : map.ok venv_ex := SortedListString.ok _.

  Ltac wt := repeat (cbn; first [ reflexivity
                                | lia
                                | discriminate
                                | apply NoDup_nil
                                | apply NoDup_cons; [ cbn; intuition discriminate | ]
                                | apply Forall_nil | apply Forall_cons
                                | apply Forall2_nil | apply Forall2_cons
                                | constructor
                                | econstructor ]).

  (* ===== A filter over a stored table ===== *)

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

  Definition ex_filter_final : cfg_dynamic :=
    {| str := [VSet [mk_person 20 "amy"; mk_person 15 "bob"];
               VSet [mk_person 20 "amy"]];
       ptr := None |}.

  Lemma ex_filter_run :
    cfg_steps (venv := venv_ex) ex_filter.(sig_blks) ex_filter.(str_ptr) 1
    = Some ex_filter_final.
  Proof. reflexivity. Qed.

  Corollary ex_filter_derives :
    program.interp (compile ex_filter) (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args := [DVNat 1; DVInt 20; DVString "amy"] |}).
  Proof.
    eapply compile_complete with (ts := 1) (g_d := ex_filter_final);
      [ apply ex_filter_wt | apply ex_filter_run | ].
    left. exists 1, (VSet [mk_person 20 "amy"]), [DVInt 20; DVString "amy"].
    split; [ reflexivity | ]. split; [ cbn; auto | reflexivity ].
  Qed.

  Corollary ex_filter_only :
    forall (r : global_rel) (us : list dvalue),
      program.interp (compile ex_filter) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' r;
                        normal_fact.args := DVNat 1 :: us |}) ->
      (r = mut_rel 0 /\ (us = [DVInt 20; DVString "amy"] \/
                         us = [DVInt 15; DVString "bob"]))
      \/ (r = mut_rel 1 /\ us = [DVInt 20; DVString "amy"])
      \/ (r = terminate_rel /\ us = []).
  Proof.
    intros r us H.
    pose proof (compile_sound ex_filter ex_filter_wt r us 1 H) as Hst.
    rewrite ex_filter_run in Hst.
    destruct Hst as [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. subst r us.
      unfold ex_filter_final in Hnth. cbn [str] in Hnth.
      destruct x as [ | [ | x ] ]; cbn [nth_error] in Hnth.
      3: { rewrite nth_error_nil in Hnth. discriminate. }
      all: injection Hnth as <-;
           cbn [lower_value lower_atomic_value flat_map map snd] in Hin.
      + destruct Hin as [ <- | [ <- | [] ] ]; auto.
      + destruct Hin as [ <- | [] ]; auto.
    - unfold ex_filter_final in Hptr. cbn [ptr lower_ptr] in Hptr.
      apply mk_fact_inj_ir in Hptr. destruct Hptr as [Hr Hus].
      apply glob_rel_inj_ir in Hr. subst r us. auto.
  Qed.

  (* ===== A join of two tables, projected onto a report record ===== *)

  Definition emp : list (string * type) := [("did", TInt); ("name", TString)].
  Definition dept : list (string * type) := [("did", TInt); ("dname", TString)].
  Definition rpt : list (string * type) := [("dept", TString); ("who", TString)].

  Definition mk_emp (d : Z) (n : string) : Value.value :=
    VRecord [("did", VInt d); ("name", VString n)].
  Definition mk_dept (d : Z) (n : string) : Value.value :=
    VRecord [("did", VInt d); ("dname", VString n)].
  Definition mk_rpt (dn n : string) : Value.value :=
    VRecord [("dept", VString dn); ("who", VString n)].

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

  Definition ex_join_final : cfg_dynamic :=
    {| str := [ VSet [mk_emp 1 "amy"; mk_emp 2 "bob"];
                VSet [mk_dept 1 "eng"];
                VSet [mk_rpt "eng" "amy"] ];
       ptr := None |}.

  Lemma ex_join_run :
    cfg_steps (venv := venv_ex) ex_join.(sig_blks) ex_join.(str_ptr) 1
    = Some ex_join_final.
  Proof. reflexivity. Qed.

  (* the join's one matching pair is derived *)
  Corollary ex_join_derives :
    program.interp (compile ex_join) (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 2);
                      normal_fact.args :=
                        [DVNat 1; DVString "eng"; DVString "amy"] |}).
  Proof.
    eapply compile_complete with (ts := 1) (g_d := ex_join_final);
      [ apply ex_join_wt | apply ex_join_run | ].
    left. exists 2, (VSet [mk_rpt "eng" "amy"]), [DVString "eng"; DVString "amy"].
    split; [ reflexivity | ]. split; [ cbn; auto | reflexivity ].
  Qed.

  (* and it is the only report row at that step: the non-matching pair is absent *)
  Corollary ex_join_report_only :
    forall us,
      program.interp (compile ex_join) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 2);
                        normal_fact.args := DVNat 1 :: us |}) ->
      us = [DVString "eng"; DVString "amy"].
  Proof.
    intros us H.
    pose proof (compile_sound ex_join ex_join_wt (mut_rel 2) us 1 H) as Hst.
    rewrite ex_join_run in Hst.
    destruct Hst as [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. injection Hr as <-. subst us.
      unfold ex_join_final in Hnth. cbn [str nth_error] in Hnth.
      injection Hnth as <-.
      cbn [lower_value lower_atomic_value flat_map map snd] in Hin.
      destruct Hin as [ <- | [] ]. reflexivity.
    - exfalso. unfold ex_join_final in Hptr. cbn [ptr lower_ptr] in Hptr.
      apply mk_fact_inj_ir in Hptr. destruct Hptr as [Hr _].
      apply glob_rel_inj_ir in Hr. discriminate Hr.
  Qed.

  (* ===== A loop: the flag alternates, then the program leaves the loop ===== *)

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

  (* one turn of the loop: the flag flips and the row is inserted *)
  Lemma ex_loop_run1 :
    cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) 1
    = Some {| str := [VBool false; VSet [mk_person 1 "a"]]; ptr := Some 0 |}.
  Proof. reflexivity. Qed.

  (* the second turn re-inserts the same row (no duplicate) and leaves the loop *)
  Lemma ex_loop_run2 :
    cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) 2
    = Some {| str := [VBool true; VSet [mk_person 1 "a"]]; ptr := Some 1 |}.
  Proof. reflexivity. Qed.

  Definition ex_loop_final : cfg_dynamic :=
    {| str := [VBool true; VSet [mk_person 1 "a"]]; ptr := None |}.

  Lemma ex_loop_run3 :
    cfg_steps (venv := venv_ex) ex_loop.(sig_blks) ex_loop.(str_ptr) 3
    = Some ex_loop_final.
  Proof. reflexivity. Qed.

  (* the branch taken at step 2 shows up as a block-activation fact *)
  Corollary ex_loop_takes_exit :
    program.interp (compile ex_loop) (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (blk_rel 1);
                      normal_fact.args := [DVNat 2] |}).
  Proof.
    eapply compile_complete with (ts := 2);
      [ apply ex_loop_wt | apply ex_loop_run2 | ].
    right. reflexivity.
  Qed.

  (* at termination the set holds exactly the one inserted row *)
  Corollary ex_loop_derives_row :
    program.interp (compile ex_loop) (fun _ => False)
      (fact.normal {| normal_fact.rel := glob_rel' (mut_rel 1);
                      normal_fact.args := [DVNat 3; DVInt 1; DVString "a"] |}).
  Proof.
    eapply compile_complete with (ts := 3) (g_d := ex_loop_final);
      [ apply ex_loop_wt | apply ex_loop_run3 | ].
    left. exists 1, (VSet [mk_person 1 "a"]), [DVInt 1; DVString "a"].
    split; [ reflexivity | ]. split; [ cbn; auto | reflexivity ].
  Qed.

  Corollary ex_loop_only :
    forall (r : global_rel) (us : list dvalue),
      program.interp (compile ex_loop) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' r;
                        normal_fact.args := DVNat 3 :: us |}) ->
      (r = mut_rel 0 /\ us = [DVBool true])
      \/ (r = mut_rel 1 /\ us = [DVInt 1; DVString "a"])
      \/ (r = terminate_rel /\ us = []).
  Proof.
    intros r us H.
    pose proof (compile_sound ex_loop ex_loop_wt r us 3 H) as Hst.
    rewrite ex_loop_run3 in Hst.
    destruct Hst as [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin Heq]]]]].
      apply mk_fact_inj_ir in Heq. destruct Heq as [Hr Hus].
      apply glob_rel_inj_ir in Hr. subst r us.
      unfold ex_loop_final in Hnth. cbn [str] in Hnth.
      destruct x as [ | [ | x ] ]; cbn [nth_error] in Hnth.
      3: { rewrite nth_error_nil in Hnth. discriminate. }
      all: injection Hnth as <-;
           cbn [lower_value lower_atomic_value flat_map map snd] in Hin.
      + destruct Hin as [ <- | [] ]; auto.
      + destruct Hin as [ <- | [] ]; auto.
    - unfold ex_loop_final in Hptr. cbn [ptr lower_ptr] in Hptr.
      apply mk_fact_inj_ir in Hptr. destruct Hptr as [Hr Hus].
      apply glob_rel_inj_ir in Hr. subst r us. auto.
  Qed.
End Examples.
