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
