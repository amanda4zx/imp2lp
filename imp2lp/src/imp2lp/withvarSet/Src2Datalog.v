From imp2lp.withvarSet Require Import Expr SrcLang Intermediate Utils TargetLang Src2IR IR2Datalog ResRules.
From imp2lp Require Import Value MyTactics.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.
From coqutil Require Map.SortedListString.

Import ListNotations.

(* Composition of the compiler's stages: from the CFG source language to plain
   Datalog with result relations. [Src2IR] and [IR2Datalog] make the
   timestamped Datalog program, and [ResRules] wraps that output in the rules
   collecting the results upon termination. *)

(* The arity of each mutable variable's relation, read off the source signature *)
Section WithWidth.
  Context {W : Width}.

Definition arities_of (g_sig : list type) : list nat :=
  List.map (fun t => List.length (args_of_type t)) g_sig.

Section WithMap.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.
  Context {tenv : map.map String.string type} {tenv_ok : map.ok tenv}.
  Context {venv : map.map String.string Value.value} {venv_ok : map.ok venv}.

  (* the whole of the Datalog side: lower the IR, then collect the results *)
  Definition lower_dprog (var_ar : list nat) (pr : dprog) : list rule :=
    with_results var_ar (lower_dprog_core var_ar pr).

  Definition compile (g : cfg) : program :=
    tgt_program (lower_dprog (arities_of g.(sig_blks).(sig)) (lower_cfg g.(sig_blks).(sig) g)).

  (* The first stage produces a well-formed IR program, so that the criteria of
     the stages after it apply.  The witness is the assembled family of
     auxiliary-relation arities. *)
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

  (* ===== Phase two, with the results collected =====

     The timestamped facts are exactly those of the first stage: the result
     rules conclude only result relations, and nothing reads them back. *)

  Theorem lower_dprog_sound : forall var_ar aux pr g us ts,
      dprog_wf var_ar aux pr ->
      program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' g;
                        normal_fact.args := DVNat ts :: us |}) ->
      dprog_impl pr ts (mk_fact (glob_rel g) us).
  Proof.
    intros var_ar aux pr g us ts Hwf Hd.
    eapply lower_dprog_core_sound; [ exact Hwf | ].
    pose proof (interp_drop_extra (lower_dprog_core var_ar pr)
                  (result_rules var_ar) _ _ (lower_dprog_core_res_free var_ar pr)
                  (result_rules_conclude_res var_ar) Hd) as Hx.
    cbn [fact_res_free normal_fact.rel] in Hx. apply Hx. exact I.
  Qed.

  Theorem lower_dprog_complete : forall var_ar aux pr g us ts,
      dprog_wf var_ar aux pr ->
      dprog_impl pr ts (mk_fact (glob_rel g) us) ->
      program.interp (tgt_program (lower_dprog var_ar pr)) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' g;
                        normal_fact.args := DVNat ts :: us |}).
  Proof.
    intros var_ar aux pr g us ts Hwf Hd.
    eapply interp_incl_tgt;
      [ | eapply lower_dprog_core_complete; [ exact Hwf | exact Hd ] ].
    unfold lower_dprog, with_results. apply incl_appl, incl_refl.
  Qed.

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



  (* Every fact on a timestamped relation carries a step number in its first
     column.  The result rules conclude nothing on those relations, so this is
     the first stage's [core_glob_nat] read through the wrapper *)
  Lemma compile_glob_nat : forall (g : cfg) (r : global_rel) args,
      well_typed_cfg g ->
      program.interp (compile g) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' r;
                        normal_fact.args := args |}) ->
      exists ts rest, args = DVNat ts :: rest.
  Proof.
    intros g r args Hwt Hd.
    destruct (lower_cfg_dprog_wf _ Hwt) as [aux Hwf].
    unfold compile, lower_dprog in Hd.
    pose proof (interp_drop_extra _ _ _ _ (lower_dprog_core_res_free _ _)
                  (result_rules_conclude_res _) Hd) as Hx.
    cbn [fact_res_free normal_fact.rel] in Hx.
    eapply core_glob_nat; [ exact Hwf | apply Hx; exact I ].
  Qed.

  (* ===== The observable output =====

     The result relations hold the values the mutable variables have when the
     program stops, with no timestamp column: this is what a consumer of the
     compiled program reads, and it needs to know nothing about the encoding of
     steps.  Both directions are corollaries of the timestamped theorems above:
     a run reaches [terminate] exactly at the step where it stops, so each one
     is [compile_sound] or [compile_complete] applied to the two facts the
     result rule joins, glued together by [with_results_sound] and
     [with_results_complete], which know nothing about this compiler beyond
     [lower_dprog_core_res_free]. *)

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
    apply with_results_sound in Hd; [ | apply lower_dprog_core_res_free ].
    destruct Hd as [n [w [Hn [Hlen [Hmut Hterm]]]]].
    destruct (compile_glob_nat _ _ _ Hwt Hterm) as [ts [rest Heq]].
    injection Heq as Hw _. subst w.
    pose proof (compile_sound g Hwt (mut_rel x) vs ts Hmut) as Hs1.
    pose proof (compile_sound g Hwt terminate_rel [] ts Hterm) as Hs2.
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
    forall (g : cfg) (ts : nat) (g_d : cfg_dynamic) (x : nat) v vs,
      well_typed_cfg g ->
      cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) x = Some v ->
      In vs (lower_value v) ->
      program.interp (compile g) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x;
                        normal_fact.args := vs |}).
  Proof.
    intros g. destruct g as [g_s g_d0]. cbn [sig_blks str_ptr].
    intros ts g_d x v vs Hwt Hsteps Hptr Hnth Hin.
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
    eapply with_results_complete with
      (n := List.length (args_of_type t)) (w := DVNat ts).
    - apply lower_dprog_core_res_free.
    - cbn [sig_blks str_ptr]. unfold arities_of.
      apply (map_nth_error (fun t => List.length (args_of_type t))).
      exact Hsigt.
    - eapply lower_value_length; eassumption.
    - eapply compile_complete; [ exact Hwt | exact Hsteps | ].
      left. exists x, v, vs. split; [ exact Hnth | ].
      split; [ exact Hin | reflexivity ].
    - eapply compile_complete; [ exact Hwt | exact Hsteps | ].
      right. cbn [ptr] in Hptr |- *. rewrite Hptr. reflexivity.
  Qed.

  (* The two directions together: when the program stops, the result
     relation of a variable holds exactly the rows of its final value.  The
     run [compile_result_sound] finds is the given one, since two runs that
     both stop end in the same state. *)
  Corollary compile_result_exact :
    forall (g : cfg) (ts : nat) (g_d : cfg_dynamic) (x : nat) v,
      well_typed_cfg g ->
      cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d ->
      g_d.(ptr) = None ->
      nth_error g_d.(str) x = Some v ->
      forall vs,
        program.interp (compile g) (fun _ => False)
          (fact.normal {| normal_fact.rel := res_rel' x;
                          normal_fact.args := vs |})
        <-> In vs (lower_value v).
  Proof.
    intros g ts g_d x v Hwt Hsteps Hptr Hnth vs; split.
    - intros Hd.
      destruct (compile_result_sound g x vs Hwt Hd)
        as [ts' [g_d' [v' [Hsteps' [Hptr' [Hnth' Hin]]]]]].
      pose proof (cfg_steps_stopped_unique _ _ _ _ _ _ Hsteps Hptr Hsteps' Hptr') as <-.
      rewrite Hnth in Hnth'; injection Hnth' as <-; exact Hin.
    - intros Hin.
      eapply compile_result_complete; eassumption.
  Qed.
End WithMap.
End WithWidth.
