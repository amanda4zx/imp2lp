From imp2lp.withvarSet Require Import Intermediate Utils TargetLang IR2Datalog.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.

Import ListNotations.

(* The last compilation stage: the results of a run.

   The program IR2Datalog emits records the value of every mutable variable at
   every step, so reading an answer out of it means knowing the step at which
   the program stopped.  This stage adds one rule per mutable variable,

     res_x(V...) :- mut_x(t, V...), terminate(t),

   collecting into [res_rel' x] the values variable [x] holds at termination,
   with no timestamp column.  Since a terminating run reaches [terminate] at
   exactly one step, these relations are the program's observable output. *)

Section WithContext'.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.

  Definition result_rule (x n : nat) : rule :=
    rule.impl
      [ mk_clause' (res_rel' x) (mut_args n) ]
      [ mk_clause' (glob_rel' (mut_rel x)) (time :: mut_args n);
        mk_clause' (glob_rel' terminate_rel) [time] ].

  Definition result_rules (var_ar : list nat) : list rule :=
    apply_with_idx (fun x n => [ result_rule x n ]) var_ar.

  Definition with_results (var_ar : list nat) (rls : list rule) : list rule :=
    rls ++ result_rules var_ar.

  (* the whole of phase two: lower the IR, then collect the results *)
  Definition lower_dprog (var_ar : list nat) (pr : dprog) : list rule :=
    with_results var_ar (lower_dprog_core var_ar pr).

  (* ===== Rules that mention no result relation ===== *)

  Definition clause_res_free (c : clause) : Prop :=
    match c.(clause.rel) with
    | res_rel' _ => False
    | _ => True
    end.

  Definition rule_res_free (rl : rule) : Prop :=
    match rl with
    | rule.impl concls hyps =>
        Forall clause_res_free concls /\ Forall clause_res_free hyps
    | _ => True
    end.

  Definition concludes_res (rl : rule) : Prop :=
    match rl with
    | rule.impl concls _ => Forall (fun c => ~ clause_res_free c) concls
    | _ => False
    end.

  Lemma result_rules_conclude_res : forall var_ar,
      Forall concludes_res (result_rules var_ar).
  Proof.
    intros var_ar. unfold result_rules.
    apply Forall_apply_with_idx. intros x n _.
    apply Forall_cons; [ | apply Forall_nil ].
    cbn [concludes_res result_rule].
    apply Forall_cons; [ | apply Forall_nil ].
    cbn [clause_res_free mk_clause' clause.rel]. auto.
  Qed.

  Definition fact_res_free (nf : normal_fact) : Prop :=
    match nf.(normal_fact.rel) with
    | res_rel' _ => False
    | _ => True
    end.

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

  (* ===== Adding the result rules changes nothing else ===== *)

  Lemma interp_incl_tgt : forall (rls rls' : list rule) db f,
      incl rls rls' ->
      program.interp (tgt_program rls) db f ->
      program.interp (tgt_program rls') db f.
  Proof.
    intros rls rls' db f Hincl Hd.
    eapply pftree.weaken; [ exact Hd | ].
    intros y l Hstep.
    inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst.
    - apply program.rule_step. cbn [tgt_program program.rules] in Hex |- *.
      rewrite Exists_exists in Hex |- *.
      destruct Hex as [rl [Hin Hi]]. exists rl.
      split; [ apply Hincl; assumption | assumption ].
    - cbn [tgt_program program.meta_rules] in Hex. inversion Hex.
  Qed.

  Lemma Forall2_In_r : forall A B (R : A -> B -> Prop) l1 l2 y,
      Forall2 R l1 l2 -> In y l2 -> exists x, R x y /\ In x l1.
  Proof.
    induction 1; cbn; intros Hin; [ contradiction | ].
    destruct Hin as [ <- | Hin ]; [ eauto | ].
    destruct (IHForall2 Hin) as [x' [Hx Hin']]. eauto.
  Qed.

  Lemma interp_drop_extra : forall (rls extra : list rule) db f,
      Forall rule_res_free rls ->
      Forall concludes_res extra ->
      program.interp (tgt_program (rls ++ extra)) db f ->
      match f with
      | fact.normal nf =>
          fact_res_free nf -> program.interp (tgt_program rls) db (fact.normal nf)
      | fact.meta _ => True
      end.
  Proof.
    intros rls extra db f Hrls Hextra Hd.
    induction Hd as [ f0 Hq | f0 l Hstep Hall IH ].
    - destruct f0 as [nf0 | mf0]; [ | exact I ].
      intros _. apply pftree.leaf. exact Hq.
    - inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst; [ | exact I ].
      cbn [tgt_program program.rules] in Hex. rewrite Exists_exists in Hex.
      destruct Hex as [rl [Hin Hi]].
      intros Hfree.
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      + (* a rule of the first stage: its premises are result-free too *)
        rewrite Forall_forall in Hrls. pose proof (Hrls _ Hin) as Hrf.
        destruct rl as [concls hyps0 | ]; [ | contradiction ].
        destruct Hrf as [_ Hhyps].
        inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hh Heq1 Heq2 | ]; subst.
        eapply pftree.step with (l := map fact.normal fs).
        * apply program.rule_step. cbn [tgt_program program.rules].
          rewrite Exists_exists. exists (rule.impl concls hyps0).
          split; [ exact Hin | ].
          apply rule.interp_impl with (ctx := ctx); assumption.
        * rewrite Forall_map in IH |- *. rewrite Forall_forall in IH |- *.
          intros nf0 Hnf0.
          (* the premise's relation is one of the rule's hypothesis relations *)
          assert (Hfree0 : fact_res_free nf0).
          { rewrite Forall_forall in Hhyps.
            edestruct Forall2_In_r as [c [Hc Hcin]]; [ exact Hh | exact Hnf0 | ].
            pose proof (Hhyps _ Hcin) as Hcf.
            destruct Hc as [Hrel _]. unfold clause_res_free in Hcf.
            unfold fact_res_free. rewrite <- Hrel. exact Hcf. }
          exact (IH _ Hnf0 Hfree0).
      + (* a result rule: its conclusion is a result fact, which this is not *)
        exfalso. rewrite Forall_forall in Hextra. pose proof (Hextra _ Hin) as Hcr.
        destruct rl as [concls hyps0 | ]; [ | contradiction ].
        inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hh Heq1 Heq2 | ]; subst.
        rewrite Exists_exists in Hconcl. destruct Hconcl as [c [Hcin Hc]].
        cbn [concludes_res] in Hcr.
        rewrite Forall_forall in Hcr. pose proof (Hcr _ Hcin) as Hcres.
        destruct Hc as [Hrel _]. apply Hcres.
        unfold clause_res_free. rewrite Hrel. exact Hfree.
  Qed.

  (* ===== Reading a result fact ===== *)

  Lemma mut_args_length : forall n, List.length (mut_args n) = n.
  Proof.
    intros n. unfold mut_args. rewrite length_map, length_seq. reflexivity.
  Qed.

  (* a context binding the timestamp and one variable per column *)
  Fixpoint res_ctx' (i : nat) (vs : list dvalue) (ctx : context') : context' :=
    match vs with
    | [] => ctx
    | v :: vs' => map.put (res_ctx' (S i) vs' ctx) (dvar' (mut_var i)) v
    end.

  Definition res_ctx (w : dvalue) (vs : list dvalue) : context' :=
    res_ctx' 0 vs (map.put map.empty time_var w).

  Lemma res_ctx'_time : forall vs i w ctx,
      map.get ctx time_var = Some w ->
      map.get (res_ctx' i vs ctx) time_var = Some w.
  Proof.
    induction vs as [ | v vs IH ]; cbn; intros i w ctx H; [ assumption | ].
    rewrite map.get_put_diff by discriminate. apply IH. assumption.
  Qed.

  Lemma res_ctx_time : forall w vs, map.get (res_ctx w vs) time_var = Some w.
  Proof.
    intros w vs. unfold res_ctx. apply res_ctx'_time. apply map.get_put_same.
  Qed.

  Lemma res_ctx'_get : forall vs i j v ctx,
      nth_error vs j = Some v ->
      map.get (res_ctx' i vs ctx) (dvar' (mut_var (i + j))) = Some v.
  Proof.
    induction vs as [ | v0 vs IH ]; cbn; intros i j v ctx Hnth;
      [ destruct j; discriminate | ].
    destruct j as [ | j ]; cbn [nth_error] in Hnth.
    - injection Hnth as <-. rewrite PeanoNat.Nat.add_0_r. apply map.get_put_same.
    - rewrite map.get_put_diff by (intros Heq; injection Heq as Heq; lia).
      replace (i + S j) with (S i + j) by lia. apply IH. assumption.
  Qed.

  Lemma res_ctx_args_aux : forall vs (ctx : context') i,
      (forall j v, nth_error vs j = Some v ->
              expr.interp ctx (expr.var (dvar' (mut_var (i + j)))) v) ->
      Forall2 (expr.interp ctx)
        (List.map (fun j => expr.var (dvar' (mut_var j)))
           (seq i (List.length vs))) vs.
  Proof.
    induction vs as [ | v0 vs IH ]; intros ctx i Hget;
      cbn [List.length seq List.map]; constructor.
    - specialize (Hget 0 v0 eq_refl). rewrite PeanoNat.Nat.add_0_r in Hget.
      exact Hget.
    - apply IH. intros j v Hj.
      replace (S i + j) with (i + S j) by lia. apply Hget. assumption.
  Qed.

  Lemma res_ctx_args : forall w vs,
      Forall2 (expr.interp (res_ctx w vs)) (mut_args (List.length vs)) vs.
  Proof.
    intros w vs. unfold mut_args. apply res_ctx_args_aux.
    intros j v Hj. constructor. unfold res_ctx.
    apply (res_ctx'_get vs 0 j v _ Hj).
  Qed.

  Lemma result_fact_inv : forall var_ar rls x vs,
      Forall rule_res_free rls ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x; normal_fact.args := vs |}) ->
      exists n w,
        nth_error var_ar x = Some n /\
          List.length vs = n /\
          program.interp (tgt_program rls) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' (mut_rel x);
                            normal_fact.args := w :: vs |}) /\
          program.interp (tgt_program rls) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                            normal_fact.args := [w] |}).
  Proof.
    intros var_ar rls x vs Hrls Hd.
    pose proof Hd as Hd'.
    apply pftree.invert in Hd. destruct Hd as [ [] | [l [Hstep Hall]] ].
    inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst;
      try (cbn in Hex; inversion Hex; fail).
    cbn [tgt_program program.rules] in Hex. rewrite Exists_exists in Hex.
    destruct Hex as [rl [Hin Hi]].
    unfold with_results in Hin. apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    - (* a rule of the first stage cannot conclude a result relation *)
      exfalso. rewrite Forall_forall in Hrls. pose proof (Hrls _ Hin) as Hrf.
      destruct rl as [concls hyps0 | ]; [ | contradiction ].
      destruct Hrf as [Hconcls _].
      inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hh Heq1 Heq2 | ]; subst.
      rewrite Exists_exists in Hconcl. destruct Hconcl as [c [Hcin Hc]].
      rewrite Forall_forall in Hconcls. pose proof (Hconcls _ Hcin) as Hcf.
      destruct Hc as [Hrel _]. unfold clause_res_free in Hcf.
      cbn [normal_fact.rel] in Hrel. rewrite Hrel in Hcf. exact Hcf.
    - (* a result rule *)
      unfold result_rules in Hin. apply In_apply_with_idx in Hin.
      destruct Hin as [x0 [n [Hn Hin]]].
      destruct Hin as [ <- | [] ].
      unfold result_rule in Hi. apply rule_impl_interp_inv in Hi.
      destruct Hi as [ctx [fs [Hc [Hh Hl]]]].
      destruct Hc as [Hrel Hargs].
      cbn [mk_clause' clause.rel clause.args normal_fact.rel
             normal_fact.args] in Hrel, Hargs.
      apply res_rel'_inj in Hrel. subst x0.
      pose proof (Forall2_length Hargs) as Hlen.
      rewrite mut_args_length in Hlen.
      (* the two premises *)
      inversion Hh as [ | ? nf1 ? fs1 Hc1 Hh1 ]; subst.
      inversion Hh1 as [ | ? nf2 ? fs2 Hc2 _ ]; subst.
      try rewrite Hl in Hall. rewrite Forall_map in Hall.
      pose proof (Forall_inv Hall) as Hd1.
      pose proof (Forall_inv (Forall_inv_tail Hall)) as Hd2.
      destruct Hc1 as [Hrel1 Hargs1]. destruct Hc2 as [Hrel2 Hargs2].
      cbn [mk_clause' clause.rel clause.args] in Hrel1, Hargs1, Hrel2, Hargs2.
      destruct nf1 as [rel1 args1]. destruct nf2 as [rel2 args2].
      cbn [normal_fact.rel normal_fact.args] in Hrel1, Hargs1, Hrel2, Hargs2.
      subst rel1 rel2.
      inversion Hargs1 as [ | ? w ? rest Ht1 Hrest1 ]; subst.
      inversion Hargs2 as [ | ? w2 ? rest2 Ht2 Hrest2 ]; subst.
      inversion Hrest2; subst.
      assert (rest = vs)
        by (eapply Forall2_interp_det; [ exact Hrest1 | exact Hargs ]).
      assert (w2 = w) by (eapply expr.interp_det; [ exact Ht2 | exact Ht1 ]).
      subst rest w2.
      eexists. exists w. split; [ exact Hn | ]. split; [ congruence | ].
      split.
      + pose proof (interp_drop_extra rls (result_rules var_ar) _ _ Hrls
                      (result_rules_conclude_res var_ar) Hd1) as Hx.
        cbn [fact_res_free normal_fact.rel] in Hx. apply Hx. exact I.
      + pose proof (interp_drop_extra rls (result_rules var_ar) _ _ Hrls
                      (result_rules_conclude_res var_ar) Hd2) as Hx.
        cbn [fact_res_free normal_fact.rel] in Hx. apply Hx. exact I.
  Qed.

  Lemma result_fact_intro : forall var_ar rls x n w vs,
      nth_error var_ar x = Some n ->
      List.length vs = n ->
      program.interp (tgt_program rls) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel x);
                        normal_fact.args := w :: vs |}) ->
      program.interp (tgt_program rls) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                        normal_fact.args := [w] |}) ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x; normal_fact.args := vs |}).
  Proof.
    intros var_ar rls x n w vs Hn Hlen Hmut Hterm. subst n.
    eapply pftree.step with
      (l := map fact.normal
              [ {| normal_fact.rel := glob_rel' (mut_rel x);
                   normal_fact.args := w :: vs |};
                {| normal_fact.rel := glob_rel' terminate_rel;
                   normal_fact.args := [w] |} ]).
    - apply program.rule_step. cbn [tgt_program program.rules].
      rewrite Exists_exists. exists (result_rule x (List.length vs)).
      split.
      + unfold with_results. apply in_or_app. right.
        unfold result_rules. eapply In_apply_with_idx_intro; [ exact Hn | ].
        left. reflexivity.
      + apply rule.interp_impl with (ctx := res_ctx w vs).
        * apply Exists_cons_hd. unfold clause.interp.
          cbn [mk_clause' clause.rel clause.args normal_fact.rel normal_fact.args].
          split; [ reflexivity | apply res_ctx_args ].
        * apply Forall2_cons.
          -- unfold clause.interp.
             cbn [mk_clause' clause.rel clause.args normal_fact.rel
                    normal_fact.args].
             split; [ reflexivity | ].
             apply Forall2_cons; [ | apply res_ctx_args ].
             constructor. apply res_ctx_time.
          -- apply Forall2_cons; [ | apply Forall2_nil ].
             unfold clause.interp.
             cbn [mk_clause' clause.rel clause.args normal_fact.rel
                    normal_fact.args].
             split; [ reflexivity | ].
             apply Forall2_cons; [ | apply Forall2_nil ].
             constructor. apply res_ctx_time.
    - rewrite Forall_map.
      apply Forall_cons; [ | apply Forall_cons; [ | apply Forall_nil ] ].
      + eapply interp_incl_tgt; [ | exact Hmut ].
        unfold with_results. apply incl_appl, incl_refl.
      + eapply interp_incl_tgt; [ | exact Hterm ].
        unfold with_results. apply incl_appl, incl_refl.
  Qed.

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

  (* ===== What the result relations hold =====

     [res_rel' x] holds the values of variable [x] at a step where the program
     has terminated.  The two directions below are stated about [with_results]
     on its own: it adds rules that conclude nothing but result facts, on top
     of rules that mention no result relation at all, and that is all they need
     to know about their input.  [lower_dprog_core_res_free] discharges it for
     the first stage, so they compose with the timestamped theorems above (see
     [compile_result_sound] and [compile_result_complete]). *)

  Lemma with_results_sound : forall var_ar rls x vs,
      Forall rule_res_free rls ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x; normal_fact.args := vs |}) ->
      exists n w,
        nth_error var_ar x = Some n /\
          List.length vs = n /\
          program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' (mut_rel x);
                            normal_fact.args := w :: vs |}) /\
          program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
            (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                            normal_fact.args := [w] |}).
  Proof.
    intros var_ar rls x vs Hrls Hd.
    apply result_fact_inv in Hd; [ | exact Hrls ].
    destruct Hd as [n [w [Hn [Hlen [Hmut Hterm]]]]].
    exists n, w. split; [ exact Hn | ]. split; [ exact Hlen | ].
    split; (eapply interp_incl_tgt; [ | eassumption ]);
      unfold with_results; apply incl_appl, incl_refl.
  Qed.

  Lemma with_results_complete : forall var_ar rls x n w vs,
      Forall rule_res_free rls ->
      nth_error var_ar x = Some n ->
      List.length vs = n ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' (mut_rel x);
                        normal_fact.args := w :: vs |}) ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := glob_rel' terminate_rel;
                        normal_fact.args := [w] |}) ->
      program.interp (tgt_program (with_results var_ar rls)) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x; normal_fact.args := vs |}).
  Proof.
    intros var_ar rls x n w vs Hrls Hn Hlen Hmut Hterm.
    eapply result_fact_intro; [ exact Hn | exact Hlen | | ].
    - pose proof (interp_drop_extra rls (result_rules var_ar) _ _ Hrls
                    (result_rules_conclude_res var_ar) Hmut) as Hx.
      cbn [fact_res_free normal_fact.rel] in Hx. apply Hx. exact I.
    - pose proof (interp_drop_extra rls (result_rules var_ar) _ _ Hrls
                    (result_rules_conclude_res var_ar) Hterm) as Hx.
      cbn [fact_res_free normal_fact.rel] in Hx. apply Hx. exact I.
  Qed.

End WithContext'.
