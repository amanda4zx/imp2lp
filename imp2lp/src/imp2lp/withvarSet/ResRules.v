From imp2lp.withvarSet Require Import Intermediate Utils TargetLang.
From Stdlib Require Import List String ZArith Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface.
From imp2lp Require Value.

Import ListNotations.

(* The last compilation stage: the results of a run.

   The rules of the stage before record the value of every mutable variable at
   every step, so reading an answer out of them means knowing the step at which
   the program stopped.  This stage adds one rule per mutable variable,

     res_x(V...) :- mut_x(t, V...), terminate(t),

   collecting into [res_rel' x] the values variable [x] holds at termination,
   with no timestamp column.  Since a terminating run reaches [terminate] at
   exactly one step, these relations are the program's observable output.

   Nothing here knows which compiler produced the rules underneath: the two
   directions at the end assume only that those rules conclude no result
   relation.  [Src2Datalog] composes them with this compiler's first two
   stages. *)

Section WithContext'.
  Context {W : Value.Width}.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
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

  (* what the rules added here have in common: each concludes a result fact *)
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
