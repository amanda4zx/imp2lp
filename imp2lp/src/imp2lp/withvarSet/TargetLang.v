From imp2lp.withvarSet Require Import Intermediate Utils.
From Stdlib Require Import List String ZArith.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface Eqb.
From Datalog.Util Require Import Eqb.
From imp2lp Require Value.

Import ListNotations.

(* The target language: plain Datalog, as the compiler emits it.

   Each fact carries a timestamp as its first column, so a relation holds the
   values a source variable took at each step rather than its final value.
   Relations are the IR's global relations (the store, the program counter and
   termination), and the auxiliary relations of a compiled module, tagged by the
   block and the slot they belong to.  One kind carries no timestamp: the result
   relations, which hold a variable's value once the run has stopped.  The
   predicates at the end of this file say which rules and facts mention them,
   and [ResRules] adds the rules that fill them.

   Like SrcLang and Intermediate, this file defines a language and instantiates
   the Datalog framework for it, together with the basic facts about that
   instantiation.  The compilers into it live elsewhere. *)

(* ===== The target instantiation ===== *)

Variant rel' : Type :=
  | glob_rel' : global_rel -> rel'
  | aux_rel' (b : nat) (x : option nat) (a : nat)
  | res_rel' (x : nat).
  (* b: block, x: Some i when lowering the assignment to variable i,
     None for a branch condition; a: the IR's auxiliary relation number.
     res_rel' x: the value of mutable variable x at termination, with no
     timestamp column -- the program's observable output. *)

Variant var' : Type :=
  | dvar' (v : dvar)
  | time_var.

Definition dvar_eq_dec : forall x y : dvar, {x = y} + {x <> y}.
Proof.
  decide equality; auto using String.string_dec, PeanoNat.Nat.eq_dec.
Defined.

Section WithWidth.
  Context {W : Value.Width}.

(* The IR's types, named before the target instances shadow the abbreviations *)
Definition ir_expr := @expr.expr dvar fn.
Definition ir_clause := @clause.clause Intermediate.rel dvar fn.
Definition ir_rule := @rule.rule Intermediate.rel dvar fn aggregator.
Definition ir_fact {value_set : map.map (list dvalue) unit} :=
  @fact.fact Intermediate.rel dvalue _ value_set.
Definition ir_normal_fact := @normal_fact.normal_fact Intermediate.rel dvalue.

#[local] Register Scheme eqb_option as beq for option.
Scheme Boolean Equality for rel'.
#[export] Instance rel'_eqb : Eqb rel' := rel'_beq.
#[export] Instance rel'_eqb_ok : Eqb_ok rel'_eqb.
Proof. eqb_ok. Qed.

Scheme Boolean Equality for var'.
#[export] Instance var'_eqb : Eqb var' := var'_beq.
#[export] Instance var'_eqb_ok : Eqb_ok var'_eqb.
Proof. eqb_ok. Qed.

#[export] Instance tgt_relT : relT := rel'.
#[export] Instance tgt_exprvarT : exprvarT := var'.

Section WithContext'.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
  #[export] Instance tgt_params : datalog_params (_rel := rel') (_exprvar := var') := {}.

  Definition mk_clause' (R : rel') (args : list expr) : clause :=
    {| clause.rel := R; clause.args := args |}.

  Definition time : expr := expr.var time_var.

  Definition one_plus (e : expr) : expr := expr.app (fnN fn_Incr) [e].

  Definition zero : expr := expr.app (fnN (fn_NLit 0)) [].

  (* One variable per column; [n] is the arity of the mutable variable *)
  Definition mut_args (n : nat) : list expr :=
    List.map (fun i => expr.var (dvar' (mut_var i))) (seq 0 n).

  Definition tgt_program (rls : list rule) : program :=
    {| program.rules := rls; program.meta_rules := [] |}.

  Definition is_impl (rl : rule) : Prop :=
    match rl with
    | rule.impl _ _ => True
    | _ => False
    end.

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

  (* Equalities on the target's relations: the instance type blocks the usual
     [discriminate], so state them at the underlying inductive. *)
  Lemma glob_aux_disj : forall g b x a,
      @eq rel' (glob_rel' g) (aux_rel' b x a) -> False.
  Proof. intros. discriminate. Qed.

  Lemma aux_rel'_inj : forall b x a b' x' a',
      @eq rel' (aux_rel' b x a) (aux_rel' b' x' a') -> b = b' /\ x = x' /\ a = a'.
  Proof. intros. injection H. auto. Qed.

  Lemma res_rel'_inj : forall x y, @eq rel' (res_rel' x) (res_rel' y) -> x = y.
  Proof. intros x y H. injection H. auto. Qed.

  Lemma glob_res_disj : forall g x, @eq rel' (glob_rel' g) (res_rel' x) -> False.
  Proof. intros. discriminate. Qed.

  Lemma aux_res_disj : forall b x a y,
      @eq rel' (aux_rel' b x a) (res_rel' y) -> False.
  Proof. intros. discriminate. Qed.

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

  Lemma interp_zero_intro : forall (c' : context'), expr.interp c' zero (DVNat 0).
  Proof.
    intros. econstructor; [ constructor | reflexivity ].
  Qed.

  Lemma interp_one_plus_intro : forall (c' : context') e t,
      expr.interp c' e (DVNat t) ->
      expr.interp c' (one_plus e) (DVNat (S t)).
  Proof.
    intros c' e t H. econstructor;
      [ constructor; [ exact H | constructor ] | reflexivity ].
  Qed.

  Lemma interp_blit_intro : forall (c' : context') bb,
      expr.interp c' (expr.app (fnB (fn_BLit bb)) []) (DVBool bb).
  Proof.
    intros. econstructor; [ constructor | reflexivity ].
  Qed.
  (* ===== Rules and facts that mention no result relation =====

     The last compilation stage adds rules on [res_rel'] to a program that had
     none.  These predicates say that a rule, or a fact, belongs to the part
     underneath, and the two lemmas below say how derivability moves between a
     rule set and one extended that way. *)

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

  Definition fact_res_free (nf : normal_fact) : Prop :=
    match nf.(normal_fact.rel) with
    | res_rel' _ => False
    | _ => True
    end.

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
End WithContext'.
End WithWidth.
