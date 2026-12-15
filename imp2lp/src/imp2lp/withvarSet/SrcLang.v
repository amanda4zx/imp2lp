From Stdlib Require Import String List Arith Lia.
From imp2lp Require Import MyTactics Value.
From imp2lp.withvarSet Require Import Expr.
From coqutil Require Import Map.Interface Tactics.case_match.

Import ListNotations.
Open Scope list_scope.

(* The CFG language: blocks of assignments to every location of the store,
   ending in a jump, a branch, or a return.  Its expressions are in [Expr]. *)

Variant flow : Type :=
  | FGoto (next_blk : nat)
  | FIf (e : expr) (next_blk1 : nat) (next_blk2 : nat)
  | FRet.

Variant block : Type :=
  Blk (asgns : list expr) (fl : flow).

(* Use a list to represent the store so the compilation is simpler later *)
(* First declare all mutable variables, each annotated with its schema *)
Record cfg_static := { sig : list type; blks : list block }.

Section WithWidth.
  Context {W : Width}.
(* Store and an optional pointer to the next block *)
Record cfg_dynamic := { str : list value; ptr : option nat }.
Record cfg := { sig_blks : cfg_static; str_ptr : cfg_dynamic }.
End WithWidth.

Section WithMap.
  Context {W : Width}.
  Context {venv: map.map string value} {venv_ok: map.ok venv}.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.

  Section WithGstr.
    Context (g_str : list value).

    Definition flow_step (fl : flow) : option nat :=
      match fl with
      | FGoto n => Some n
      | FIf p n1 n2 => Some match interp_expr g_str p with
                         | VBool true => n1
                         | _ => n2
                         end
      | FRet => None
      end.
  End WithGstr.

  Definition cfg_step (g_s : cfg_static) (g_d : cfg_dynamic) : option cfg_dynamic :=
    match g_d.(ptr) with
    | Some n =>
        match nth_error g_s.(blks) n with
        | Some (Blk asgns fl) =>
            let str' := List.map (interp_expr g_d.(str)) asgns in
            let ptr' := flow_step g_d.(str) fl in
            Some {| str := str'; ptr := ptr' |}
        | None => None
        end
    | None => None
    end.

  Fixpoint cfg_steps (g_s : cfg_static) (g_d : cfg_dynamic) (t : nat) : option cfg_dynamic :=
    match t with
    | O => Some g_d
    | S t => match cfg_steps g_s g_d t with
             | Some g_d' => cfg_step g_s g_d'
             | None => None
             end
    end.

  (* Running [t1] steps and then [t2] steps is running [t1 + t2] steps *)
  Lemma cfg_steps_add : forall g_s g_d g_d' t1 t2,
      cfg_steps g_s g_d t1 = Some g_d' ->
      cfg_steps g_s g_d (t1 + t2) = cfg_steps g_s g_d' t2.
  Proof.
    induction t2; intros H.
    - rewrite Nat.add_0_r; exact H.
    - rewrite Nat.add_succ_r; cbn.
      rewrite (IHt2 H); reflexivity.
  Qed.

  Lemma cfg_steps_trans : forall g_s g_d1 g_d2 g_d3 t1 t2,
      cfg_steps g_s g_d1 t1 = Some g_d2 ->
      cfg_steps g_s g_d2 t2 = Some g_d3 ->
      cfg_steps g_s g_d1 (t1 + t2) = Some g_d3.
  Proof.
    intros g_s g_d1 g_d2 g_d3 t1 t2 H1 H2.
    rewrite (cfg_steps_add _ _ _ _ _ H1); exact H2.
  Qed.

  (* A stopped CFG takes no more steps *)
  Lemma cfg_steps_stopped : forall g_s g_d t,
      g_d.(ptr) = None ->
      cfg_steps g_s g_d (S t) = None.
  Proof.
    intros g_s g_d t Hptr.
    induction t as [| t IH]; cbn [cfg_steps].
    - unfold cfg_step; rewrite Hptr; reflexivity.
    - cbn [cfg_steps] in IH; rewrite IH; reflexivity.
  Qed.

  (* Two runs from the same state that both stop end in the same state *)
  Lemma cfg_steps_stopped_unique : forall g_s g_d t1 t2 g_d1 g_d2,
      cfg_steps g_s g_d t1 = Some g_d1 -> g_d1.(ptr) = None ->
      cfg_steps g_s g_d t2 = Some g_d2 -> g_d2.(ptr) = None ->
      g_d1 = g_d2.
  Proof.
    intros g_s g_d t1 t2 g_d1 g_d2 H1 Hp1 H2 Hp2.
    destruct (Nat.lt_total t1 t2) as [Hlt | [<- | Hlt]].
    - replace t2 with (t1 + S (t2 - S t1)) in H2 by lia.
      rewrite (cfg_steps_add _ _ _ _ _ H1), cfg_steps_stopped in H2 by exact Hp1.
      discriminate H2.
    - rewrite H1 in H2; injection H2 as ->; reflexivity.
    - replace t1 with (t2 + S (t1 - S t2)) in H1 by lia.
      rewrite (cfg_steps_add _ _ _ _ _ H2), cfg_steps_stopped in H1 by exact Hp2.
      discriminate H1.
  Qed.

  Section WithGsig.
    Context (g_sig : list type).

    Definition well_typed_asgns (asgns : list expr) : Prop :=
      Forall2 (type_of_expr g_sig) asgns g_sig.

    Variant well_typed_flow (num_blks : nat) : flow -> Prop :=
      | WTFGoto n :
        n < num_blks ->
        well_typed_flow num_blks (FGoto n)
      | WTFIf p n1 n2 :
        n1 < num_blks ->
        n2 < num_blks ->
        type_of_expr g_sig p TBool ->
        well_typed_flow num_blks (FIf p n1 n2)
      | WTFRet :
        well_typed_flow num_blks FRet.

    Definition well_typed_block (num_blks : nat) (blk : block) : Prop :=
      match blk with
        Blk asgns fl =>
          well_typed_asgns asgns /\ well_typed_flow num_blks fl
      end.
  End WithGsig.

  Definition well_typed_cfg (g : cfg) : Prop :=
    let num_blks := List.length g.(sig_blks).(blks) in
    let g_sig := g.(sig_blks).(sig) in
    let g_blks := g.(sig_blks).(blks) in
    let g_str := g.(str_ptr).(str) in
    let g_ptr := g.(str_ptr).(ptr) in
    sig_wf g_sig /\
    Forall (well_typed_block g_sig num_blks) g_blks /\
      str_wf g_sig g_str /\
      match g_ptr with
      | Some n => n < num_blks
      | None => True
      end.

  Lemma asgns_type_sound' : forall sig sig' str asgns,
      str_wf sig str ->
      sig_wf sig ->
      Forall2 (type_of_expr sig) asgns sig' ->
      str_wf sig' (List.map (interp_expr str) asgns).
  Proof.
    unfold str_wf; induction 3; cbn; auto.
    constructor; auto.
    eapply expr_type_sound; eauto.
  Qed.

  Lemma asgns_type_sound : forall sig str asgns,
      str_wf sig str ->
      sig_wf sig ->
      well_typed_asgns sig asgns ->
      str_wf sig (List.map (interp_expr str) asgns).
  Proof.
    unfold well_typed_asgns; intros.
    eapply asgns_type_sound'; eauto.
  Qed.

  Lemma flow_type_sound : forall sig num_blks fl str,
      str_wf sig str ->
      sig_wf sig ->
      well_typed_flow sig num_blks fl ->
      match flow_step str fl with
      | Some n => n < num_blks
      | None => True
      end.
  Proof.
    inversion 3; subst; cbn; auto.
    eapply expr_type_sound in H4; eauto.
    invert_type_of_value.
    case_match; auto.
  Qed.

  Ltac invert_well_typed_block :=
    lazymatch goal with
      H: well_typed_block _ _ _ |- _ =>
        inversion H; subst; clear H
    end.

  Ltac apply_nth_error_In :=
    lazymatch goal with
      H: nth_error _ _ = Some _ |- _ =>
        apply nth_error_In in H
    end.

  Lemma cfg_step_preservation : forall g_s g_d g_d',
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d |} ->
      cfg_step g_s g_d = Some g_d' ->
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d' |}.
  Proof.
    inversion 1; cbn in *.
    unfold cfg_step; intros.
    repeat destruct_match_hyp; try discriminate.
    do_injection; clear_refl.
    constructor; cbn; intuition idtac.
    all:
      apply_nth_error_In;
      apply_Forall_In;
      invert_well_typed_block.
    1:{ apply asgns_type_sound; assumption. }
    1:{ eapply flow_type_sound; eassumption. }
  Qed.

  Theorem cfg_steps_preservation : forall g_s ts g_d g_d',
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d |} ->
      cfg_steps g_s g_d ts = Some g_d' ->
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d' |}.
  Proof.
    induction ts; cbn; intros.
    1:{ do_injection; assumption. }
    1:{ destruct_match_hyp; try discriminate.
        eapply cfg_step_preservation.
        2: eauto.
        1: eapply IHts; eauto. }
  Qed.

  Lemma lt_length__nth_error : forall A (l : list A) n,
      n < List.length l ->
      exists a, In a l /\ nth_error l n = Some a.
  Proof.
    induction l; cbn; intros.
    1: apply Nat.nlt_0_r in H; intuition fail.
    destruct n.
    1: eexists; eauto.
    apply Nat.succ_lt_mono in H.
    apply IHl in H.
    destruct_exists. intuition eauto.
  Qed.

  Theorem cfg_step_progress : forall g_s g_d b,
      well_typed_cfg {| sig_blks := g_s; str_ptr := g_d |} ->
      g_d.(ptr) = Some b ->
      exists g_d', cfg_step g_s g_d = Some g_d'.
  Proof.
    inversion 1; cbn in *; subst.
    unfold cfg_step.
    intros; repeat rewrite_l_to_r.
    intuition idtac.
    lazymatch goal with
      H: _ < _ |- _ =>
        apply nth_error_Some in H
    end.
    case_match; intuition idtac.
    apply_nth_error_In; apply_Forall_In.
    case_match; invert_well_typed_block.
    eauto.
  Qed.
End WithMap.
