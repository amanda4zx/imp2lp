From Stdlib Require Import List Arith.PeanoNat.

Import ListNotations.

(* Utilities shared by the two compiler phases *)

(* Apply [f] to each element of a list together with its index, concatenating
   the results; [apply_with_idx] starts the indices at 0. *)
Fixpoint apply_with_idx' {A B} (f : nat -> A -> list B) (x : nat) (l : list A) : list B :=
  match l with
  | [] => []
  | a :: l => f x a ++ apply_with_idx' f (S x) l
  end.

Definition apply_with_idx {A B} (f : nat -> A -> list B) := apply_with_idx' f 0.

Lemma Forall_apply_with_idx' : forall A B (f : nat -> A -> list B) (P : B -> Prop) l n,
    (forall i a, nth_error l i = Some a -> Forall P (f (n + i) a)) ->
    Forall P (apply_with_idx' f n l).
Proof.
  induction l; cbn; intros n H; [ constructor | ].
  apply Forall_app. split.
  - specialize (H 0 a eq_refl). rewrite PeanoNat.Nat.add_0_r in H. assumption.
  - apply IHl. intros i a' Hnth.
    specialize (H (S i) a' Hnth).
    rewrite PeanoNat.Nat.add_succ_comm. assumption.
Qed.

Lemma Forall_apply_with_idx : forall A B (f : nat -> A -> list B) (P : B -> Prop) l,
    (forall i a, nth_error l i = Some a -> Forall P (f i a)) ->
    Forall P (apply_with_idx f l).
Proof.
  intros. apply Forall_apply_with_idx'. cbn. assumption.
Qed.

Lemma Forall2_nth_error_l : forall A B (P : A -> B -> Prop) l1 l2 i a,
    Forall2 P l1 l2 ->
    nth_error l1 i = Some a ->
    exists b, nth_error l2 i = Some b /\ P a b.
Proof.
  intros A B P l1 l2 i a H. revert i.
  induction H; intros i Hnth; destruct i; cbn in *; try discriminate.
  - injection Hnth as ->. eauto.
  - auto.
Qed.

Lemma In_apply_with_idx' : forall A B (f : nat -> A -> list B) l n x,
    In x (apply_with_idx' f n l) ->
    exists i a, nth_error l i = Some a /\ In x (f (n + i) a).
Proof.
  induction l; cbn; intros n x Hin; [ contradiction | ].
  apply in_app_or in Hin. destruct Hin as [Hin | Hin].
  - exists 0, a. rewrite PeanoNat.Nat.add_0_r. auto.
  - apply IHl in Hin. destruct Hin as [i [a' [Hnth Hin]]].
    exists (S i), a'. split; [ assumption | ].
    rewrite <- PeanoNat.Nat.add_succ_comm. assumption.
Qed.

Lemma In_apply_with_idx : forall A B (f : nat -> A -> list B) l x,
    In x (apply_with_idx f l) ->
    exists i a, nth_error l i = Some a /\ In x (f i a).
Proof. intros. apply In_apply_with_idx' in H. exact H. Qed.

Lemma Forall2_map_l_inv : forall A B C (f : A -> B) (R : B -> C -> Prop) l l',
    Forall2 R (map f l) l' ->
    Forall2 (fun x y => R (f x) y) l l'.
Proof.
  induction l; cbn; intros l' H; inversion H; subst; constructor; auto.
Qed.

Lemma In_apply_with_idx_intro' : forall A B (f : nat -> A -> list B) l n i a x,
    nth_error l i = Some a ->
    In x (f (n + i) a) ->
    In x (apply_with_idx' f n l).
Proof.
  induction l as [ | a0 l IHl ]; cbn; intros n i a x Hnth Hin;
    [ destruct i; discriminate | ].
  destruct i; cbn in Hnth.
  - injection Hnth as <-. apply in_or_app. left.
    rewrite PeanoNat.Nat.add_0_r in Hin. assumption.
  - apply in_or_app. right. eapply IHl; [ eassumption | ].
    rewrite <- PeanoNat.Nat.add_succ_comm in Hin. assumption.
Qed.

Lemma In_apply_with_idx_intro : forall A B (f : nat -> A -> list B) l i a x,
    nth_error l i = Some a ->
    In x (f i a) ->
    In x (apply_with_idx f l).
Proof. intros. eapply In_apply_with_idx_intro'; eassumption. Qed.

(* An element of the right-hand list of a [Forall2] comes from some element of
   the left-hand one *)
Lemma Forall2_In_r : forall A B (R : A -> B -> Prop) l1 l2 y,
    Forall2 R l1 l2 -> In y l2 -> exists x, R x y /\ In x l1.
Proof.
  induction 1; cbn; intros Hin; [ contradiction | ].
  destruct Hin as [ <- | Hin ]; [ eauto | ].
  destruct (IHForall2 Hin) as [x' [Hx Hin']]. eauto.
Qed.
