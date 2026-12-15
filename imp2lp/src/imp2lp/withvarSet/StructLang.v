From imp2lp.withvarSet Require Import Expr.
From imp2lp Require Import Value.
From Stdlib Require Import List String ZArith Zmod.
From coqutil Require Import Map.Interface.
From coqutil Require Datatypes.List.

Import ListNotations.

(* Structured source language: assignments to store locations, sequencing,
   conditionals and counted loops, over the store and expressions of [Expr].
   Loops are bounded, so the semantics is a total function.  [Struct2Src]
   compiles it to the CFG language. *)

Inductive cmd : Type :=
| CSkip
| CSeq (c1 c2 : cmd)
| CAssign (x : nat) (e : expr)        (* location x := e *)
| CIf (p : expr) (c1 c2 : cmd)
| CFor (i h : nat) (lo hi : expr) (c : cmd).
    (* i := lo; h := hi; while i <u h do (c; i := i + 1) *)

(* The increment of the loop counter [i] *)
Definition incr_loc (i : nat) : expr := EAtom (AWAdd (ALoc i) (AWord 1)).

(* Locations a command may assign *)
Fixpoint assigns (c : cmd) (x : nat) : Prop :=
  match c with
  | CSkip => False
  | CAssign y _ => y = x
  | CSeq c1 c2 | CIf _ c1 c2 => assigns c1 x \/ assigns c2 x
  | CFor i h _ _ c => i = x \/ h = x \/ assigns c x
  end.

Section WithMap.
  Context {W : Width}.
  Context {venv : map.map string value} {venv_ok : map.ok venv}.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.

  (* Semantics *)

  (* The number of iterations over the range [lo, hi) *)
  Definition for_count (lo hi : value) : nat :=
    match lo, hi with
    | VWord l, VWord u => Z.to_nat (Zmod.to_Z u - Zmod.to_Z l)
    | _, _ => 0
    end.

  (* A loop runs its body [for_count] times.  The body does not assign [i] or
     [h] (see [well_typed_cmd]), so this agrees with the while loop. *)
  Fixpoint interp_cmd (c : cmd) (s : list value) : list value :=
    match c with
    | CSkip => s
    | CSeq c1 c2 => interp_cmd c2 (interp_cmd c1 s)
    | CAssign x e => List.upd s x (interp_expr (venv:=venv) s e)
    | CIf p c1 c2 => match interp_expr (venv:=venv) s p with
                     | VBool true => interp_cmd c1 s
                     | _ => interp_cmd c2 s
                     end
    | CFor i h lo hi c =>
        let vlo := interp_expr (venv:=venv) s lo in
        let vhi := interp_expr (venv:=venv) s hi in
        Nat.iter (for_count vlo vhi)
          (fun s => let s' := interp_cmd c s in
                    List.upd s' i (interp_expr (venv:=venv) s' (incr_loc i)))
          (List.upd (List.upd s i vlo) h vhi)
    end.

  Lemma interp_cmd_length : forall c s,
      List.length (interp_cmd c s) = List.length s.
  Proof.
    induction c as [| c1 IH1 c2 IH2 | x e | p c1 IH1 c2 IH2 | i h lo hi c IH];
      intros s; cbn [interp_cmd].
    - reflexivity.
    - rewrite IH2, IH1; reflexivity.
    - apply List.upd_length.
    - destruct (interp_expr s p); auto.
      lazymatch goal with
      | |- context[match ?b with true => _ | false => _ end] => destruct b
      end; auto.
    - apply Nat.iter_invariant with (Inv := fun s' => List.length s' = List.length s).
      + intros s' Hs'.
        rewrite List.upd_length, IH; exact Hs'.
      + rewrite !List.upd_length; reflexivity.
  Qed.

  Lemma interp_cmd_unassigned : forall c x s,
      ~ assigns c x ->
      nth_error (interp_cmd c s) x = nth_error s x.
  Proof.
    induction c as [| c1 IH1 c2 IH2 | y e | p c1 IH1 c2 IH2 | i h lo hi c IH];
      intros x s Hx; cbn [assigns] in Hx; cbn [interp_cmd].
    - reflexivity.
    - rewrite IH2, IH1 by tauto; reflexivity.
    - apply List.nth_error_upd_diff; congruence.
    - destruct (interp_expr s p); try (apply IH2; tauto).
      lazymatch goal with
      | |- context[match ?b with true => _ | false => _ end] => destruct b
      end; [apply IH1 | apply IH2]; tauto.
    - apply Nat.iter_invariant with (Inv := fun s' => nth_error s' x = nth_error s x).
      + intros s' Hs'.
        rewrite List.nth_error_upd_diff, IH by (intro; subst; tauto); exact Hs'.
      + rewrite !List.nth_error_upd_diff by (intro; subst; tauto); reflexivity.
  Qed.

  (* Typing *)

  (* Types a store location may have.  Every CFG block reassigns every
     location, and no expression has a record type, so a record location
     could never be assigned. *)
  Definition loc_type (t : type) : Prop :=
    match t with
    | TRecord _ => False
    | _ => True
    end.

  Section WithGsig.
    Context (g_sig : list type).

    Inductive well_typed_cmd : cmd -> Prop :=
    | WTCSkip : well_typed_cmd CSkip
    | WTCSeq c1 c2 : well_typed_cmd c1 ->
                     well_typed_cmd c2 ->
                     well_typed_cmd (CSeq c1 c2)
    | WTCAssign x e t : nth_error g_sig x = Some t ->
                        type_of_expr (tenv:=tenv) g_sig e t ->
                        well_typed_cmd (CAssign x e)
    | WTCIf p c1 c2 : type_of_expr (tenv:=tenv) g_sig p TBool ->
                      well_typed_cmd c1 ->
                      well_typed_cmd c2 ->
                      well_typed_cmd (CIf p c1 c2)
    | WTCFor i h lo hi c : nth_error g_sig i = Some TWord ->
                           nth_error g_sig h = Some TWord ->
                           i <> h ->
                           type_of_expr (tenv:=tenv) g_sig lo TWord ->
                           type_of_expr (tenv:=tenv) g_sig hi TWord ->
                           ~ assigns c i ->
                           ~ assigns c h ->
                           well_typed_cmd c ->
                           well_typed_cmd (CFor i h lo hi c).
  End WithGsig.
End WithMap.
