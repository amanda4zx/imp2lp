From imp2lp.withvarSet Require Import Expr StructLang Struct2Datalog
  Intermediate TargetLang Src2IR.
From imp2lp Require Import Value.
From Stdlib Require Import List String ZArith Zmod Lia.
From Datalog Require Import Datalog.
From coqutil Require Import Map.Interface.
From coqutil Require Map.SortedListString.

Import ListNotations.

(* ===== Worked examples of the whole pipeline =====

   Three structured programs, compiled all the way to Datalog.  For each one:

     (1) the program and its initial store;
     (2) the hypotheses of the pipeline theorems: the signature is well formed,
         no location is a record, the program is well typed, and the store
         fits the signature;
     (3) the final value of a location, by running the structured semantics;
     (4) the facts the compiled Datalog program derives on that location's
         result relation are exactly the rows of that value:
         [compile_result_exact], which is [compile_result_sound] in one
         direction and [compile_result_complete] in the other.

   Words are 32 bits wide here, so that the semantics computes. *)

#[local] Instance W32 : Width := 32%Z.

Section Examples.
  Local Open Scope string_scope.

  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.

  #[local] Instance tenv_ex : map.map string Expr.type := SortedListString.map _.
  #[local] Instance tenv_ex_ok : map.ok tenv_ex := SortedListString.ok _.
  #[local] Instance venv_ex : map.map string Value.value := SortedListString.map _.
  #[local] Instance venv_ex_ok : map.ok venv_ex := SortedListString.ok _.

  (* Proves the hypotheses of the pipeline theorems for a concrete program *)
  Ltac wt := repeat (cbn; first [ reflexivity
                                | lia
                                | apply NoDup_nil
                                | apply NoDup_cons; [ cbn; intuition discriminate | ]
                                | apply Forall_nil | apply Forall_cons
                                | apply Forall2_nil | apply Forall2_cons
                                | constructor
                                | econstructor ]).

  Definition w (n : Z) : Value.value := VWord (Zmod.of_Z _ n).
  Definition dw (n : Z) : dvalue := DVWord (Zmod.of_Z _ n).
  Definition aw (n : Z) : Expr.expr := EAtom (AWord n).

  (* ================================================================= *)
  (* Example 1: a sum over a range read from the store                  *)
  (* ================================================================= *)

  (* Locations: 0 n, 1 i, 2 h, 3 acc.

       acc := 0;
       for i in [0, n) do acc := acc + i

     The bound [n] is read from the store, where it is 10; [acc] starts at 7,
     which the first assignment overwrites. *)

  Definition sum_sig : list Expr.type := [TWord; TWord; TWord; TWord].

  Definition sum_prog : cmd :=
    CSeq (CAssign 3 (aw 0))
      (CFor 1 2 (aw 0) (EAtom (ALoc 0))
         (CAssign 3 (EAtom (AWAdd (ALoc 3) (ALoc 1))))).

  Definition sum_init : list Value.value := [w 10; w 0; w 0; w 7].

  Lemma sum_hyps :
    sig_wf sum_sig /\ Forall loc_type sum_sig /\
      well_typed_cmd (tenv:=tenv_ex) sum_sig sum_prog /\ str_wf sum_sig sum_init.
  Proof. unfold sig_wf, str_wf; wt. Qed.

  Lemma sum_final : nth_error (interp_cmd (venv:=venv_ex) sum_prog sum_init) 3 = Some (w 45).
  Proof. reflexivity. Qed.

  Theorem sum_result : forall vs,
      program.interp (compile sum_sig sum_prog sum_init) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 3; normal_fact.args := vs |})
      <-> In vs [[dw 45]].
  Proof.
    destruct sum_hyps as (Hwf & Hloc & Hwt & Hstr).
    exact (compile_result_exact _ _ _ _ _ Hwf Hloc Hwt Hstr sum_final).
  Qed.

  (* ================================================================= *)
  (* Example 2: nested loops and a conditional                          *)
  (* ================================================================= *)

  (* Locations: 0 i, 1 h, 2 j, 3 h2, 4 odd, 5 even.

       odd := 0; even := 0;
       for i in [1, 6) do
         for j in [0, i) do
           if (i + j) & 1 = 1 then odd := odd + 1 else even := even + 1

     The inner loop's bound is the outer counter.  Of the 15 pairs j < i < 6,
     9 have an odd sum and 6 an even one. *)

  Definition pairs_sig : list Expr.type := repeat TWord 6.

  Definition incr (x : nat) : cmd := CAssign x (EAtom (AWAdd (ALoc x) (AWord 1))).

  Definition pairs_prog : cmd :=
    CSeq (CAssign 4 (aw 0))
      (CSeq (CAssign 5 (aw 0))
         (CFor 0 1 (aw 1) (aw 6)
            (CFor 2 3 (aw 0) (EAtom (ALoc 0))
               (CIf (EAtom (AEq (AWAnd (AWAdd (ALoc 0) (ALoc 2)) (AWord 1)) (AWord 1)))
                  (incr 4) (incr 5))))).

  Definition pairs_init : list Value.value := repeat (w 0) 6.

  Lemma pairs_hyps :
    sig_wf pairs_sig /\ Forall loc_type pairs_sig /\
      well_typed_cmd (tenv:=tenv_ex) pairs_sig pairs_prog /\ str_wf pairs_sig pairs_init.
  Proof. unfold sig_wf, str_wf; wt. Qed.

  Lemma pairs_final_odd :
    nth_error (interp_cmd (venv:=venv_ex) pairs_prog pairs_init) 4 = Some (w 9).
  Proof. reflexivity. Qed.

  Lemma pairs_final_even :
    nth_error (interp_cmd (venv:=venv_ex) pairs_prog pairs_init) 5 = Some (w 6).
  Proof. reflexivity. Qed.

  Theorem pairs_result_odd : forall vs,
      program.interp (compile pairs_sig pairs_prog pairs_init) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 4; normal_fact.args := vs |})
      <-> In vs [[dw 9]].
  Proof.
    destruct pairs_hyps as (Hwf & Hloc & Hwt & Hstr).
    exact (compile_result_exact _ _ _ _ _ Hwf Hloc Hwt Hstr pairs_final_odd).
  Qed.

  Theorem pairs_result_even : forall vs,
      program.interp (compile pairs_sig pairs_prog pairs_init) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 5; normal_fact.args := vs |})
      <-> In vs [[dw 6]].
  Proof.
    destruct pairs_hyps as (Hwf & Hloc & Hwt & Hstr).
    exact (compile_result_exact _ _ _ _ _ Hwf Hloc Hwt Hstr pairs_final_even).
  Qed.

  (* ================================================================= *)
  (* Example 3: building a table in a loop, then filtering it           *)
  (* ================================================================= *)

  (* Locations: 0 i, 1 h, 2 squares, 3 small, the last two tables of
     (n, sq) rows.

       for i in [0, 5) do squares := insert {sq: i * i, n: i} into squares;
       small := filter r from squares where r.sq <u 10

     [small] ends with the rows for 0 to 3; 4 * 4 = 16 is filtered out. *)

  Definition sq_row : Expr.type := TRecord [("n", TWord); ("sq", TWord)].

  Definition squares_sig : list Expr.type := [TWord; TWord; TSet sq_row; TSet sq_row].

  Definition squares_prog : cmd :=
    CSeq
      (CFor 0 1 (aw 0) (aw 5)
         (CAssign 2 (ESetInsert (RRecord [("sq", AWMul (ALoc 0) (ALoc 0)); ("n", ALoc 0)])
                       (ELoc 2))))
      (CAssign 3 (EFilter (ELoc 2) "r" [AWLtu (AAccess "r" "sq") (AWord 10)])).

  Definition squares_init : list Value.value := [w 0; w 0; VSet []; VSet []].

  Lemma squares_hyps :
    sig_wf squares_sig /\ Forall loc_type squares_sig /\
      well_typed_cmd (tenv:=tenv_ex) squares_sig squares_prog /\
      str_wf squares_sig squares_init.
  Proof. unfold sig_wf, str_wf; wt. Qed.

  Definition mk_sq (n sq : Z) : Value.value := VRecord [("n", w n); ("sq", w sq)].

  Lemma squares_final :
    nth_error (interp_cmd (venv:=venv_ex) squares_prog squares_init) 3
    = Some (VSet [mk_sq 0 0; mk_sq 1 1; mk_sq 2 4; mk_sq 3 9]).
  Proof. reflexivity. Qed.

  Theorem squares_result : forall vs,
      program.interp (compile squares_sig squares_prog squares_init) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' 3; normal_fact.args := vs |})
      <-> In vs [[dw 0; dw 0]; [dw 1; dw 1]; [dw 2; dw 4]; [dw 3; dw 9]].
  Proof.
    destruct squares_hyps as (Hwf & Hloc & Hwt & Hstr).
    exact (compile_result_exact _ _ _ _ _ Hwf Hloc Hwt Hstr squares_final).
  Qed.
End Examples.
