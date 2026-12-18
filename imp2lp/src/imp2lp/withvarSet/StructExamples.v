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
         direction and [compile_result_complete] in the other;
     (5) the compiled Datalog program, printed in the usual rule notation.

   Words are 32 bits wide here, so that the semantics computes.

   The printed programs were produced from [compile] by [vm_compute] and a
   pretty-printer that is not part of this development; a raw [Compute] of
   [compile] prints Rocq terms too large to read.  In them, T is the step
   number, the first column of every relation except the results:

     mutX(T, ...)          the rows of location X at step T
     blkB(T)               block B of the CFG program runs at step T
     terminate(T)          the program has stopped at step T
     aux_bB_xX_A(T, ...)   auxiliary relation A of block B's assignment to X
     cond_bB_A(T, ...)     auxiliary relation A of block B's branch condition
     resX(...)             the rows of location X once the program has stopped

   Vi is the variable for column i, r.a the attribute a of the row variable r,
   and a bare attribute name a the variable for that attribute of a set's rows.
   Words are printed in decimal, and <u is unsigned less-than.  A rule with an
   empty body, such as aux_b0_x3_0(T, 0), holds for every value of T. *)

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

  (* The compiled program, 65 rules:

       % initial store and entry block, at step 0
       blk0(0).
       mut0(0, 10).
       mut1(0, 0).
       mut2(0, 0).
       mut3(0, 7).

       % block 0: acc := 0
       mut0(T+1, V0) :- aux_b0_x0_0(T, V0), blk0(T).
       aux_b0_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b0_x1_0(T, V0), blk0(T).
       aux_b0_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b0_x2_0(T, V0), blk0(T).
       aux_b0_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b0_x3_0(T, V0), blk0(T).
       aux_b0_x3_0(T, 0).
       blk1(T+1) :- blk0(T).

       % block 1, loop entry: i := 0; h := n
       mut0(T+1, V0) :- aux_b1_x0_0(T, V0), blk1(T).
       aux_b1_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b1_x1_0(T, V0), blk1(T).
       aux_b1_x1_0(T, 0).
       mut2(T+1, V0) :- aux_b1_x2_0(T, V0), blk1(T).
       aux_b1_x2_0(T, V0) :- mut0(T, V0).
       mut3(T+1, V0) :- aux_b1_x3_0(T, V0), blk1(T).
       aux_b1_x3_0(T, V3) :- mut3(T, V3).
       blk2(T+1) :- blk1(T).

       % block 2, loop test: i <u h
       mut0(T+1, V0) :- aux_b2_x0_0(T, V0), blk2(T).
       aux_b2_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b2_x1_0(T, V0), blk2(T).
       aux_b2_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b2_x2_0(T, V0), blk2(T).
       aux_b2_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b2_x3_0(T, V0), blk2(T).
       aux_b2_x3_0(T, V3) :- mut3(T, V3).
       cond_b2_0(T, (V1 <u V2)) :- mut1(T, V1), mut2(T, V2).
       blk3(T+1) :- blk2(T), cond_b2_0(T, true).
       blk5(T+1) :- blk2(T), cond_b2_0(T, false).

       % block 3, loop body: acc := acc + i
       mut0(T+1, V0) :- aux_b3_x0_0(T, V0), blk3(T).
       aux_b3_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b3_x1_0(T, V0), blk3(T).
       aux_b3_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b3_x2_0(T, V0), blk3(T).
       aux_b3_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b3_x3_0(T, V0), blk3(T).
       aux_b3_x3_0(T, (V3 + V1)) :- mut3(T, V3), mut1(T, V1).
       blk4(T+1) :- blk3(T).

       % block 4, loop increment: i := i + 1
       mut0(T+1, V0) :- aux_b4_x0_0(T, V0), blk4(T).
       aux_b4_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b4_x1_0(T, V0), blk4(T).
       aux_b4_x1_0(T, (V1 + 1)) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b4_x2_0(T, V0), blk4(T).
       aux_b4_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b4_x3_0(T, V0), blk4(T).
       aux_b4_x3_0(T, V3) :- mut3(T, V3).
       blk2(T+1) :- blk4(T).

       % block 5: return
       mut0(T+1, V0) :- aux_b5_x0_0(T, V0), blk5(T).
       aux_b5_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b5_x1_0(T, V0), blk5(T).
       aux_b5_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b5_x2_0(T, V0), blk5(T).
       aux_b5_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b5_x3_0(T, V0), blk5(T).
       aux_b5_x3_0(T, V3) :- mut3(T, V3).
       terminate(T+1) :- blk5(T).

       % results: each location once the program has stopped
       res0(V0) :- mut0(T, V0), terminate(T).
       res1(V0) :- mut1(T, V0), terminate(T).
       res2(V0) :- mut2(T, V0), terminate(T).
       res3(V0) :- mut3(T, V0), terminate(T).
  *)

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

  (* The compiled program, 175 rules:

       % initial store and entry block, at step 0
       blk0(0).
       mut0(0, 0).
       mut1(0, 0).
       mut2(0, 0).
       mut3(0, 0).
       mut4(0, 0).
       mut5(0, 0).

       % block 0: odd := 0
       mut0(T+1, V0) :- aux_b0_x0_0(T, V0), blk0(T).
       aux_b0_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b0_x1_0(T, V0), blk0(T).
       aux_b0_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b0_x2_0(T, V0), blk0(T).
       aux_b0_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b0_x3_0(T, V0), blk0(T).
       aux_b0_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b0_x4_0(T, V0), blk0(T).
       aux_b0_x4_0(T, 0).
       mut5(T+1, V0) :- aux_b0_x5_0(T, V0), blk0(T).
       aux_b0_x5_0(T, V5) :- mut5(T, V5).
       blk1(T+1) :- blk0(T).

       % block 1: even := 0
       mut0(T+1, V0) :- aux_b1_x0_0(T, V0), blk1(T).
       aux_b1_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b1_x1_0(T, V0), blk1(T).
       aux_b1_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b1_x2_0(T, V0), blk1(T).
       aux_b1_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b1_x3_0(T, V0), blk1(T).
       aux_b1_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b1_x4_0(T, V0), blk1(T).
       aux_b1_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b1_x5_0(T, V0), blk1(T).
       aux_b1_x5_0(T, 0).
       blk2(T+1) :- blk1(T).

       % block 2, outer loop entry: i := 1; h := 6
       mut0(T+1, V0) :- aux_b2_x0_0(T, V0), blk2(T).
       aux_b2_x0_0(T, 1).
       mut1(T+1, V0) :- aux_b2_x1_0(T, V0), blk2(T).
       aux_b2_x1_0(T, 6).
       mut2(T+1, V0) :- aux_b2_x2_0(T, V0), blk2(T).
       aux_b2_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b2_x3_0(T, V0), blk2(T).
       aux_b2_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b2_x4_0(T, V0), blk2(T).
       aux_b2_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b2_x5_0(T, V0), blk2(T).
       aux_b2_x5_0(T, V5) :- mut5(T, V5).
       blk3(T+1) :- blk2(T).

       % block 3, outer loop test: i <u h
       mut0(T+1, V0) :- aux_b3_x0_0(T, V0), blk3(T).
       aux_b3_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b3_x1_0(T, V0), blk3(T).
       aux_b3_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b3_x2_0(T, V0), blk3(T).
       aux_b3_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b3_x3_0(T, V0), blk3(T).
       aux_b3_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b3_x4_0(T, V0), blk3(T).
       aux_b3_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b3_x5_0(T, V0), blk3(T).
       aux_b3_x5_0(T, V5) :- mut5(T, V5).
       cond_b3_0(T, (V0 <u V1)) :- mut0(T, V0), mut1(T, V1).
       blk4(T+1) :- blk3(T), cond_b3_0(T, true).
       blk11(T+1) :- blk3(T), cond_b3_0(T, false).

       % block 4, inner loop entry: j := 0; h2 := i
       mut0(T+1, V0) :- aux_b4_x0_0(T, V0), blk4(T).
       aux_b4_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b4_x1_0(T, V0), blk4(T).
       aux_b4_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b4_x2_0(T, V0), blk4(T).
       aux_b4_x2_0(T, 0).
       mut3(T+1, V0) :- aux_b4_x3_0(T, V0), blk4(T).
       aux_b4_x3_0(T, V0) :- mut0(T, V0).
       mut4(T+1, V0) :- aux_b4_x4_0(T, V0), blk4(T).
       aux_b4_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b4_x5_0(T, V0), blk4(T).
       aux_b4_x5_0(T, V5) :- mut5(T, V5).
       blk5(T+1) :- blk4(T).

       % block 5, inner loop test: j <u h2
       mut0(T+1, V0) :- aux_b5_x0_0(T, V0), blk5(T).
       aux_b5_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b5_x1_0(T, V0), blk5(T).
       aux_b5_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b5_x2_0(T, V0), blk5(T).
       aux_b5_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b5_x3_0(T, V0), blk5(T).
       aux_b5_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b5_x4_0(T, V0), blk5(T).
       aux_b5_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b5_x5_0(T, V0), blk5(T).
       aux_b5_x5_0(T, V5) :- mut5(T, V5).
       cond_b5_0(T, (V2 <u V3)) :- mut2(T, V2), mut3(T, V3).
       blk6(T+1) :- blk5(T), cond_b5_0(T, true).
       blk10(T+1) :- blk5(T), cond_b5_0(T, false).

       % block 6: if (i + j) & 1 = 1
       mut0(T+1, V0) :- aux_b6_x0_0(T, V0), blk6(T).
       aux_b6_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b6_x1_0(T, V0), blk6(T).
       aux_b6_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b6_x2_0(T, V0), blk6(T).
       aux_b6_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b6_x3_0(T, V0), blk6(T).
       aux_b6_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b6_x4_0(T, V0), blk6(T).
       aux_b6_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b6_x5_0(T, V0), blk6(T).
       aux_b6_x5_0(T, V5) :- mut5(T, V5).
       cond_b6_0(T, (((V0 + V2) & 1) == 1)) :- mut0(T, V0), mut2(T, V2).
       blk7(T+1) :- blk6(T), cond_b6_0(T, true).
       blk8(T+1) :- blk6(T), cond_b6_0(T, false).

       % block 7, then: odd := odd + 1
       mut0(T+1, V0) :- aux_b7_x0_0(T, V0), blk7(T).
       aux_b7_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b7_x1_0(T, V0), blk7(T).
       aux_b7_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b7_x2_0(T, V0), blk7(T).
       aux_b7_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b7_x3_0(T, V0), blk7(T).
       aux_b7_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b7_x4_0(T, V0), blk7(T).
       aux_b7_x4_0(T, (V4 + 1)) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b7_x5_0(T, V0), blk7(T).
       aux_b7_x5_0(T, V5) :- mut5(T, V5).
       blk9(T+1) :- blk7(T).

       % block 8, else: even := even + 1
       mut0(T+1, V0) :- aux_b8_x0_0(T, V0), blk8(T).
       aux_b8_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b8_x1_0(T, V0), blk8(T).
       aux_b8_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b8_x2_0(T, V0), blk8(T).
       aux_b8_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b8_x3_0(T, V0), blk8(T).
       aux_b8_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b8_x4_0(T, V0), blk8(T).
       aux_b8_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b8_x5_0(T, V0), blk8(T).
       aux_b8_x5_0(T, (V5 + 1)) :- mut5(T, V5).
       blk9(T+1) :- blk8(T).

       % block 9, inner loop increment: j := j + 1
       mut0(T+1, V0) :- aux_b9_x0_0(T, V0), blk9(T).
       aux_b9_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b9_x1_0(T, V0), blk9(T).
       aux_b9_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b9_x2_0(T, V0), blk9(T).
       aux_b9_x2_0(T, (V2 + 1)) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b9_x3_0(T, V0), blk9(T).
       aux_b9_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b9_x4_0(T, V0), blk9(T).
       aux_b9_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b9_x5_0(T, V0), blk9(T).
       aux_b9_x5_0(T, V5) :- mut5(T, V5).
       blk5(T+1) :- blk9(T).

       % block 10, outer loop increment: i := i + 1
       mut0(T+1, V0) :- aux_b10_x0_0(T, V0), blk10(T).
       aux_b10_x0_0(T, (V0 + 1)) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b10_x1_0(T, V0), blk10(T).
       aux_b10_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b10_x2_0(T, V0), blk10(T).
       aux_b10_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b10_x3_0(T, V0), blk10(T).
       aux_b10_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b10_x4_0(T, V0), blk10(T).
       aux_b10_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b10_x5_0(T, V0), blk10(T).
       aux_b10_x5_0(T, V5) :- mut5(T, V5).
       blk3(T+1) :- blk10(T).

       % block 11: return
       mut0(T+1, V0) :- aux_b11_x0_0(T, V0), blk11(T).
       aux_b11_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b11_x1_0(T, V0), blk11(T).
       aux_b11_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0) :- aux_b11_x2_0(T, V0), blk11(T).
       aux_b11_x2_0(T, V2) :- mut2(T, V2).
       mut3(T+1, V0) :- aux_b11_x3_0(T, V0), blk11(T).
       aux_b11_x3_0(T, V3) :- mut3(T, V3).
       mut4(T+1, V0) :- aux_b11_x4_0(T, V0), blk11(T).
       aux_b11_x4_0(T, V4) :- mut4(T, V4).
       mut5(T+1, V0) :- aux_b11_x5_0(T, V0), blk11(T).
       aux_b11_x5_0(T, V5) :- mut5(T, V5).
       terminate(T+1) :- blk11(T).

       % results: each location once the program has stopped
       res0(V0) :- mut0(T, V0), terminate(T).
       res1(V0) :- mut1(T, V0), terminate(T).
       res2(V0) :- mut2(T, V0), terminate(T).
       res3(V0) :- mut3(T, V0), terminate(T).
       res4(V0) :- mut4(T, V0), terminate(T).
       res5(V0) :- mut5(T, V0), terminate(T).
  *)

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

  (* The compiled program, 67 rules:

       % initial store and entry block, at step 0
       blk0(0).
       mut0(0, 0).
       mut1(0, 0).

       % block 0, loop entry: i := 0; h := 5
       mut0(T+1, V0) :- aux_b0_x0_0(T, V0), blk0(T).
       aux_b0_x0_0(T, 0).
       mut1(T+1, V0) :- aux_b0_x1_0(T, V0), blk0(T).
       aux_b0_x1_0(T, 5).
       mut2(T+1, V0, V1) :- aux_b0_x2_0(T, V0, V1), blk0(T).
       aux_b0_x2_0(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b0_x3_0(T, V0, V1), blk0(T).
       aux_b0_x3_0(T, n, sq) :- mut3(T, n, sq).
       blk1(T+1) :- blk0(T).

       % block 1, loop test: i <u h
       mut0(T+1, V0) :- aux_b1_x0_0(T, V0), blk1(T).
       aux_b1_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b1_x1_0(T, V0), blk1(T).
       aux_b1_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0, V1) :- aux_b1_x2_0(T, V0, V1), blk1(T).
       aux_b1_x2_0(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b1_x3_0(T, V0, V1), blk1(T).
       aux_b1_x3_0(T, n, sq) :- mut3(T, n, sq).
       cond_b1_0(T, (V0 <u V1)) :- mut0(T, V0), mut1(T, V1).
       blk2(T+1) :- blk1(T), cond_b1_0(T, true).
       blk4(T+1) :- blk1(T), cond_b1_0(T, false).

       % block 2, loop body: squares := insert {n: i, sq: i * i} into squares
       mut0(T+1, V0) :- aux_b2_x0_0(T, V0), blk2(T).
       aux_b2_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b2_x1_0(T, V0), blk2(T).
       aux_b2_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0, V1) :- aux_b2_x2_0(T, V0, V1), blk2(T).
       aux_b2_x2_0(T, V0, (V0 * V0)) :- mut0(T, V0), mut0(T, V0), mut0(T, V0).
       aux_b2_x2_0(T, n, sq) :- aux_b2_x2_1(T, n, sq).
       aux_b2_x2_1(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b2_x3_0(T, V0, V1), blk2(T).
       aux_b2_x3_0(T, n, sq) :- mut3(T, n, sq).
       blk3(T+1) :- blk2(T).

       % block 3, loop increment: i := i + 1
       mut0(T+1, V0) :- aux_b3_x0_0(T, V0), blk3(T).
       aux_b3_x0_0(T, (V0 + 1)) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b3_x1_0(T, V0), blk3(T).
       aux_b3_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0, V1) :- aux_b3_x2_0(T, V0, V1), blk3(T).
       aux_b3_x2_0(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b3_x3_0(T, V0, V1), blk3(T).
       aux_b3_x3_0(T, n, sq) :- mut3(T, n, sq).
       blk1(T+1) :- blk3(T).

       % block 4: small := filter r from squares where r.sq <u 10
       mut0(T+1, V0) :- aux_b4_x0_0(T, V0), blk4(T).
       aux_b4_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b4_x1_0(T, V0), blk4(T).
       aux_b4_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0, V1) :- aux_b4_x2_0(T, V0, V1), blk4(T).
       aux_b4_x2_0(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b4_x3_0(T, V0, V1), blk4(T).
       aux_b4_x3_0(T, r.n, r.sq) :- aux_b4_x3_2(T, r.n, r.sq), aux_b4_x3_1(T, (r.sq <u 10)).
       aux_b4_x3_1(T, true).
       aux_b4_x3_2(T, n, sq) :- mut2(T, n, sq).
       blk5(T+1) :- blk4(T).

       % block 5: return
       mut0(T+1, V0) :- aux_b5_x0_0(T, V0), blk5(T).
       aux_b5_x0_0(T, V0) :- mut0(T, V0).
       mut1(T+1, V0) :- aux_b5_x1_0(T, V0), blk5(T).
       aux_b5_x1_0(T, V1) :- mut1(T, V1).
       mut2(T+1, V0, V1) :- aux_b5_x2_0(T, V0, V1), blk5(T).
       aux_b5_x2_0(T, n, sq) :- mut2(T, n, sq).
       mut3(T+1, V0, V1) :- aux_b5_x3_0(T, V0, V1), blk5(T).
       aux_b5_x3_0(T, n, sq) :- mut3(T, n, sq).
       terminate(T+1) :- blk5(T).

       % results: each location once the program has stopped
       res0(V0) :- mut0(T, V0), terminate(T).
       res1(V0) :- mut1(T, V0), terminate(T).
       res2(V0, V1) :- mut2(T, V0, V1), terminate(T).
       res3(V0, V1) :- mut3(T, V0, V1), terminate(T).
  *)
End Examples.
