From imp2lp.withvarSet Require Import SrcLang Intermediate Utils.
From imp2lp Require Import MyTactics Value.
From Stdlib Require Import List String Lia.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface Tactics.case_match Result.

Import ListNotations.

(* Compiler from the CFG source language to the structured Datalog IR.

   Definitions and correctness criteria only; no proofs yet.  The criteria are
   stated as [Prop]-valued definitions so that Rocq type-checks them without
   requiring a proof. *)

Definition mk_clause (R : rel) (args : list expr) : clause :=
  {| clause.rel := R; clause.args := args |}.

Definition mk_rule (concl : clause) (hyps : list clause) : rule :=
  rule.impl [ concl ] hyps.

Definition mk_dblock (asgns : list module) (fl : dflow) : dblock :=
  {| dblock_asgns := asgns; dblock_fl := fl |}.

Definition mk_dprog (init : module) (blks : list dblock) : dprog :=
  {| dprog_init := init; dprog_blks := blks |}.

Local Coercion glob_rel : global_rel >-> Intermediate.rel.

(* ===== Lowering expressions ===== *)

Fixpoint lower_aexpr (e : SrcLang.aexpr) : expr * list clause :=
  match e with
  | ALoc x =>
      (expr.var (mut_var x),
        [ mk_clause (glob_rel (mut_rel x)) [ expr.var (mut_var x) ] ])
  | ABool b => (expr.app (fnB (fn_BLit b)) [], [])
  | AInt z => (expr.app (fnZ (fn_ZLit z)) [], [])
  | AString s => (expr.app (fnS (fn_SLit s)) [], [])
  | ANot a =>
      let '(a', hyps) := lower_aexpr a in
      (expr.app (fnB fn_Not) [a'], hyps)
  | AAnd a1 a2 =>
      let '(a1', hyps1) := lower_aexpr a1 in
      let '(a2', hyps2) := lower_aexpr a2 in
      (expr.app (fnB fn_And) [a1'; a2'], hyps1 ++ hyps2)
  | APlus a1 a2 =>
      let '(a1', hyps1) := lower_aexpr a1 in
      let '(a2', hyps2) := lower_aexpr a2 in
      (expr.app (fnZ fn_Plus) [a1'; a2'], hyps1 ++ hyps2)
  | AStringConcat a1 a2 =>
      let '(a1', hyps1) := lower_aexpr a1 in
      let '(a2', hyps2) := lower_aexpr a2 in
      (expr.app (fnS fn_StringConcat) [a1'; a2'], hyps1 ++ hyps2)
  | AStringLength a =>
      let '(a', hyps) := lower_aexpr a in
      (expr.app (fnZ fn_StringLength) [a'], hyps)
  | AAccess x attr => (expr.var (access_var x attr), [])
  end.

Definition lower_rexpr (r : rexpr) : list expr * list clause :=
  match r with
    RRecord el =>
      (List.map (fun '(_, a) => fst (lower_aexpr a)) (record_sort el),
        List.concat (List.map (fun '(_, a) => snd (lower_aexpr a)) (record_sort el)))
  end.

(* Equality is monomorphic: the compiler picks the function from the operand type *)
Definition eq_fn (t : type) : fn :=
  match t with
  | TBool => fnB fn_EqB
  | TString => fnB fn_EqS
  | _ => fnB fn_EqZ
  end.

Section WithMap.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {tenv : map.map String.string type} {tenv_ok : map.ok tenv}.
  Context {venv : map.map String.string Value.value} {venv_ok : map.ok venv}.

  Section WithGSig.
    Context (g_sig : list type).

    Definition compute_type_of_aexpr (Genv : tenv) (a : SrcLang.aexpr) : type :=
      match a with
      | ALoc x => match nth_error g_sig x with
                  | Some t => t
                  | _ => TInt (* unreachable for well-typed expressions *)
                  end
      | ABool _ | ANot _ | AAnd _ _ => TBool
      | AInt _ | APlus _ _ | AStringLength _ => TInt
      | AString _ | AStringConcat _ _ => TString
      | AAccess x attr =>
          match map.get Genv x with
          | Some (TRecord l) =>
              match access_record l attr with
              | Success t => t
              | _ => TInt
              end
          | _ => TInt
          end
      end.

    Definition compute_type_of_rexpr (Genv : tenv) (r : SrcLang.rexpr) : type :=
      match r with
      | RRecord el =>
          TRecord (map (fun '(attr, a) => (attr, compute_type_of_aexpr Genv a)) (record_sort el))
      end.

    Fixpoint compute_type_of_expr (e : SrcLang.expr) : type :=
      match e with
      | EAtom a => compute_type_of_aexpr map.empty a
      | ELoc x => match nth_error g_sig x with
                  | Some t => t
                  | _ => TInt
                  end
      | EEmptySet tl => TSet (TRecord tl)
      | ESetInsert r e => compute_type_of_expr e
      | EFilter e _ _ => compute_type_of_expr e
      | EJoin e1 e2 x1 x2 _ r =>
          match compute_type_of_expr e1, compute_type_of_expr e2 with
          | TSet t1, TSet t2 =>
              TSet (compute_type_of_rexpr (map.put (map.put map.empty x1 t1) x2 t2) r)
          | _, _ => TInt
          end
      | EProj e x r =>
          match compute_type_of_expr e with
          | TSet t => TSet (compute_type_of_rexpr (map.put map.empty x t) r)
          | _ => TInt
          end
      end.

    (* Predicates are lowered against the type of their operands *)
    Definition lower_pexpr (Genv : tenv) (p : pexpr) : expr * list clause :=
      match p with
      | PLt a1 a2 =>
          let '(a1', hyps1) := lower_aexpr a1 in
          let '(a2', hyps2) := lower_aexpr a2 in
          (expr.app (fnB fn_LtZ) [a1'; a2'], hyps1 ++ hyps2)
      | PEq a1 a2 =>
          let '(a1', hyps1) := lower_aexpr a1 in
          let '(a2', hyps2) := lower_aexpr a2 in
          (expr.app (eq_fn (compute_type_of_aexpr Genv a1)) [a1'; a2'], hyps1 ++ hyps2)
      end.

    Fixpoint args_of_type (t : type) : list string :=
      match t with
      | TInt | TBool | TString => [""%string]
      | TRecord l => map fst l
      | TSet t => args_of_type t
      end.

    (* [lower_expr' out e] gives [e]'s rules, with its result in relation
       [aux_rel out], and the first unused relation number. *)
    Fixpoint lower_expr' (Genv : tenv) (out : nat) (e : SrcLang.expr) : (list rule * nat) :=
      match e with
      | EAtom a =>
          let '(a', hyps) := lower_aexpr a in
          ([ mk_rule (mk_clause (aux_rel out) [a']) hyps ], S out)
      | ELoc x =>
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (attr_var attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) args)
               [ mk_clause (glob_rel (mut_rel x)) args ] ], S out)
      | EEmptySet tl => ([], S out)
      | ESetInsert r e =>
          let '(r', hyps) := lower_rexpr r in
          let '(rls, out') := lower_expr' Genv (S out) e in
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (attr_var attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) r') hyps;
             mk_rule (mk_clause (aux_rel out) args)
               [ mk_clause (aux_rel (S out)) args ] ] ++ rls,
            out')
      | EFilter e x ps =>
          let true_out := S out in
          let e_out := S (S out) in
          let '(rls, out') := lower_expr' Genv e_out e in
          let Genv' := map.put Genv x (compute_type_of_expr e) in
          let ps' := map (lower_pexpr Genv') ps in
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (access_var x attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) args)
               ([ mk_clause (aux_rel e_out) args ] ++
                  flat_map (fun '(p', hyps) => [ mk_clause (aux_rel true_out) [p'] ] ++ hyps) ps');
             mk_rule (mk_clause (aux_rel true_out) [expr.app (fnB (fn_BLit true)) []]) [] ] ++ rls,
            out')
      | EJoin e1 e2 x1 x2 ps r =>
          let true_out := S out in
          let e1_out := S (S out) in
          let '(rls1, out1') := lower_expr' Genv e1_out e1 in
          let e2_out := S out1' in
          let '(rls2, out2') := lower_expr' Genv e2_out e2 in
          let Genv' := map.put (map.put Genv x1 (compute_type_of_expr e1)) x2 (compute_type_of_expr e2) in
          let ps' := map (lower_pexpr Genv') ps in
          let '(r', hyps) := lower_rexpr r in
          let attrs1 := args_of_type (compute_type_of_expr e1) in
          let args1 := map (fun attr => expr.var (access_var x1 attr)) attrs1 in
          let attrs2 := args_of_type (compute_type_of_expr e2) in
          let args2 := map (fun attr => expr.var (access_var x2 attr)) attrs2 in
          ([ mk_rule (mk_clause (aux_rel out) r')
               ([ mk_clause (aux_rel e1_out) args1;
                  mk_clause (aux_rel e2_out) args2 ] ++
                  flat_map (fun '(p', hyps) => [ mk_clause (aux_rel true_out) [p'] ] ++ hyps) ps');
             mk_rule (mk_clause (aux_rel true_out) [expr.app (fnB (fn_BLit true)) []]) [] ] ++
             rls1 ++ rls2,
            out2')
      | EProj e x r =>
          let e_out := S out in
          let '(rls, out') := lower_expr' Genv e_out e in
          let '(r', hyps) := lower_rexpr r in
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (access_var x attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) r')
               ([ mk_clause (aux_rel e_out) args ] ++ hyps) ] ++ rls,
            out')
      end.

    Definition lower_expr (e : SrcLang.expr) : module :=
      mk_module (fst (lower_expr' map.empty 0 e)).

    (* The arity of each auxiliary relation of the module compiled from [e],
       mirroring how [lower_expr'] allocates relation numbers.  Index [n1] is
       the module's result relation. *)
    Fixpoint aux_arity (Genv : tenv) (n1 : nat) (e : SrcLang.expr) (a : nat) : nat :=
      let width := List.length (args_of_type (compute_type_of_expr e)) in
      match e with
      | EAtom _ | ELoc _ | EEmptySet _ => if Nat.eqb a n1 then width else 0
      | ESetInsert _ e' =>
          if Nat.eqb a n1 then width else aux_arity Genv (S n1) e' a
      | EFilter e' _ _ =>
          if Nat.eqb a n1 then width
          else if Nat.eqb a (S n1) then 1
               else aux_arity Genv (S (S n1)) e' a
      | EJoin e1 e2 _ _ _ _ =>
          if Nat.eqb a n1 then width
          else if Nat.eqb a (S n1) then 1
               else if Nat.ltb a (snd (lower_expr' Genv (S (S n1)) e1))
                    then aux_arity Genv (S (S n1)) e1 a
                    else aux_arity Genv (S (snd (lower_expr' Genv (S (S n1)) e1))) e2 a
      | EProj e' _ _ =>
          if Nat.eqb a n1 then width else aux_arity Genv (S n1) e' a
      end.

    (* ===== Lowering the rest ===== *)

    Definition lower_flow (fl : flow) : dflow :=
      match fl with
      | FGoto n => DFGoto n
      | FIf p n1 n2 => DFIf (lower_expr p) n1 n2
      | FRet => DFRet
      end.

    Definition lower_block (blk : block) : dblock :=
      match blk with
        Blk asgns fl => mk_dblock (map lower_expr asgns) (lower_flow fl)
      end.

    Definition lower_atomic_value_reified (v : Value.value) : list expr :=
      match v with
      | VInt n => [ expr.app (fnZ (fn_ZLit n)) [] ]
      | VBool b => [ expr.app (fnB (fn_BLit b)) [] ]
      | VString s => [ expr.app (fnS (fn_SLit s)) [] ]
      | _ => []
      end.

    Fixpoint lower_value_reified (v : Value.value) : list (list expr) :=
      match v with
      | VInt _ | VBool _ | VString _ => [ lower_atomic_value_reified v ]
      | VRecord l => [ flat_map lower_atomic_value_reified (map snd l) ]
      | VList l | VSet l => flat_map lower_value_reified l
      end.

    Definition lower_init_str : list Value.value -> list rule :=
      apply_with_idx
        (fun x v =>
           map (fun vs' => mk_rule (mk_clause (mut_rel x) vs') []) (lower_value_reified v)).

    Definition lower_init_ptr (n : option nat) : rule :=
      match n with
      | Some n => mk_rule (mk_clause (blk_rel n) []) []
      | None => mk_rule (mk_clause terminate_rel []) []
      end.

    Definition lower_cfg (g : cfg) : dprog :=
      mk_dprog
        (mk_module (lower_init_ptr g.(str_ptr).(ptr) :: lower_init_str g.(str_ptr).(str)))
        (List.map lower_block g.(sig_blks).(blks)).
  End WithGSig.

  (* ===== How source states appear as Datalog facts ===== *)

  Definition lower_atomic_value (v : Value.value) : list dvalue :=
    match v with
    | VBool b => [ DVBool b ]
    | VInt n => [ DVInt n ]
    | VString s => [ DVString s ]
    | _ => []
    end.

  Fixpoint lower_value (v : Value.value) : list (list dvalue) :=
    match v with
    | VBool _ | VInt _ | VString _ => [ lower_atomic_value v ]
    | VRecord l => [ flat_map lower_atomic_value (map snd l) ]
    | VList l | VSet l => flat_map lower_value l
    end.

  Definition lower_str (str : list Value.value) (f : fact) : Prop :=
    exists x v vs', nth_error str x = Some v /\
                      In vs' (lower_value v) /\
                      f = mk_fact (glob_rel (mut_rel x)) vs'.

  Definition lower_ptr (ptr : option nat) (f : fact) : Prop :=
    match ptr with
    | Some n => f = mk_fact (glob_rel (blk_rel n)) []
    | None => f = mk_fact (glob_rel terminate_rel) []
    end.

  Definition lower_state (g_d : cfg_dynamic) (f : fact) : Prop :=
    lower_str g_d.(str) f \/ lower_ptr g_d.(ptr) f.

  Definition lower_option_state (g_d : option cfg_dynamic) : fact -> Prop :=
    match g_d with
    | Some g_d => lower_state g_d
    | None => fun _ => False
    end.

  Definition db_subset (db1 db2 : fact -> Prop) : Prop :=
    forall f, db1 f -> db2 f.

  (* ===== Arities of lowered values ===== *)

  Lemma lower_atomic_value_reified_length : forall t v,
      is_atomic_type t ->
      type_of_value v t ->
      List.length (lower_atomic_value_reified v) = 1.
  Proof.
    intros t v Hat Hty.
    destruct t; cbn in Hat; try contradiction;
      inversion Hty; subst; reflexivity.
  Qed.

  Lemma lower_value_reified_length : forall t v,
      type_wf t ->
      type_of_value v t ->
      Forall (fun es => List.length es = List.length (args_of_type t))
        (lower_value_reified v).
  Proof.
    intros t v; revert t.
    induction v; intros t Hwf Hty; inversion Hty; subst; cbn;
      try (repeat constructor; reflexivity).
    - (* records *)
      inversion Hwf; subst.
      constructor; [ | constructor ].
      cbn. rewrite length_map.
      lazymatch goal with H: map fst tl = map fst l |- _ => rename H into Hfst end.
      assert (Hlen : List.length tl = List.length l).
      { rewrite <- (length_map fst tl), <- (length_map fst l).
        rewrite Hfst. reflexivity. }
      rewrite Hlen.
      lazymatch goal with H: Forall (fun p => is_atomic_type (snd p)) tl |- _ => revert H end.
      lazymatch goal with H: Forall2 _ tl l |- _ => clear -H; induction H end;
        cbn; intros Hat; auto.
      inversion Hat; subst.
      rewrite length_app.
      erewrite lower_atomic_value_reified_length by eauto.
      rewrite IHForall2 by assumption. reflexivity.
    - (* sets *)
      inversion Hwf; subst.
      rewrite Forall_flat_map.
      rewrite Forall_forall in *.
      intros x Hin. eauto.
  Qed.

  (* ===== The compiler's type computation agrees with the type system ===== *)

  Lemma compute_type_of_aexpr_correct : forall g_sig Genv a t,
      type_of_aexpr g_sig Genv a t ->
      compute_type_of_aexpr g_sig Genv a = t.
  Proof.
    induction 1; cbn; try reflexivity.
    - (* ALoc *) rewrite_l_to_r. reflexivity.
    - (* AAccess *) rewrite_l_to_r. rewrite_l_to_r. reflexivity.
  Qed.

  Lemma compute_type_of_rexpr_correct : forall g_sig Genv r t,
      type_of_rexpr g_sig Genv r t ->
      compute_type_of_rexpr g_sig Genv r = t.
  Proof.
    inversion 1; subst; cbn. f_equal.
    lazymatch goal with
      H: Forall2 (fun ep tp => fst ep = fst tp) _ _ |- _ => revert H
    end.
    lazymatch goal with
      H: Forall2 (fun ep tp => type_of_aexpr _ _ _ _) _ _ |- _ =>
        clear -H; induction H
    end; cbn; intros Hfst; auto.
    inversion Hfst; subst.
    repeat lazymatch goal with p : (_ * _)%type |- _ => destruct p end.
    cbn in *. subst. f_equal.
    - f_equal. apply compute_type_of_aexpr_correct. assumption.
    - auto.
  Qed.

  Lemma compute_type_of_expr_correct : forall g_sig e t,
      type_of_expr g_sig e t ->
      compute_type_of_expr g_sig e = t.
  Proof.
    induction 1; cbn.
    - apply compute_type_of_aexpr_correct. assumption.
    - rewrite_l_to_r. reflexivity.
    - reflexivity.
    - assumption.
    - assumption.
    - rewrite IHtype_of_expr1, IHtype_of_expr2.
      f_equal. apply compute_type_of_rexpr_correct. assumption.
    - rewrite IHtype_of_expr.
      f_equal. apply compute_type_of_rexpr_correct. assumption.
  Qed.

  (* ===== Shape of the generated rules ===== *)

  (* Every generated rule has a single conclusion, on an auxiliary relation
     whose number lies in the range allocated to the expression. *)
  Definition concl_in_range (n1 n2 : nat) (rl : rule) : Prop :=
    match rl with
    | rule.impl [ c ] _ =>
        match c.(clause.rel) with
        | aux_rel a => n1 <= a /\ a < n2
        | glob_rel _ => False
        end
    | _ => False
    end.

  Lemma concl_in_range_weaken : forall n1 n2 n1' n2' rls,
      Forall (concl_in_range n1' n2') rls ->
      n1 <= n1' -> n2' <= n2 ->
      Forall (concl_in_range n1 n2) rls.
  Proof.
    intros n1 n2 n1' n2' rls H H1 H2.
    eapply Forall_impl; [ | exact H ].
    intros rl Hrl. unfold concl_in_range in *.
    destruct rl as [concls hyps | ]; [ | contradiction ].
    destruct concls as [ | c [ | ] ]; try contradiction.
    destruct (clause.rel c); [ contradiction | ].
    intuition lia.
  Qed.

  Lemma lower_expr'_in_lt_out : forall g_sig e Genv n1 rls n2,
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      n1 < n2.
  Proof.
    intros g_sig e; revert g_sig.
    induction e; cbn; intros g_sig Genv n1 rls n2 H;
      repeat (destruct_match_hyp; []); invert_pair; try lia.
    - (* ESetInsert *)
      lazymatch goal with
        E: lower_expr' _ _ (S n1) _ = _ |- _ => apply IHe in E
      end. lia.
    - (* EFilter *)
      lazymatch goal with
        E: lower_expr' _ _ (S (S n1)) _ = _ |- _ => apply IHe in E
      end. lia.
    - (* EJoin *)
      lazymatch goal with
        E: lower_expr' _ _ (S (S n1)) _ = _ |- _ => apply IHe1 in E
      end.
      lazymatch goal with
        E: lower_expr' _ _ (S _) _ = _ |- _ => apply IHe2 in E
      end. lia.
    - (* EProj *)
      lazymatch goal with
        E: lower_expr' _ _ (S n1) _ = _ |- _ => apply IHe in E
      end. lia.
  Qed.

  Lemma lower_expr'_concl_namespace : forall g_sig e Genv n1 rls n2,
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      Forall (concl_in_range n1 n2) rls.
  Proof.
    intros g_sig e; revert g_sig.
    induction e; cbn; intros g_sig Genv n1 rls n2 H;
      repeat (destruct_match_hyp; []); invert_pair.
    - (* EAtom *) constructor; [ cbn; lia | constructor ].
    - (* ELoc *) constructor; [ cbn; lia | constructor ].
    - (* EEmptySet *) constructor.
    - (* ESetInsert *)
      lazymatch goal with E: lower_expr' _ _ (S n1) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      constructor; [ cbn; lia | ].
      constructor; [ cbn; lia | ].
      eapply concl_in_range_weaken; [ eassumption | lia | lia ].
    - (* EFilter *)
      lazymatch goal with E: lower_expr' _ _ (S (S n1)) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      constructor; [ cbn; lia | ].
      constructor; [ cbn; lia | ].
      eapply concl_in_range_weaken; [ eassumption | lia | lia ].
    - (* EJoin *)
      lazymatch goal with E: lower_expr' _ _ (S (S n1)) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt1;
        apply IHe1 in E end.
      lazymatch goal with E: lower_expr' _ _ (S ?m) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt2;
        apply IHe2 in E end.
      constructor; [ cbn; lia | ].
      constructor; [ cbn; lia | ].
      rewrite Forall_app; split;
        eapply concl_in_range_weaken; [ eassumption | lia | lia | eassumption | lia | lia ].
    - (* EProj *)
      lazymatch goal with E: lower_expr' _ _ (S n1) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      constructor; [ cbn; lia | ].
      eapply concl_in_range_weaken; [ eassumption | lia | lia ].
  Qed.

  (* ===== Arity of the generated conclusions ===== *)

  Lemma type_of_aexpr_atomic : forall g_sig Genv a t,
      type_of_aexpr g_sig Genv a t -> is_atomic_type t.
  Proof. induction 1; cbn; auto. Qed.

  Lemma args_of_type_atomic : forall t,
      is_atomic_type t -> List.length (args_of_type t) = 1.
  Proof. destruct t; cbn; intuition idtac. Qed.

  Lemma lower_rexpr_length : forall g_sig Genv r t,
      type_of_rexpr g_sig Genv r t ->
      List.length (fst (lower_rexpr r)) = List.length (args_of_type t).
  Proof.
    inversion 1; subst; cbn.
    rewrite length_map, length_map.
    lazymatch goal with
      H: Forall2 (fun ep tp => fst ep = fst tp) _ _ |- _ =>
        clear -H; induction H
    end; cbn; auto.
  Qed.

  Lemma aux_rel_inj : forall a b : nat,
      @eq Intermediate.rel (aux_rel a) (aux_rel b) -> a = b.
  Proof. intros a b H. injection H. auto. Qed.

  Ltac sub_rule_contra :=
    lazymatch goal with
    | E: lower_expr' _ _ _ _ = (?l, _), Hin: In _ ?l |- _ =>
        apply lower_expr'_concl_namespace in E;
        rewrite Forall_forall in E;
        specialize (E _ Hin); cbn in E;
        lazymatch goal with Hrel: clause.rel _ = aux_rel _ |- _ => rewrite Hrel in E end;
        cbn in E; lia
    end.

  Lemma lower_expr'_out_arity : forall g_sig e Genv n1 rls n2 t c h,
      type_of_expr g_sig e t ->
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      In (rule.impl [ c ] h) rls ->
      c.(clause.rel) = aux_rel n1 ->
      List.length c.(clause.args) = List.length (args_of_type t).
  Proof.
    intros g_sig e Genv n1 rls n2 t c h Hty Hlow Hin Hrel.
    destruct e; cbn in Hlow;
      repeat (destruct_match_hyp; []); invert_pair; inversion Hty; subst.
    - (* EAtom *)
      destruct Hin as [Heq | []]; unfold mk_rule, mk_clause in Heq;
        inversion Heq; subst; cbn.
      erewrite args_of_type_atomic by eauto using type_of_aexpr_atomic.
      reflexivity.
    - (* ELoc *)
      destruct Hin as [Heq | []]; unfold mk_rule, mk_clause in Heq;
        inversion Heq; subst; cbn.
      rewrite length_map.
      lazymatch goal with H: nth_error g_sig _ = Some _ |- _ => rewrite H end.
      reflexivity.
    - (* EEmptySet *) destruct Hin.
    - (* ESetInsert *)
      destruct Hin as [Heq | [Heq | Hin]].
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst; cbn.
        erewrite <- lower_rexpr_length by eauto.
        lazymatch goal with E: lower_rexpr _ = _ |- _ => rewrite E end.
        cbn. reflexivity.
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst; cbn.
        rewrite length_map. erewrite compute_type_of_expr_correct by eauto.
        reflexivity.
      + sub_rule_contra.
    - (* EFilter *)
      destruct Hin as [Heq | [Heq | Hin]].
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst; cbn.
        rewrite length_map. erewrite compute_type_of_expr_correct by eauto.
        reflexivity.
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst.
        cbn in Hrel. apply aux_rel_inj in Hrel. lia.
      + sub_rule_contra.
    - (* EJoin *)
      destruct Hin as [Heq | [Heq | Hin]].
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst; cbn.
        erewrite <- lower_rexpr_length by eauto.
        lazymatch goal with E: lower_rexpr _ = _ |- _ => rewrite E end.
        cbn. reflexivity.
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst.
        cbn in Hrel. apply aux_rel_inj in Hrel. lia.
      + pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt1.
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E0) as Hlt2.
        rewrite in_app_iff in Hin. destruct Hin as [Hin | Hin]; sub_rule_contra.
    - (* EProj *)
      destruct Hin as [Heq | Hin].
      + unfold mk_rule, mk_clause in Heq; inversion Heq; subst; cbn.
        erewrite <- lower_rexpr_length by eauto.
        lazymatch goal with E: lower_rexpr _ = _ |- _ => rewrite E end.
        cbn. reflexivity.
      + sub_rule_contra.
  Qed.

  (* Every module has an arity function: all conclusions on auxiliary relation
     [a] have arity [f a], and the module's result relation [n1] has the arity
     of the expression's type.  This is exactly what the IR's well-formedness
     predicate asks for, and building [f] explicitly avoids needing a separate
     consistency argument. *)
  Definition concl_arity_ok (f : nat -> nat) (rl : rule) : Prop :=
    match rl with
    | rule.impl [ c ] _ =>
        match c.(clause.rel) with
        | aux_rel a => List.length c.(clause.args) = f a
        | glob_rel _ => False
        end
    | _ => False
    end.

  Lemma concl_arity_ok_override : forall f g rls m1 m2,
      (forall a, m1 <= a -> a < m2 -> f a = g a) ->
      Forall (concl_in_range m1 m2) rls ->
      Forall (concl_arity_ok g) rls ->
      Forall (concl_arity_ok f) rls.
  Proof.
    intros f g rls m1 m2 Hfg Hrng Hok.
    rewrite Forall_forall in *.
    intros rl Hin. specialize (Hrng _ Hin). specialize (Hok _ Hin).
    unfold concl_in_range, concl_arity_ok in *.
    destruct rl as [concls hyps | ]; [ | contradiction ].
    destruct concls as [ | c [ | ] ]; try contradiction.
    destruct (clause.rel c); [ contradiction | ].
    rewrite Hok. symmetry. apply Hfg; apply Hrng.
  Qed.

  Lemma aux_arity_out : forall g_sig e Genv n1 t,
      type_of_expr g_sig e t ->
      aux_arity g_sig Genv n1 e n1 = List.length (args_of_type t).
  Proof.
    intros g_sig e Genv n1 t Hty.
    destruct e; cbn [aux_arity]; rewrite PeanoNat.Nat.eqb_refl;
      erewrite compute_type_of_expr_correct by eassumption; reflexivity.
  Qed.

  Lemma lower_expr'_shape : forall g_sig e Genv n1 rls n2 t,
      type_of_expr g_sig e t ->
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      Forall (concl_arity_ok (aux_arity g_sig Genv n1 e)) rls.
  Proof.
    intros g_sig e; revert g_sig.
    induction e; intros g_sig Genv n1 rls n2 t Hty Hlow;
      pose proof Hlow as Hlow0; cbn in Hlow;
      repeat (destruct_match_hyp; []); invert_pair; inversion Hty; subst.
    - (* EAtom *)
      constructor; [ | constructor ].
      cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
      rewrite PeanoNat.Nat.eqb_refl.
      erewrite compute_type_of_expr_correct by eassumption.
      symmetry. apply args_of_type_atomic. eauto using type_of_aexpr_atomic.
    - (* ELoc *)
      constructor; [ | constructor ].
      cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
      rewrite PeanoNat.Nat.eqb_refl, length_map. reflexivity.
    - (* EEmptySet *) constructor.
    - (* ESetInsert *)
      lazymatch goal with E : lower_expr' _ _ _ e = _ |- _ =>
        pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ E) as Hns end.
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite PeanoNat.Nat.eqb_refl.
        erewrite compute_type_of_expr_correct by eassumption.
        cbn [args_of_type].
        erewrite <- lower_rexpr_length by eassumption.
        lazymatch goal with E : lower_rexpr _ = _ |- _ => rewrite E end.
        cbn [fst]. reflexivity. }
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite PeanoNat.Nat.eqb_refl, length_map. reflexivity. }
      eapply concl_arity_ok_override;
        [ | eassumption | eapply IHe; eassumption ].
      intros a Ha1 Ha2. cbn [aux_arity].
      rewrite (proj2 (PeanoNat.Nat.eqb_neq a n1)) by lia. reflexivity.
    - (* EFilter *)
      lazymatch goal with E : lower_expr' _ _ _ e = _ |- _ =>
        pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ E) as Hns end.
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite PeanoNat.Nat.eqb_refl, length_map. reflexivity. }
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite (proj2 (PeanoNat.Nat.eqb_neq (S n1) n1)) by lia.
        rewrite PeanoNat.Nat.eqb_refl. reflexivity. }
      eapply concl_arity_ok_override;
        [ | eassumption | eapply IHe; eassumption ].
      intros a Ha1 Ha2. cbn [aux_arity].
      rewrite (proj2 (PeanoNat.Nat.eqb_neq a n1)) by lia.
      rewrite (proj2 (PeanoNat.Nat.eqb_neq a (S n1))) by lia. reflexivity.
    - (* EJoin *)
      lazymatch goal with E : lower_expr' _ _ _ e1 = _ |- _ =>
        pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ E) as Hns1;
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt1;
        pose proof E as Ee1 end.
      lazymatch goal with E : lower_expr' _ _ _ e2 = _ |- _ =>
        pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ E) as Hns2;
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt2 end.
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite PeanoNat.Nat.eqb_refl.
        erewrite compute_type_of_expr_correct by eassumption.
        cbn [args_of_type].
        erewrite <- lower_rexpr_length by eassumption.
        lazymatch goal with E : lower_rexpr _ = _ |- _ => rewrite E end.
        cbn [fst]. reflexivity. }
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite (proj2 (PeanoNat.Nat.eqb_neq (S n1) n1)) by lia.
        rewrite PeanoNat.Nat.eqb_refl. reflexivity. }
      rewrite Forall_app. split.
      + eapply concl_arity_ok_override;
          [ | eassumption | eapply IHe1; eassumption ].
        intros a Ha1 Ha2. cbn [aux_arity]. rewrite Ee1. cbn [snd].
        rewrite (proj2 (PeanoNat.Nat.eqb_neq a n1)) by lia.
        rewrite (proj2 (PeanoNat.Nat.eqb_neq a (S n1))) by lia.
        rewrite (proj2 (PeanoNat.Nat.ltb_lt a _)) by lia. reflexivity.
      + eapply concl_arity_ok_override;
          [ | eassumption | eapply IHe2; eassumption ].
        intros a Ha1 Ha2. cbn [aux_arity]. rewrite Ee1. cbn [snd].
        rewrite (proj2 (PeanoNat.Nat.eqb_neq a n1)) by lia.
        rewrite (proj2 (PeanoNat.Nat.eqb_neq a (S n1))) by lia.
        rewrite (proj2 (PeanoNat.Nat.ltb_ge a _)) by lia. reflexivity.
    - (* EProj *)
      lazymatch goal with E : lower_expr' _ _ _ e = _ |- _ =>
        pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ E) as Hns end.
      apply Forall_cons.
      { cbn [concl_arity_ok mk_rule mk_clause clause.rel clause.args length aux_arity].
        rewrite PeanoNat.Nat.eqb_refl.
        erewrite compute_type_of_expr_correct by eassumption.
        cbn [args_of_type].
        erewrite <- lower_rexpr_length by eassumption.
        lazymatch goal with E : lower_rexpr _ = _ |- _ => rewrite E end.
        cbn [fst]. reflexivity. }
      eapply concl_arity_ok_override;
        [ | eassumption | eapply IHe; eassumption ].
      intros a Ha1 Ha2. cbn [aux_arity].
      rewrite (proj2 (PeanoNat.Nat.eqb_neq a n1)) by lia. reflexivity.
  Qed.

  Lemma concl_arity_ok_inv : forall f c h a,
      concl_arity_ok f (rule.impl [ c ] h) ->
      c.(clause.rel) = aux_rel a ->
      List.length c.(clause.args) = f a.
  Proof.
    intros f c h a H Hrel. unfold concl_arity_ok in H.
    rewrite Hrel in H. exact H.
  Qed.

  (* ===== Correctness criteria =====

     At step [ts], the facts derived by the compiled IR program are exactly the
     lowered source state: completeness is "lowered state is derived", soundness
     is "everything derived is lowered state". *)

  Lemma lower_cfg_complete :
    forall (ts : nat) (g : cfg) (g_d : cfg_dynamic),
      cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d ->
      well_typed_cfg g ->
      forall f, lower_state g_d f ->
                dprog_impl (lower_cfg g.(sig_blks).(sig) g) ts f.
  Admitted.

  Lemma lower_cfg_sound :
    forall (g : cfg) (ts : nat),
      well_typed_cfg g ->
      db_subset
        (dprog_impl (lower_cfg g.(sig_blks).(sig) g) ts)
        (lower_option_state (cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts)).
  Admitted.
End WithMap.
