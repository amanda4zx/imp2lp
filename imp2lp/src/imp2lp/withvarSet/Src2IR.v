From imp2lp.withvarSet Require Import Expr SrcLang Intermediate Utils.
From imp2lp Require Import MyTactics Value.
From Stdlib Require Import List String ZArith Lia Zmod.
From Datalog Require Import Pftree Datalog.
From coqutil Require Import Map.Interface Tactics.case_match Result.

Import ListNotations.

(* Compiler from the CFG source language to the structured Datalog IR.

   The correctness criteria are stated as [Prop]-valued definitions, so that
   Rocq type-checks them before anything is proved about them; [lower_cfg_sound]
   and [lower_cfg_complete], at the end of this file, are the proofs. *)

Section WithWidth.
  Context {W : Width}.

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

(* Equality is monomorphic: the compiler picks the function from the operand type *)
Definition eq_fn (t : type) : fn :=
  match t with
  | TBool => fnB fn_EqB
  | TString => fnB fn_EqS
  | TWord => fnB fn_EqW
  | _ => fnB fn_EqZ
  end.

Section WithMap.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
  Context {tenv : map.map String.string type} {tenv_ok : map.ok tenv}.
  Context {venv : map.map String.string Value.value} {venv_ok : map.ok venv}.

  Section WithGSig.
    Context (g_sig : list type).

    Definition compute_type_of_aexpr (Genv : tenv) (a : Expr.aexpr) : type :=
      match a with
      | ALoc x => match nth_error g_sig x with
                  | Some t => t
                  | _ => TInt (* unreachable for well-typed expressions *)
                  end
      | ABool _ | ANot _ | AAnd _ _ | ALt _ _ | AWLtu _ _ | AEq _ _ => TBool
      | AInt _ | APlus _ _ | AStringLength _ => TInt
      | AWord _ | AWAdd _ _ | AWSub _ _ | AWMul _ _
      | AWAnd _ _ | AWOr _ _ | AWXor _ _ => TWord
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

    Definition compute_type_of_rexpr (Genv : tenv) (r : Expr.rexpr) : type :=
      match r with
      | RRecord el =>
          TRecord (map (fun '(attr, a) => (attr, compute_type_of_aexpr Genv a)) (record_sort el))
      end.

    Definition compute_elem_type (t : type) : type :=
      match t with
      | TSet t' => t'
      | _ => TInt
      end.

    Fixpoint compute_type_of_expr (e : Expr.expr) : type :=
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
          let t1 := compute_elem_type (compute_type_of_expr e1) in
          let t2 := compute_elem_type (compute_type_of_expr e2) in
          TSet (compute_type_of_rexpr (map.put (map.put map.empty x1 t1) x2 t2) r)
      | EProj e x r =>
          let t := compute_elem_type (compute_type_of_expr e) in
          TSet (compute_type_of_rexpr (map.put map.empty x t) r)
      end.

    Fixpoint lower_aexpr (Genv : tenv) (e : Expr.aexpr) : expr * list clause :=
      match e with
      | ALoc x =>
          (expr.var (mut_var x),
            [ mk_clause (glob_rel (mut_rel x)) [ expr.var (mut_var x) ] ])
      | ABool b => (expr.app (fnB (fn_BLit b)) [], [])
      | AInt z => (expr.app (fnZ (fn_ZLit z)) [], [])
      | AWord z => (expr.app (fnW (fn_WLit (Zmod.of_Z _ z))) [], [])
      | AString s => (expr.app (fnS (fn_SLit s)) [], [])
      | ANot a =>
          let '(a', hyps) := lower_aexpr Genv a in
          (expr.app (fnB fn_Not) [a'], hyps)
      | AAnd a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnB fn_And) [a1'; a2'], hyps1 ++ hyps2)
      | APlus a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnZ fn_Plus) [a1'; a2'], hyps1 ++ hyps2)
      | AWAdd a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WAdd) [a1'; a2'], hyps1 ++ hyps2)
      | AWSub a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WSub) [a1'; a2'], hyps1 ++ hyps2)
      | AWMul a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WMul) [a1'; a2'], hyps1 ++ hyps2)
      | AWAnd a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WAnd) [a1'; a2'], hyps1 ++ hyps2)
      | AWOr a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WOr) [a1'; a2'], hyps1 ++ hyps2)
      | AWXor a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnW fn_WXor) [a1'; a2'], hyps1 ++ hyps2)
      | AStringConcat a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnS fn_StringConcat) [a1'; a2'], hyps1 ++ hyps2)
      | AStringLength a =>
          let '(a', hyps) := lower_aexpr Genv a in
          (expr.app (fnZ fn_StringLength) [a'], hyps)
      | ALt a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnB fn_LtZ) [a1'; a2'], hyps1 ++ hyps2)
      | AWLtu a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (fnB fn_LtW) [a1'; a2'], hyps1 ++ hyps2)
      (* Equality is lowered against the type of its operands *)
      | AEq a1 a2 =>
          let '(a1', hyps1) := lower_aexpr Genv a1 in
          let '(a2', hyps2) := lower_aexpr Genv a2 in
          (expr.app (eq_fn (compute_type_of_aexpr Genv a1)) [a1'; a2'], hyps1 ++ hyps2)
      | AAccess x attr => (expr.var (access_var x attr), [])
      end.

    Definition lower_rexpr (Genv : tenv) (r : rexpr) : list expr * list clause :=
      match r with
        RRecord el =>
          (List.map (fun '(_, a) => fst (lower_aexpr Genv a)) (record_sort el),
            List.concat (List.map (fun '(_, a) => snd (lower_aexpr Genv a)) (record_sort el)))
      end.

    Fixpoint args_of_type (t : type) : list string :=
      match t with
      | TInt | TWord | TBool | TString => [""%string]
      | TRecord l => map fst l
      | TSet t => args_of_type t
      end.

    (* [lower_expr' out e] gives [e]'s rules, with its result in relation
       [aux_rel out], and the first unused relation number. *)
    Fixpoint lower_expr' (Genv : tenv) (out : nat) (e : Expr.expr) : (list rule * nat) :=
      match e with
      | EAtom a =>
          let '(a', hyps) := lower_aexpr Genv a in
          ([ mk_rule (mk_clause (aux_rel out) [a']) hyps ], S out)
      | ELoc x =>
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (attr_var attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) args)
               [ mk_clause (glob_rel (mut_rel x)) args ] ], S out)
      | EEmptySet tl => ([], S out)
      | ESetInsert r e =>
          let '(r', hyps) := lower_rexpr Genv r in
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
          let t_e := compute_type_of_expr e in
          let Genv' := map.put Genv x (compute_elem_type t_e) in
          let ps' := map (lower_aexpr Genv') ps in
          let attrs := args_of_type t_e in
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
          let t_e1 := compute_type_of_expr e1 in
          let t_e2 := compute_type_of_expr e2 in
          let Genv' := map.put (map.put Genv x1 (compute_elem_type t_e1)) x2 (compute_elem_type t_e2) in
          let ps' := map (lower_aexpr Genv') ps in
          let '(r', hyps) := lower_rexpr Genv' r in
          let attrs1 := args_of_type t_e1 in
          let args1 := map (fun attr => expr.var (access_var x1 attr)) attrs1 in
          let attrs2 := args_of_type t_e2 in
          let args2 := map (fun attr => expr.var (access_var x2 attr)) attrs2 in
          ([ mk_rule (mk_clause (aux_rel out) r')
               ([ mk_clause (aux_rel e1_out) args1;
                  mk_clause (aux_rel e2_out) args2 ] ++
                  flat_map (fun '(p', hyps) => [ mk_clause (aux_rel true_out) [p'] ] ++ hyps) ps' ++
                  hyps);
             mk_rule (mk_clause (aux_rel true_out) [expr.app (fnB (fn_BLit true)) []]) [] ] ++
             rls1 ++ rls2,
            out2')
      | EProj e x r =>
          let e_out := S out in
          let '(rls, out') := lower_expr' Genv e_out e in
          let '(r', hyps) := lower_rexpr (map.put Genv x (compute_elem_type (compute_type_of_expr e))) r in
          let attrs := args_of_type (compute_type_of_expr e) in
          let args := map (fun attr => expr.var (access_var x attr)) attrs in
          ([ mk_rule (mk_clause (aux_rel out) r')
               ([ mk_clause (aux_rel e_out) args ] ++ hyps) ] ++ rls,
            out')
      end.

    Definition lower_expr (e : Expr.expr) : module :=
      mk_module (fst (lower_expr' map.empty 0 e)).

    (* The arity of each auxiliary relation of the module compiled from [e],
       mirroring how [lower_expr'] allocates relation numbers.  Index [n1] is
       the module's result relation. *)
    Fixpoint aux_arity (Genv : tenv) (n1 : nat) (e : Expr.expr) (a : nat) : nat :=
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
      | VWord w => [ expr.app (fnW (fn_WLit w)) [] ]
      | VBool b => [ expr.app (fnB (fn_BLit b)) [] ]
      | VString s => [ expr.app (fnS (fn_SLit s)) [] ]
      | _ => []
      end.

    Fixpoint lower_value_reified (v : Value.value) : list (list expr) :=
      match v with
      | VInt _ | VWord _ | VBool _ | VString _ => [ lower_atomic_value_reified v ]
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
    | VWord w => [ DVWord w ]
    | VString s => [ DVString s ]
    | _ => []
    end.

  Fixpoint lower_value (v : Value.value) : list (list dvalue) :=
    match v with
    | VBool _ | VInt _ | VWord _ | VString _ => [ lower_atomic_value v ]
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

  Lemma lower_rexpr_length : forall g_sig Genv Genv' r t,
      type_of_rexpr g_sig Genv r t ->
      List.length (fst (lower_rexpr g_sig Genv' r)) = List.length (args_of_type t).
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
        lazymatch goal with E: lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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
        lazymatch goal with E: lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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
        lazymatch goal with E: lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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
        lazymatch goal with E : lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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
        lazymatch goal with E : lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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
        lazymatch goal with E : lower_rexpr _ _ _ = _ |- _ => rewrite E end.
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

  (* ===== Reified values interpret to the values they lower ===== *)

  Lemma Forall2_interp_det_aux : forall (ctx : context) es,
      Forall (fun e => forall v1 v2, expr.interp ctx e v1 ->
                            expr.interp ctx e v2 -> v1 = v2) es ->
      forall vs ws,
        Forall2 (expr.interp ctx) es vs ->
        Forall2 (expr.interp ctx) es ws ->
        vs = ws.
  Proof.
    induction 1; intros vs ws Hv Hw;
      inversion Hv; inversion Hw; subst; [ reflexivity | ].
    f_equal; eauto.
  Qed.

  Lemma interp_expr_det : forall (ctx : context) e v1 v2,
      expr.interp ctx e v1 -> expr.interp ctx e v2 -> v1 = v2.
  Proof.
    intros ctx e. induction e using expr.expr_ind; intros v1 v2 H1 H2.
    - inversion H1; inversion H2; subst. congruence.
    - assert (Hdet : forall l1 l2,
                 Forall2 (expr.interp ctx) args l1 ->
                 Forall2 (expr.interp ctx) args l2 -> l1 = l2)
        by (intros; eapply Forall2_interp_det_aux; eassumption).
      inversion H1; subst; inversion H2; subst.
      lazymatch goal with
      | Hf1 : interp_fun ?f ?l1 = Some v1, Hf2 : interp_fun ?f ?l2 = Some v2 |- _ =>
          lazymatch goal with
          | Ha : Forall2 (expr.interp ctx) args l1,
              Hb : Forall2 (expr.interp ctx) args l2 |- _ =>
              specialize (Hdet _ _ Ha Hb); subst l1; congruence
          end
      end.
  Qed.

  Lemma Forall2_interp_det : forall (ctx : context) es vs ws,
      Forall2 (expr.interp ctx) es vs ->
      Forall2 (expr.interp ctx) es ws ->
      vs = ws.
  Proof.
    intros ctx es vs ws H. revert ws.
    induction H; intros ws Hw; inversion Hw; subst; [ reflexivity | ].
    f_equal; eauto using interp_expr_det.
  Qed.

  Lemma interp_atomic_reified : forall (ctx : context) v,
      Forall2 (expr.interp ctx) (lower_atomic_value_reified v) (lower_atomic_value v).
  Proof.
    destruct v; cbn;
      try (constructor; [ econstructor; [ constructor | reflexivity ] | constructor ]);
      constructor.
  Qed.

  Lemma interp_record_reified : forall (ctx : context) l,
      Forall2 (expr.interp ctx) (flat_map lower_atomic_value_reified l)
        (flat_map lower_atomic_value l).
  Proof.
    induction l as [ | v l IH ]; cbn; [ constructor | ].
    apply Forall2_app; [ apply interp_atomic_reified | exact IH ].
  Qed.

  Lemma interp_dexpr_reified_complete : forall (ctx : context) v,
      Forall (fun vs' => exists es', In es' (lower_value_reified v) /\
                             Forall2 (expr.interp ctx) es' vs')
        (lower_value v).
  Proof.
    intros ctx v. induction v using Value.value_ind;
      cbn [lower_value lower_value_reified].
    1-4: constructor; [ | constructor ];
      eexists; split; [ left; reflexivity | apply interp_atomic_reified ].
    2: { constructor; [ | constructor ].
         eexists; split; [ left; reflexivity | apply interp_record_reified ]. }
    all: rewrite Forall_forall; intros vs' Hin; rewrite in_flat_map in Hin;
      destruct Hin as [v0 [Hv0 Hvs']];
      rewrite Forall_forall in H; specialize (H _ Hv0);
      rewrite Forall_forall in H; specialize (H _ Hvs');
      destruct H as [es' [Hes' Hint]];
      exists es'; split; [ rewrite in_flat_map; eauto | exact Hint ].
  Qed.

  Lemma interp_dexpr_reified_sound : forall (ctx : context) v es' vs,
      In es' (lower_value_reified v) ->
      Forall2 (expr.interp ctx) es' vs ->
      In vs (lower_value v).
  Proof.
    intros ctx v. induction v using Value.value_ind;
      cbn [lower_value lower_value_reified]; intros es' vs Hes' Hint.
    1-4: destruct Hes' as [ <- | [] ];
      rewrite (Forall2_interp_det _ _ _ _ Hint (interp_atomic_reified ctx _));
      left; reflexivity.
    2: { destruct Hes' as [ <- | [] ].
         rewrite (Forall2_interp_det _ _ _ _ Hint
                    (interp_record_reified ctx (map snd l))).
         left. reflexivity. }
    all: rewrite in_flat_map in Hes'; destruct Hes' as [v0 [Hv0 Hes']];
      rewrite Forall_forall in H; specialize (H _ Hv0);
      rewrite in_flat_map; exists v0; split; [ assumption | eauto ].
  Qed.

  (* A lowered value has one column per attribute of its type *)
  Lemma lower_value_length : forall t v vs,
      type_wf t -> type_of_value v t -> In vs (lower_value v) ->
      List.length vs = List.length (args_of_type t).
  Proof.
    intros t v vs Hwf Hty Hin.
    pose proof (interp_dexpr_reified_complete (map.empty : context) v) as Hre.
    rewrite Forall_forall in Hre. specialize (Hre _ Hin).
    destruct Hre as [es [Hes Hint]].
    pose proof (lower_value_reified_length _ _ Hwf Hty) as Hlen.
    rewrite Forall_forall in Hlen. specialize (Hlen _ Hes).
    apply Forall2_length in Hint. rewrite <- Hint. exact Hlen.
  Qed.

  (* ===== The initial module ===== *)

  Lemma lower_init_str_complete : forall (rls : list rule) (db : fact -> Prop) str x v vs',
      incl (lower_init_str str) rls ->
      nth_error str x = Some v ->
      In vs' (lower_value v) ->
      program.interp (mk_module rls) db (mk_fact (glob_rel (mut_rel x)) vs').
  Proof.
    intros rls db str x v vs' Hincl Hnth Hin.
    pose proof (interp_dexpr_reified_complete (map.empty : context) v) as Hre.
    rewrite Forall_forall in Hre. specialize (Hre _ Hin).
    destruct Hre as [es' [Hes' Hint]].
    eapply pftree.step with (l := map fact.normal []).
    - apply program.rule_step. cbn [mk_module program.rules].
      rewrite Exists_exists.
      exists (mk_rule (mk_clause (glob_rel (mut_rel x)) es') []).
      split.
      + apply Hincl. unfold lower_init_str.
        eapply In_apply_with_idx_intro; [ exact Hnth | ].
        exact (in_map (fun es => mk_rule (mk_clause (mut_rel x) es) [])
                 _ _ Hes').
      + apply rule.interp_impl with (ctx := map.empty).
        * apply Exists_cons_hd. unfold clause.interp.
          cbn [mk_rule mk_clause clause.rel clause.args mk_fact
                 normal_fact.rel normal_fact.args].
          split; [ reflexivity | exact Hint ].
        * constructor.
    - constructor.
  Qed.

  Lemma lower_init_ptr_complete : forall (rls : list rule) (db : fact -> Prop) ptr f,
      In (lower_init_ptr ptr) rls ->
      lower_ptr ptr f ->
      program.interp (mk_module rls) db f.
  Proof.
    intros rls db ptr f Hin Hlow.
    assert (Hf : exists r, f = mk_fact (glob_rel r) [] /\
                        lower_init_ptr ptr = mk_rule (mk_clause r []) []).
    { destruct ptr as [n | ]; cbn [lower_init_ptr lower_ptr] in *; subst f; eauto. }
    destruct Hf as [r [-> Hrl]]. rewrite Hrl in Hin.
    eapply pftree.step with (l := map fact.normal []).
    - apply program.rule_step. cbn [mk_module program.rules].
      rewrite Exists_exists. exists (mk_rule (mk_clause r []) []).
      split; [ exact Hin | ].
      apply rule.interp_impl with (ctx := map.empty).
      + apply Exists_cons_hd. unfold clause.interp.
        cbn [mk_rule mk_clause clause.rel clause.args mk_fact
               normal_fact.rel normal_fact.args].
        split; [ reflexivity | constructor ].
      + constructor.
    - constructor.
  Qed.

  Lemma lower_init_complete : forall (db : fact -> Prop) g_d f,
      lower_state g_d f ->
      program.interp
        (mk_module (lower_init_ptr g_d.(ptr) :: lower_init_str g_d.(str))) db f.
  Proof.
    intros db g_d f [Hstr | Hptr].
    - destruct Hstr as [x [v [vs' [Hnth [Hin ->]]]]].
      eapply lower_init_str_complete; try eassumption.
      apply incl_tl, incl_refl.
    - eapply lower_init_ptr_complete; [ left; reflexivity | exact Hptr ].
  Qed.

  Lemma mk_rule_interp_inv : forall c hyps nf l,
      rule.interp (mk_rule c hyps) nf l ->
      exists ctx fs,
        clause.interp ctx c nf /\
          Forall2 (clause.interp ctx) hyps fs /\
          l = map fact.normal fs.
  Proof.
    intros c hyps nf l H. unfold mk_rule in H. inversion H; subst.
    lazymatch goal with He : Exists _ [ c ] |- _ => inversion He; subst end;
      [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
    eauto.
  Qed.

  Lemma lower_init_sound : forall g_d f,
      program.interp
        (mk_module (lower_init_ptr g_d.(ptr) :: lower_init_str g_d.(str)))
        (fun _ => False) f ->
      lower_state g_d f.
  Proof.
    intros g_d f Hd. destruct g_d as [str0 ptr0]. cbn [str ptr] in *.
    unfold lower_state. cbn [str ptr].
    apply pftree.invert in Hd. destruct Hd as [ [] | [l [Hstep Hall]] ].
    inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst.
    2: { cbn [mk_module program.meta_rules] in Hex. inversion Hex. }
    cbn [mk_module program.rules] in Hex.
    rewrite Exists_exists in Hex. destruct Hex as [rl [Hin Hi]].
    destruct nf as [nfrel nfargs].
    destruct Hin as [ <- | Hin ].
    - (* the program-counter rule *)
      right.
      destruct ptr0 as [n | ]; cbn [lower_init_ptr lower_ptr] in *;
        apply mk_rule_interp_inv in Hi;
        destruct Hi as [ctx [fs [Hc _]]];
        destruct Hc as [Hrel Hargs];
        cbn [mk_clause clause.rel clause.args
               normal_fact.rel normal_fact.args] in Hrel, Hargs;
        subst nfrel; inversion Hargs; subst; reflexivity.
    - (* a store rule *)
      left. unfold lower_init_str in Hin.
      apply In_apply_with_idx in Hin. destruct Hin as [x [v [Hnth Hin]]].
      apply in_map_iff in Hin. destruct Hin as [es' [Heq Hes']]. subst rl.
      apply mk_rule_interp_inv in Hi. destruct Hi as [ctx [fs [Hc _]]].
      destruct Hc as [Hrel Hargs].
      cbn [mk_rule mk_clause clause.rel clause.args
             normal_fact.rel normal_fact.args] in Hrel, Hargs.
      subst nfrel.
      exists x, v, nfargs. split; [ assumption | ]. split.
      + eapply interp_dexpr_reified_sound; eassumption.
      + reflexivity.
  Qed.

  (* ===== Atomic values as single columns ===== *)

  Definition atomic_dvalue (v : Value.value) : dvalue :=
    match v with
    | VInt z => DVInt z
    | VWord w => DVWord w
    | VBool b => DVBool b
    | VString s => DVString s
    | _ => DVNat 0
    end.

  Lemma lower_atomic_value_single_inv : forall v dv,
      lower_atomic_value v = [dv] -> dv = atomic_dvalue v.
  Proof.
    destruct v; cbn; intros dv H; try discriminate; injection H as <-; reflexivity.
  Qed.

  Lemma lower_atomic_value_eq : forall t v,
      is_atomic_type t -> type_of_value v t ->
      lower_atomic_value v = [atomic_dvalue v].
  Proof.
    intros t v Hat Hty.
    destruct t; cbn in Hat; try contradiction; inversion Hty; subst; reflexivity.
  Qed.

  Lemma lower_value_atomic : forall t v,
      is_atomic_type t -> type_of_value v t ->
      lower_value v = [[atomic_dvalue v]].
  Proof.
    intros t v Hat Hty.
    destruct t; cbn in Hat; try contradiction; inversion Hty; subst; reflexivity.
  Qed.

  (* The columns of a record are its fields, one column each *)
  Lemma lower_record_cols :
    forall (tl : list (string * type)) (r : list (string * Value.value)),
      Forall (fun p => is_atomic_type (snd p)) tl ->
      Forall2 (fun tp vp => type_of_value (snd vp) (snd tp)) tl r ->
      flat_map lower_atomic_value (map snd r) = map (fun p => atomic_dvalue (snd p)) r.
  Proof.
    intros tl r Hat H. induction H as [ | tp vp tl' r' Hty Hall IH ]; cbn; [ reflexivity | ].
    inversion Hat; subst.
    erewrite lower_atomic_value_eq by eassumption. cbn. f_equal. auto.
  Qed.

  (* ===== Contexts that mirror the source state ===== *)

  Definition models_str (ctx : context) (g_str : list Value.value) : Prop :=
    forall x v dv,
      nth_error g_str x = Some v ->
      lower_atomic_value v = [dv] ->
      map.get ctx (mut_var x) = Some dv.

  Definition models_env (ctx : context) (env : venv) : Prop :=
    forall x r attr v dv,
      map.get env x = Some (VRecord r) ->
      access_record r attr = Success v ->
      lower_atomic_value v = [dv] ->
      map.get ctx (access_var x attr) = Some dv.

  Fixpoint store_ctx' (i : nat) (g_str : list Value.value) : context :=
    match g_str with
    | [] => map.empty
    | v :: vs => map.put (store_ctx' (S i) vs) (mut_var i) (atomic_dvalue v)
    end.

  Definition store_ctx (g_str : list Value.value) : context := store_ctx' 0 g_str.

  Lemma store_ctx'_get : forall g_str i j v,
      nth_error g_str j = Some v ->
      map.get (store_ctx' i g_str) (mut_var (i + j)) = Some (atomic_dvalue v).
  Proof.
    induction g_str as [ | v0 vs IH ]; intros i j v Hnth;
      [ destruct j; discriminate | ].
    destruct j as [ | j ]; cbn [nth_error store_ctx'] in *.
    - injection Hnth as <-. rewrite PeanoNat.Nat.add_0_r. apply map.get_put_same.
    - rewrite map.get_put_diff by (intros Heq; injection Heq as Heq; lia).
      replace (i + S j) with (S i + j) by lia. apply IH. assumption.
  Qed.

  Lemma store_ctx_models : forall g_str, models_str (store_ctx g_str) g_str.
  Proof.
    intros g_str x v dv Hnth Hlow.
    apply lower_atomic_value_single_inv in Hlow. subst dv.
    apply (store_ctx'_get g_str 0 x v Hnth).
  Qed.

  (* Bind the attributes of one row to datalog variables *)
  Fixpoint vars_ctx (mk : string -> dvar) (ctx : context)
    (r : list (string * Value.value)) : context :=
    match r with
    | [] => ctx
    | (attr, v) :: r' => map.put (vars_ctx mk ctx r') (mk attr) (atomic_dvalue v)
    end.

  Definition row_ctx (ctx : context) (x : string) := vars_ctx (access_var x) ctx.
  Definition attrs_ctx (ctx : context) := vars_ctx attr_var ctx.

  Lemma vars_ctx_get_ne : forall (mk : string -> dvar) r ctx y,
      (forall a, mk a <> y) ->
      map.get (vars_ctx mk ctx r) y = map.get ctx y.
  Proof.
    induction r as [ | [attr v] r IH ]; cbn; intros ctx y Hne; [ reflexivity | ].
    rewrite map.get_put_diff by (specialize (Hne attr); congruence). auto.
  Qed.

  Lemma vars_ctx_get : forall (mk : string -> dvar) r ctx attr v,
      (forall a b, mk a = mk b -> a = b) ->
      access_record r attr = Success v ->
      map.get (vars_ctx mk ctx r) (mk attr) = Some (atomic_dvalue v).
  Proof.
    induction r as [ | [a v0] r IH ]; cbn; intros ctx attr v Hinj H; [ discriminate | ].
    destruct (String.eqb attr a) eqn:E.
    - apply String.eqb_eq in E. subst. injection H as <-. apply map.get_put_same.
    - rewrite map.get_put_diff.
      + auto.
      + intros Heq. apply Hinj in Heq. subst.
        rewrite String.eqb_refl in E. discriminate.
  Qed.

  Lemma vars_interp_put :
    forall (mk : string -> dvar) (ctx : context) (attrs : list string) ws y dv,
      (forall a b, mk a = mk b -> a = b) ->
      ~ In y attrs ->
      Forall2 (expr.interp ctx) (map (fun a => expr.var (mk a)) attrs) ws ->
      Forall2 (expr.interp (map.put ctx (mk y) dv))
        (map (fun a => expr.var (mk a)) attrs) ws.
  Proof.
    induction attrs as [ | a attrs IH ]; cbn; intros ws y dv Hinj Hni H;
      inversion H; subst; [ apply Forall2_nil | ].
    apply Forall2_cons.
    - lazymatch goal with Hi : expr.interp ctx (expr.var (mk a)) _ |- _ =>
        inversion Hi; subst end.
      constructor. rewrite map.get_put_diff.
      + assumption.
      + intros Heq. apply Hinj in Heq. subst. apply Hni. left. reflexivity.
    - apply IH; [ assumption | | assumption ].
      intros Hin. apply Hni. right. assumption.
  Qed.

  Lemma vars_ctx_interp : forall (mk : string -> dvar) r ctx,
      (forall a b, mk a = mk b -> a = b) ->
      NoDup (map fst r) ->
      Forall2 (expr.interp (vars_ctx mk ctx r))
        (map (fun a => expr.var (mk a)) (map fst r))
        (map (fun p => atomic_dvalue (snd p)) r).
  Proof.
    induction r as [ | [attr v] r IH ]; cbn; intros ctx Hinj Hnd;
      [ apply Forall2_nil | ].
    inversion Hnd; subst.
    apply Forall2_cons.
    - constructor. apply map.get_put_same.
    - apply vars_interp_put; [ assumption | assumption | ]. apply IH; assumption.
  Qed.

  Lemma access_var_inj : forall x a b, access_var x a = access_var x b -> a = b.
  Proof. intros x a b H. injection H as H. assumption. Qed.

  Lemma attr_var_inj : forall a b, attr_var a = attr_var b -> a = b.
  Proof. intros a b H. injection H as H. assumption. Qed.

  Lemma row_ctx_models_str : forall (ctx : context) x r g_str,
      models_str ctx g_str -> models_str (row_ctx ctx x r) g_str.
  Proof.
    intros ctx x r g_str H y v dv Hnth Hlow. unfold row_ctx.
    rewrite vars_ctx_get_ne by discriminate. eapply H; eassumption.
  Qed.

  Lemma row_ctx_models_env : forall (ctx : context) x r,
      NoDup (map fst r) ->
      models_env (row_ctx ctx x r) (map.put map.empty x (VRecord r)).
  Proof.
    intros ctx x r Hnd y r0 attr v dv Hget Hacc Hlow.
    destruct (String.eqb y x) eqn:Ey.
    - apply String.eqb_eq in Ey. subst y.
      rewrite map.get_put_same in Hget. injection Hget as <-.
      apply lower_atomic_value_single_inv in Hlow. subst dv.
      unfold row_ctx. apply vars_ctx_get; [ apply access_var_inj | assumption ].
    - rewrite map.get_put_diff in Hget
        by (intros Heq; subst; rewrite String.eqb_refl in Ey; discriminate).
      rewrite map.get_empty in Hget. discriminate.
  Qed.

  (* ===== Lowering arithmetic expressions ===== *)

  Lemma interp_var_inv : forall (ctx : context) y dv,
      expr.interp ctx (expr.var y) dv -> map.get ctx y = Some dv.
  Proof. intros ctx y dv H. inversion H; subst. assumption. Qed.

  Lemma interp_app_inv : forall (ctx : context) f args dv,
      expr.interp ctx (expr.app f args) dv ->
      exists ws, Forall2 (expr.interp ctx) args ws /\ interp_fun f ws = Some dv.
  Proof. intros ctx f args dv H. inversion H; subst. eauto. Qed.

  Lemma Forall2_singleton_inv : forall A B (P : A -> B -> Prop) x l,
      Forall2 P [x] l -> exists y, l = [y] /\ P x y.
  Proof.
    intros A B P x l H. inversion H; subst.
    lazymatch goal with Ht : Forall2 _ [] _ |- _ => inversion Ht; subst end.
    eauto.
  Qed.

  Lemma Forall2_pair_inv : forall A B (P : A -> B -> Prop) x1 x2 l,
      Forall2 P [x1; x2] l -> exists y1 y2, l = [y1; y2] /\ P x1 y1 /\ P x2 y2.
  Proof.
    intros A B P x1 x2 l H. inversion H; subst.
    lazymatch goal with Ht : Forall2 _ [_] _ |- _ =>
      apply Forall2_singleton_inv in Ht; destruct Ht as [w2 [-> ?]] end.
    eauto.
  Qed.

  Lemma type_of_value_bool : forall v, type_of_value v TBool -> exists b, v = VBool b.
  Proof. inversion 1; eauto. Qed.

  Lemma type_of_value_int : forall v, type_of_value v TInt -> exists z, v = VInt z.
  Proof. inversion 1; eauto. Qed.

  Lemma type_of_value_word : forall v, type_of_value v TWord -> exists w, v = VWord w.
  Proof. inversion 1; eauto. Qed.

  Lemma type_of_value_string : forall v, type_of_value v TString -> exists s, v = VString s.
  Proof. inversion 1; eauto. Qed.

  Lemma type_of_value_record : forall v l,
      type_of_value v (TRecord l) ->
      exists r, v = VRecord r /\ map fst l = map fst r /\
             Forall2 (fun tp vp => type_of_value (snd vp) (snd tp)) l r.
  Proof. inversion 1; subst; eauto. Qed.

  Lemma type_of_value_set : forall v t,
      type_of_value v (TSet t) ->
      exists l, v = VSet l /\ Forall (fun v0 => type_of_value v0 t) l.
  Proof. inversion 1; subst; eauto. Qed.

  Ltac atomic_value_of H :=
    first [ apply type_of_value_bool in H
          | apply type_of_value_int in H
          | apply type_of_value_word in H
          | apply type_of_value_string in H ];
    let w := fresh "w" in
    let Hw := fresh "Hw" in
    destruct H as [w Hw]; rewrite Hw in *.

  (* Equality on values, and lowering environments that extend the typing one *)

  Lemma value_eqb_spec_eq : forall v1 v2 b,
      (b = true <-> v1 = v2) -> value_eqb v1 v2 = b.
  Proof.
    intros v1 v2 b [Hbt Htb]. destruct b.
    - specialize (Hbt eq_refl). subst v2. apply value_eqb_refl.
    - destruct (value_eqb v1 v2) eqn:E; [ | reflexivity ].
      apply value_eqb_eq in E. specialize (Htb E). discriminate.
  Qed.

  Lemma value_eqb_int : forall z1 z2, value_eqb (VInt z1) (VInt z2) = Z.eqb z1 z2.
  Proof.
    intros. apply value_eqb_spec_eq. split.
    - intros H. apply Z.eqb_eq in H. subst. reflexivity.
    - intros H. injection H as ->. apply Z.eqb_refl.
  Qed.

  Lemma value_eqb_word : forall w1 w2,
      value_eqb (VWord w1) (VWord w2) = Zmod.eqb w1 w2.
  Proof.
    intros. apply value_eqb_spec_eq. split.
    - intros H. apply Zmod.eqb_eq in H. subst. reflexivity.
    - intros H. injection H as ->. apply Zmod.eqb_refl.
  Qed.

  Lemma value_eqb_bool : forall b1 b2, value_eqb (VBool b1) (VBool b2) = Bool.eqb b1 b2.
  Proof.
    intros. apply value_eqb_spec_eq. split.
    - intros H. apply Bool.eqb_prop in H. subst. reflexivity.
    - intros H. injection H as ->. apply Bool.eqb_reflx.
  Qed.

  Lemma value_eqb_string : forall s1 s2,
      value_eqb (VString s1) (VString s2) = String.eqb s1 s2.
  Proof.
    intros. apply value_eqb_spec_eq. split.
    - intros H. apply String.eqb_eq in H. subst. reflexivity.
    - intros H. injection H as ->. apply String.eqb_refl.
  Qed.

  Definition tenv_extends (Genv' Genv : tenv) : Prop :=
    forall x t, map.get Genv x = Some t -> map.get Genv' x = Some t.

  Lemma tenv_extends_refl : forall Genv, tenv_extends Genv Genv.
  Proof. intros Genv x t H. exact H. Qed.

  Lemma tenv_extends_empty : forall Genv, tenv_extends Genv map.empty.
  Proof. intros Genv x t H. rewrite map.get_empty in H. discriminate. Qed.

  Lemma compute_type_of_aexpr_agree : forall g_sig Genv Genv' a t,
      type_of_aexpr g_sig Genv a t ->
      tenv_extends Genv' Genv ->
      compute_type_of_aexpr g_sig Genv' a = t.
  Proof.
    intros g_sig Genv Genv' a t Hty Hext.
    destruct Hty; cbn; try reflexivity.
    - rewrite_l_to_r. reflexivity.
    - apply Hext in H. rewrite H. rewrite_l_to_r. reflexivity.
  Qed.

  Lemma lower_aexpr_complete : forall g_sig Genv Genv' a t g_str env (ctx : context),
      type_of_aexpr g_sig Genv a t ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      models_str ctx g_str -> models_env ctx env ->
      expr.interp ctx (fst (lower_aexpr g_sig Genv' a)) (atomic_dvalue (interp_aexpr g_str env a)).
  Proof.
    intros g_sig Genv Genv' a t g_str env ctx Hty Hext Hsig Hgenv Hstr Henv Hms Hme.
    induction Hty; cbn [lower_aexpr fst interp_aexpr].
    - (* ALoc *)
      unfold str_wf in Hstr.
      edestruct Forall2_nth_error_r as [v [Hvt Hvnth]]; [ exact Hstr | eassumption | ].
      rewrite Hvnth. constructor.
      apply Hms with (v := v); [ assumption | ].
      eapply lower_atomic_value_eq; eassumption.
    - (* ABool *) econstructor; [ apply Forall2_nil | reflexivity ].
    - (* AInt *) econstructor; [ apply Forall2_nil | reflexivity ].
    - (* AWord *) econstructor; [ apply Forall2_nil | reflexivity ].
    - (* AString *) econstructor; [ apply Forall2_nil | reflexivity ].
    - (* ANot *)
      pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
      atomic_value_of Hv. cbn [atomic_dvalue] in IHHty |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)). cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty | apply Forall2_nil ]. }
      reflexivity.
    - (* AAnd *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* APlus *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWAdd *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWSub *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWMul *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWAnd *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWOr *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWXor *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AStringConcat *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AStringLength *)
      pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
      atomic_value_of Hv. cbn [atomic_dvalue] in IHHty |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)). cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty | apply Forall2_nil ]. }
      reflexivity.
    - (* ALt *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AWLtu *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in IHHty1, IHHty2 |- *.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      econstructor.
      { apply Forall2_cons; [ exact IHHty1 | ].
        apply Forall2_cons; [ exact IHHty2 | ].
        apply Forall2_nil. }
      reflexivity.
    - (* AEq *)
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)).
      cbn [fst snd].
      erewrite compute_type_of_aexpr_agree by eassumption.
      pose proof (type_of_aexpr_atomic _ _ _ _ Hty1) as Hat.
      destruct t; cbn in Hat; try contradiction;
        atomic_value_of Hv1; atomic_value_of Hv2;
        cbn [atomic_dvalue] in IHHty1, IHHty2 |- *;
        (econstructor;
         [ apply Forall2_cons; [ exact IHHty1 | ];
           apply Forall2_cons; [ exact IHHty2 | ];
           apply Forall2_nil
         | ]).
      + cbn [eq_fn interp_fn interp_Bfn option_map].
        rewrite value_eqb_int. reflexivity.
      + cbn [eq_fn interp_fn interp_Bfn option_map].
        rewrite value_eqb_word. reflexivity.
      + cbn [eq_fn interp_fn interp_Bfn option_map].
        rewrite value_eqb_bool. reflexivity.
      + cbn [eq_fn interp_fn interp_Bfn option_map].
        rewrite value_eqb_string. reflexivity.
    - (* AAccess *)
      pose proof (Henv _ _ ltac:(eassumption)) as Hx.
      destruct (map.get env x) as [v0 | ] eqn:Ex; [ | contradiction ].
      apply type_of_value_record in Hx. destruct Hx as [r [-> [Hfst Hall]]].
      pose proof (Forall2_access_record _ _ _ _ _ _ _ Hall Hfst ltac:(eassumption)) as Hacc.
      destruct (access_record r attr) as [v | ] eqn:Er; [ | contradiction ].
      constructor. eapply Hme; [ exact Ex | exact Er | ].
      eapply lower_atomic_value_eq; eassumption.
  Qed.

  (* The hypothesis clauses an [aexpr] emits, and the store facts they need *)

  Definition clauses_hold (ctx : context) (db : fact -> Prop) (cs : list clause) : Prop :=
    Forall (fun c => exists nf, db (fact.normal nf) /\ clause.interp ctx c nf) cs.

  Definition db_has_str (db : fact -> Prop) (g_str : list Value.value) : Prop :=
    forall x v vs,
      nth_error g_str x = Some v -> In vs (lower_value v) ->
      db (mk_fact (glob_rel (mut_rel x)) vs).

  Definition db_reads_str (db : fact -> Prop) (g_str : list Value.value) : Prop :=
    forall x vs,
      db (mk_fact (glob_rel (mut_rel x)) vs) ->
      exists v, nth_error g_str x = Some v /\ In vs (lower_value v).

  Lemma lower_aexpr_hyps_complete : forall g_sig Genv Genv' a t g_str (ctx : context) db,
      type_of_aexpr g_sig Genv a t ->
      str_wf g_sig g_str ->
      models_str ctx g_str -> db_has_str db g_str ->
      clauses_hold ctx db (snd (lower_aexpr g_sig Genv' a)).
  Proof.
    intros g_sig Genv Genv' a t g_str ctx db Hty Hstr Hms Hdb.
    unfold clauses_hold in *.
    induction Hty; cbn [lower_aexpr snd];
      try (constructor; fail).
    - (* ALoc *)
      unfold str_wf in Hstr.
      edestruct Forall2_nth_error_r as [v [Hvt Hvnth]]; [ exact Hstr | eassumption | ].
      assert (Hlow : lower_atomic_value v = [atomic_dvalue v])
        by (eapply lower_atomic_value_eq; eassumption).
      constructor; [ | constructor ].
      exists {| normal_fact.rel := glob_rel (mut_rel x);
           normal_fact.args := [atomic_dvalue v] |}.
      split.
      + apply Hdb with (v := v); [ assumption | ].
        erewrite lower_value_atomic by eassumption. left. reflexivity.
      + unfold clause.interp.
        cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args].
        split; [ reflexivity | ].
        apply Forall2_cons; [ | apply Forall2_nil ].
        constructor. apply Hms with (v := v); assumption.
    - (* ANot *) rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)). exact IHHty.
    - (* AAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* APlus *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWAdd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWSub *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWMul *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWOr *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWXor *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AStringConcat *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AStringLength *) rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)). exact IHHty.
    - (* ALt *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AWLtu *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - (* AEq *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)); cbn [snd].
      rewrite Forall_app. split; assumption.
  Qed.

  Lemma lower_aexpr_sound : forall g_sig Genv Genv' a t g_str env (ctx : context) db dv,
      type_of_aexpr g_sig Genv a t ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      db_reads_str db g_str ->
      clauses_hold ctx db (snd (lower_aexpr g_sig Genv' a)) ->
      models_env ctx env ->
      expr.interp ctx (fst (lower_aexpr g_sig Genv' a)) dv ->
      dv = atomic_dvalue (interp_aexpr g_str env a).
  Proof.
    intros g_sig Genv Genv' a t g_str env ctx db dv Hty Hext Hsig Hgenv Hstr Henv Hread Hc Hme Hint.
    revert dv Hc Hint. unfold clauses_hold in *.
    induction Hty; intros dv Hc Hint;
      cbn [lower_aexpr fst snd] in Hc, Hint; cbn [interp_aexpr].
    - (* ALoc *)
      inversion Hc as [ | c0 cs0 Hc0 ]; subst.
      destruct Hc0 as [nf [Hnfdb [Hnfrel Hnfargs]]].
      cbn [mk_clause clause.rel clause.args] in Hnfrel, Hnfargs.
      apply Forall2_singleton_inv in Hnfargs.
      destruct Hnfargs as [dv0 [Hargs Hdv0]].
      apply interp_var_inv in Hdv0. apply interp_var_inv in Hint.
      assert (dv0 = dv) by congruence. subst dv0.
      destruct nf as [nfrel nfargs].
      cbn [normal_fact.rel normal_fact.args] in Hnfrel, Hargs.
      subst nfrel nfargs.
      apply Hread in Hnfdb. destruct Hnfdb as [v [Hvnth Hvin]].
      unfold str_wf in Hstr.
      edestruct Forall2_nth_error_r as [v' [Hvt Hvnth']]; [ exact Hstr | eassumption | ].
      assert (v' = v) by congruence. subst v'.
      erewrite lower_value_atomic in Hvin by eassumption.
      destruct Hvin as [ Heq | [] ]. injection Heq as <-.
      rewrite Hvnth. reflexivity.
    - (* ABool *)
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      inversion Hws; subst. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AInt *)
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      inversion Hws; subst. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWord *)
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      inversion Hws; subst. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AString *)
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      inversion Hws; subst. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* ANot *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint.
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_singleton_inv in Hws. destruct Hws as [w0 [-> Hw0]].
      specialize (IHHty _ Hc Hw0). subst w0.
      pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
      atomic_value_of Hv. cbn [atomic_dvalue] in Hfn |- *.
      cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* APlus *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWAdd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWSub *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWMul *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWOr *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWXor *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AStringConcat *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AStringLength *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint.
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_singleton_inv in Hws. destruct Hws as [w0 [-> Hw0]].
      specialize (IHHty _ Hc Hw0). subst w0.
      pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
      atomic_value_of Hv. cbn [atomic_dvalue] in Hfn |- *.
      cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* ALt *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AWLtu *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      atomic_value_of Hv1. atomic_value_of Hv2.
      cbn [atomic_dvalue] in Hfn |- *. cbn in Hfn. injection Hfn as <-. reflexivity.
    - (* AEq *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' e1)),
        (surjective_pairing (lower_aexpr g_sig Genv' e2)) in Hc, Hint.
      cbn [fst snd] in Hc, Hint. rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      apply interp_app_inv in Hint. destruct Hint as [ws [Hws Hfn]].
      apply Forall2_pair_inv in Hws. destruct Hws as [w1 [w2 [-> [Hw1 Hw2]]]].
      specialize (IHHty1 _ Hc1 Hw1). specialize (IHHty2 _ Hc2 Hw2). subst w1 w2.
      pose proof (aexpr_type_sound _ _ _ _ Hty1 Hsig Hgenv g_str env Hstr Henv) as Hv1.
      pose proof (aexpr_type_sound _ _ _ _ Hty2 Hsig Hgenv g_str env Hstr Henv) as Hv2.
      erewrite compute_type_of_aexpr_agree in Hfn by eassumption.
      pose proof (type_of_aexpr_atomic _ _ _ _ Hty1) as Hat.
      destruct t; cbn in Hat; try contradiction;
        atomic_value_of Hv1; atomic_value_of Hv2;
        cbn [atomic_dvalue] in Hfn |- *; cbn in Hfn; injection Hfn as <-.
      + rewrite value_eqb_int. reflexivity.
      + rewrite value_eqb_word. reflexivity.
      + rewrite value_eqb_bool. reflexivity.
      + rewrite value_eqb_string. reflexivity.
    - (* AAccess *)
      apply interp_var_inv in Hint.
      pose proof (Henv _ _ ltac:(eassumption)) as Hx.
      destruct (map.get env x) as [v0 | ] eqn:Ex; [ | contradiction ].
      apply type_of_value_record in Hx. destruct Hx as [r [-> [Hfst Hall]]].
      pose proof (Forall2_access_record _ _ _ _ _ _ _ Hall Hfst ltac:(eassumption)) as Hacc.
      destruct (access_record r attr) as [v | ] eqn:Er; [ | contradiction ].
      assert (Hget : map.get ctx (access_var x attr) = Some (atomic_dvalue v)).
      { eapply Hme; [ exact Ex | exact Er | ].
        eapply lower_atomic_value_eq; eassumption. }
      congruence.
  Qed.

  (* ===== Lowering guards ===== *)

  (* A filter or join condition is a boolean expression, lowered as any other *)

  Lemma lower_guard_complete :
    forall g_sig Genv Genv' p g_str env (ctx : context),
      type_of_aexpr g_sig Genv p TBool ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      models_str ctx g_str -> models_env ctx env ->
      expr.interp ctx (fst (lower_aexpr g_sig Genv' p))
        (DVBool (interp_guard g_str env p)).
  Proof.
    intros g_sig Genv Genv' p g_str env ctx Hty Hext Hsig Hgenv Hstr Henv Hms Hme.
    pose proof (lower_aexpr_complete g_sig Genv Genv' p TBool g_str env ctx
                  Hty Hext Hsig Hgenv Hstr Henv Hms Hme) as Hi.
    pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
    unfold interp_guard. atomic_value_of Hv. exact Hi.
  Qed.

  Lemma lower_guard_sound :
    forall g_sig Genv Genv' p g_str env (ctx : context) db dv,
      type_of_aexpr g_sig Genv p TBool ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      db_reads_str db g_str ->
      clauses_hold ctx db (snd (lower_aexpr g_sig Genv' p)) ->
      models_env ctx env ->
      expr.interp ctx (fst (lower_aexpr g_sig Genv' p)) dv ->
      dv = DVBool (interp_guard g_str env p).
  Proof.
    intros g_sig Genv Genv' p g_str env ctx db dv Hty Hext Hsig Hgenv Hstr Henv
      Hread Hc Hme Hint.
    rewrite (lower_aexpr_sound g_sig Genv Genv' p TBool g_str env ctx db dv
               Hty Hext Hsig Hgenv Hstr Henv Hread Hc Hme Hint).
    pose proof (aexpr_type_sound _ _ _ _ Hty Hsig Hgenv g_str env Hstr Henv) as Hv.
    unfold interp_guard. atomic_value_of Hv. reflexivity.
  Qed.

  (* ===== Lowering record construction ===== *)

  Lemma lower_rexpr_cols_complete :
    forall g_sig Genv Genv' (l : list (string * Expr.aexpr)) (tl : list (string * type))
      g_str env (ctx : context),
      Forall2 (fun ep tp => type_of_aexpr g_sig Genv (snd ep) (snd tp)) l tl ->
      tenv_extends Genv' Genv ->
      Forall (fun p => is_atomic_type (snd p)) tl ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      models_str ctx g_str -> models_env ctx env ->
      Forall2 (expr.interp ctx)
        (map (fun '(_, a) => fst (lower_aexpr g_sig Genv' a)) l)
        (flat_map lower_atomic_value
           (map snd (map (fun '(s, a) => (s, interp_aexpr g_str env a)) l))).
  Proof.
    intros g_sig Genv Genv' l tl g_str env ctx Hty Hext Hat Hsig Hgenv Hstr Henv Hms Hme.
    induction Hty as [ | ep tp l' tl' Hep Hall IH ]; cbn [map flat_map];
      [ apply Forall2_nil | ].
    inversion Hat as [ | ? ? Hatp Hatl ]; subst.
    destruct ep as [s a]; destruct tp as [s' t]; cbn [snd] in *.
    pose proof (aexpr_type_sound _ _ _ _ Hep Hsig Hgenv g_str env Hstr Henv) as Hv.
    erewrite lower_atomic_value_eq by eassumption. cbn [app].
    apply Forall2_cons.
    - eapply lower_aexpr_complete; eassumption.
    - apply IH. assumption.
  Qed.

  Lemma lower_rexpr_cols_hyps :
    forall g_sig Genv Genv' (l : list (string * Expr.aexpr)) (tl : list (string * type))
      g_str (ctx : context) db,
      Forall2 (fun ep tp => type_of_aexpr g_sig Genv (snd ep) (snd tp)) l tl ->
      str_wf g_sig g_str ->
      models_str ctx g_str -> db_has_str db g_str ->
      clauses_hold ctx db (flat_map (fun '(_, a) => snd (lower_aexpr g_sig Genv' a)) l).
  Proof.
    intros g_sig Genv Genv' l tl g_str ctx db Hty Hstr Hms Hdb.
    unfold clauses_hold in *.
    induction Hty as [ | ep tp l' tl' Hep Hall IH ]; cbn [flat_map];
      [ apply Forall_nil | ].
    destruct ep as [s a]; cbn [snd] in *.
    rewrite Forall_app. split; [ | exact IH ].
    eapply lower_aexpr_hyps_complete; eassumption.
  Qed.

  Lemma lower_rexpr_cols_sound :
    forall g_sig Genv Genv' (l : list (string * Expr.aexpr)) (tl : list (string * type))
      g_str env (ctx : context) db vs,
      Forall2 (fun ep tp => type_of_aexpr g_sig Genv (snd ep) (snd tp)) l tl ->
      tenv_extends Genv' Genv ->
      Forall (fun p => is_atomic_type (snd p)) tl ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      db_reads_str db g_str ->
      clauses_hold ctx db (flat_map (fun '(_, a) => snd (lower_aexpr g_sig Genv' a)) l) ->
      models_env ctx env ->
      Forall2 (expr.interp ctx) (map (fun '(_, a) => fst (lower_aexpr g_sig Genv' a)) l) vs ->
      vs = flat_map lower_atomic_value
             (map snd (map (fun '(s, a) => (s, interp_aexpr g_str env a)) l)).
  Proof.
    intros g_sig Genv Genv' l tl g_str env ctx db vs Hty Hext Hat Hsig Hgenv Hstr Henv
      Hread Hc Hme Hint.
    revert vs Hc Hint. unfold clauses_hold in *.
    induction Hty as [ | ep tp l' tl' Hep Hall IH ]; intros vs Hc Hint;
      cbn [map flat_map] in Hc, Hint |- *.
    - inversion Hint; subst. reflexivity.
    - inversion Hat as [ | ? ? Hatp Hatl ]; subst.
      destruct ep as [s a]; destruct tp as [s' t]; cbn [snd] in *.
      rewrite Forall_app in Hc. destruct Hc as [Hc1 Hc2].
      inversion Hint as [ | ? w ? vs' Hw Hvs' ]; subst.
      pose proof (lower_aexpr_sound _ _ _ _ _ _ _ _ _ _ Hep Hext Hsig Hgenv Hstr Henv
                    Hread Hc1 Hme Hw) as Hs.
      pose proof (aexpr_type_sound _ _ _ _ Hep Hsig Hgenv g_str env Hstr Henv) as Hv.
      erewrite lower_atomic_value_eq by eassumption. cbn [app].
      subst w. f_equal. apply IH; assumption.
  Qed.

  Lemma lower_rexpr_concat : forall g_sig Genv (r : Expr.rexpr),
      snd (lower_rexpr g_sig Genv r) =
        flat_map (fun '(_, a) => snd (lower_aexpr g_sig Genv a))
          (match r with RRecord l => record_sort l end).
  Proof.
    intros g_sig Genv r. destruct r as [l]. cbn [lower_rexpr snd].
    rewrite flat_map_concat_map. reflexivity.
  Qed.

  (* ===== Building module derivations ===== *)

  Lemma interp_incl : forall (rls rls' : list rule) db f,
      incl rls rls' ->
      program.interp (mk_module rls) db f ->
      program.interp (mk_module rls') db f.
  Proof.
    intros rls rls' db f Hincl Hd.
    eapply pftree.weaken; [ exact Hd | ].
    intros y l Hstep.
    inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst.
    - apply program.rule_step. cbn [mk_module program.rules] in Hex |- *.
      rewrite Exists_exists in Hex |- *.
      destruct Hex as [rl [Hin Hi]]. exists rl.
      split; [ apply Hincl; assumption | assumption ].
    - cbn [mk_module program.meta_rules] in Hex. inversion Hex.
  Qed.

  Lemma clauses_hold_facts : forall (ctx : context) db cs,
      clauses_hold ctx db cs ->
      exists fs, Forall2 (clause.interp ctx) cs fs /\
            Forall (fun nf => db (fact.normal nf)) fs.
  Proof.
    intros ctx db cs H. unfold clauses_hold in H.
    induction H as [ | c cs' Hc Hall IH ].
    - exists []. split; constructor.
    - destruct Hc as [nf [Hdb Hint]]. destruct IH as [fs [Hf1 Hf2]].
      exists (nf :: fs). split; constructor; assumption.
  Qed.

  Lemma mk_rule_derives : forall (rls : list rule) db ctx c hyps fs nf,
      In (mk_rule c hyps) rls ->
      clause.interp ctx c nf ->
      Forall2 (clause.interp ctx) hyps fs ->
      Forall (fun nf0 => program.interp (mk_module rls) db (fact.normal nf0)) fs ->
      program.interp (mk_module rls) db (fact.normal nf).
  Proof.
    intros rls db ctx c hyps fs nf Hin Hc Hhyps Hall.
    eapply pftree.step with (l := map fact.normal fs).
    - apply program.rule_step. cbn [mk_module program.rules]. rewrite Exists_exists.
      exists (mk_rule c hyps). split; [ assumption | ].
      apply rule.interp_impl with (ctx := ctx);
        [ apply Exists_cons_hd; assumption | assumption ].
    - rewrite Forall_map. assumption.
  Qed.

  Lemma mk_rule_derives_db : forall (rls : list rule) db ctx c hyps nf,
      In (mk_rule c hyps) rls ->
      clause.interp ctx c nf ->
      clauses_hold ctx db hyps ->
      program.interp (mk_module rls) db (fact.normal nf).
  Proof.
    intros rls db ctx c hyps nf Hin Hc Hh.
    apply clauses_hold_facts in Hh. destruct Hh as [fs [Hf1 Hf2]].
    eapply mk_rule_derives; [ eassumption | eassumption | eassumption | ].
    eapply Forall_impl; [ | exact Hf2 ].
    intros nf0 H0. apply pftree.leaf. exact H0.
  Qed.

  Lemma models_env_empty : forall (ctx : context), models_env ctx map.empty.
  Proof.
    intros ctx x r attr v dv H. rewrite map.get_empty in H. discriminate.
  Qed.

  (* ===== Set values as collections of rows ===== *)

  Lemma lower_value_record : forall tl r,
      Forall (fun p => is_atomic_type (snd p)) tl ->
      type_of_value (VRecord r) (TRecord tl) ->
      lower_value (VRecord r) = [map (fun p => atomic_dvalue (snd p)) r].
  Proof.
    intros tl r Hat Hty. cbn [lower_value]. f_equal.
    inversion Hty; subst. eapply lower_record_cols; eassumption.
  Qed.

  Lemma lower_value_set_inv : forall tl l vs,
      Forall (fun v => type_of_value v (TRecord tl)) l ->
      Forall (fun p => is_atomic_type (snd p)) tl ->
      In vs (lower_value (VSet l)) ->
      exists r, In (VRecord r) l /\ type_of_value (VRecord r) (TRecord tl) /\
           vs = map (fun p => atomic_dvalue (snd p)) r.
  Proof.
    intros tl l vs Hall Hat Hin. cbn [lower_value] in Hin.
    rewrite in_flat_map in Hin. destruct Hin as [v [Hv Hvs]].
    rewrite Forall_forall in Hall. pose proof (Hall _ Hv) as Hty.
    pose proof Hty as Hty'. inversion Hty'; subst.
    erewrite lower_value_record in Hvs by eassumption.
    destruct Hvs as [ <- | [] ]. eauto.
  Qed.

  Lemma lower_value_set_intro : forall tl l r,
      Forall (fun p => is_atomic_type (snd p)) tl ->
      type_of_value (VRecord r) (TRecord tl) ->
      In (VRecord r) l ->
      In (map (fun p => atomic_dvalue (snd p)) r) (lower_value (VSet l)).
  Proof.
    intros tl l r Hat Hty Hin. cbn [lower_value]. rewrite in_flat_map.
    exists (VRecord r). split; [ assumption | ].
    erewrite lower_value_record by eassumption. left. reflexivity.
  Qed.

  Lemma type_wf_set_record : forall t,
      type_wf (TSet t) ->
      exists tl, t = TRecord tl /\ type_wf (TRecord tl) /\
            NoDup (map fst tl) /\ Forall (fun p => is_atomic_type (snd p)) tl.
  Proof.
    intros t H. inversion H; subst.
    lazymatch goal with Hr : type_wf (TRecord ?tl) |- _ =>
      exists tl; pose proof Hr as Hr'; inversion Hr'; subst end.
    repeat split; assumption.
  Qed.

  Lemma row_ctx_models_env2 : forall (ctx : context) x1 r1 x2 r2,
      x1 <> x2 ->
      NoDup (map fst r1) -> NoDup (map fst r2) ->
      models_env (row_ctx (row_ctx ctx x2 r2) x1 r1)
        (map.put (map.put map.empty x1 (VRecord r1)) x2 (VRecord r2)).
  Proof.
    intros ctx x1 r1 x2 r2 Hne Hnd1 Hnd2 y r0 attr v dv Hget Hacc Hlow.
    apply lower_atomic_value_single_inv in Hlow. subst dv.
    destruct (String.eqb y x2) eqn:E2.
    - apply String.eqb_eq in E2. subst y.
      rewrite map.get_put_same in Hget. injection Hget as <-.
      unfold row_ctx at 1.
      rewrite vars_ctx_get_ne
        by (intros a Heq; injection Heq as Heq; congruence).
      apply vars_ctx_get; [ apply access_var_inj | assumption ].
    - rewrite map.get_put_diff in Hget
        by (intros Heq; subst; rewrite String.eqb_refl in E2; discriminate).
      destruct (String.eqb y x1) eqn:E1.
      + apply String.eqb_eq in E1. subst y.
        rewrite map.get_put_same in Hget. injection Hget as <-.
        unfold row_ctx at 1.
        apply vars_ctx_get; [ apply access_var_inj | assumption ].
      + rewrite map.get_put_diff in Hget
          by (intros Heq; subst; rewrite String.eqb_refl in E1; discriminate).
        rewrite map.get_empty in Hget. discriminate.
  Qed.

  Lemma true_rule_derives : forall (rls : list rule) db out_true,
      In (mk_rule (mk_clause (aux_rel out_true)
                     [expr.app (fnB (fn_BLit true)) []]) []) rls ->
      program.interp (mk_module rls) db (mk_fact (aux_rel out_true) [DVBool true]).
  Proof.
    intros rls db out_true Hin.
    eapply mk_rule_derives_db with (ctx := map.empty).
    - eassumption.
    - unfold clause.interp.
      cbn [mk_rule mk_clause clause.rel clause.args mk_fact
             normal_fact.rel normal_fact.args].
      split; [ reflexivity | ].
      apply Forall2_cons; [ | apply Forall2_nil ].
      econstructor; [ apply Forall2_nil | reflexivity ].
    - constructor.
  Qed.

  (* The predicate hypotheses of a filter or join rule *)
  Lemma guard_hyps_derivable :
    forall g_sig Genv Genv' (ps : list Expr.aexpr) g_str env (ctx : context) db
      (rls : list rule) out_true,
      Forall (fun p => type_of_aexpr g_sig Genv p TBool) ps ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      models_str ctx g_str -> models_env ctx env ->
      db_has_str db g_str ->
      forallb (fun p => interp_guard g_str env p) ps = true ->
      program.interp (mk_module rls) db (mk_fact (aux_rel out_true) [DVBool true]) ->
      exists fs,
        Forall2 (clause.interp ctx)
          (flat_map (fun '(p', hyps) => [mk_clause (aux_rel out_true) [p']] ++ hyps)
             (map (lower_aexpr g_sig Genv') ps)) fs /\
          Forall (fun nf => program.interp (mk_module rls) db (fact.normal nf)) fs.
  Proof.
    intros g_sig Genv Genv' ps g_str env ctx db rls out_true Hps Hext Hsig Hgenv
      Hstr Henv Hms Hme Hdb Hall Htrue.
    induction ps as [ | p ps IH ]; cbn [map flat_map].
    - exists []. split; constructor.
    - cbn [forallb] in Hall. apply Bool.andb_true_iff in Hall.
      destruct Hall as [Hp Hall].
      inversion Hps as [ | ? ? Hwp Hwps ]; subst.
      destruct IH as [fs [Hfs1 Hfs2]]; [ assumption | assumption | ].
      pose proof (lower_aexpr_hyps_complete _ _ Genv' _ _ _ _ _ Hwp Hstr Hms Hdb) as Hc.
      apply clauses_hold_facts in Hc. destruct Hc as [fs0 [Hc1 Hc2]].
      rewrite (surjective_pairing (lower_aexpr g_sig Genv' p)).
      cbn [app].
      exists ({| normal_fact.rel := aux_rel out_true;
            normal_fact.args := [DVBool true] |} :: fs0 ++ fs).
      split.
      + apply Forall2_cons.
        * unfold clause.interp.
          cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args].
          split; [ reflexivity | ].
          apply Forall2_cons; [ | apply Forall2_nil ].
          pose proof (lower_guard_complete _ _ Genv' _ _ _ _ Hwp Hext Hsig Hgenv
                        Hstr Henv Hms Hme) as Hi.
          rewrite Hp in Hi. exact Hi.
        * apply Forall2_app; assumption.
      + apply Forall_cons; [ exact Htrue | ].
        rewrite Forall_app. split; [ | assumption ].
        eapply Forall_impl; [ | exact Hc2 ].
        intros nf0 H0. apply pftree.leaf. exact H0.
  Qed.

  Lemma vars_interp_put_ne :
    forall (y : dvar) (ctx : context) (mk' : string -> dvar) (attrs : list string) ws dv,
      (forall a, mk' a <> y) ->
      Forall2 (expr.interp ctx) (map (fun a => expr.var (mk' a)) attrs) ws ->
      Forall2 (expr.interp (map.put ctx y dv))
        (map (fun a => expr.var (mk' a)) attrs) ws.
  Proof.
    induction attrs as [ | a attrs IH ]; cbn; intros ws dv Hne H;
      inversion H; subst; [ apply Forall2_nil | ].
    apply Forall2_cons.
    - lazymatch goal with Hi : expr.interp ctx (expr.var (mk' a)) _ |- _ =>
        inversion Hi; subst end.
      constructor. rewrite map.get_put_diff
        by (specialize (Hne a); congruence). assumption.
    - apply IH; assumption.
  Qed.

  Lemma vars_ctx_interp_other :
    forall (mk mk' : string -> dvar) (ctx : context) r (attrs : list string) ws,
      (forall a b, mk a <> mk' b) ->
      Forall2 (expr.interp ctx) (map (fun a => expr.var (mk' a)) attrs) ws ->
      Forall2 (expr.interp (vars_ctx mk ctx r))
        (map (fun a => expr.var (mk' a)) attrs) ws.
  Proof.
    induction r as [ | [attr v] r IH ]; cbn; intros attrs ws Hne H;
      [ assumption | ].
    apply vars_interp_put_ne; [ | apply IH; assumption ].
    intros a Heq. eapply Hne. symmetry. exact Heq.
  Qed.

  Lemma tenv_extends_put1 : forall (Genv : tenv) x t,
      tenv_extends (map.put Genv x t) (map.put map.empty x t).
  Proof.
    intros Genv x t y ty H.
    destruct (String.eqb y x) eqn:E.
    - apply String.eqb_eq in E. subst. rewrite map.get_put_same in H |- *. assumption.
    - rewrite map.get_put_diff in H
        by (intros Heq; subst; rewrite String.eqb_refl in E; discriminate).
      rewrite map.get_empty in H. discriminate.
  Qed.

  Lemma tenv_extends_put2 : forall (Genv : tenv) x1 t1 x2 t2,
      tenv_extends (map.put (map.put Genv x1 t1) x2 t2)
        (map.put (map.put map.empty x1 t1) x2 t2).
  Proof.
    intros Genv x1 t1 x2 t2 y ty H.
    destruct (String.eqb y x2) eqn:E2.
    - apply String.eqb_eq in E2. subst.
      rewrite map.get_put_same in H |- *. assumption.
    - rewrite map.get_put_diff in H
        by (intros Heq; subst; rewrite String.eqb_refl in E2; discriminate).
      rewrite map.get_put_diff
        by (intros Heq; subst; rewrite String.eqb_refl in E2; discriminate).
      apply tenv_extends_put1. assumption.
  Qed.

  Lemma in_lower_value_perm : forall l l' vs,
      Permutation.Permutation l l' ->
      In vs (lower_value (VSet l)) -> In vs (lower_value (VSet l')).
  Proof.
    intros l l' vs Hp Hin. cbn [lower_value] in *.
    rewrite in_flat_map in *. destruct Hin as [v [Hv Hvs]].
    exists v. split; [ eapply Permutation.Permutation_in; eassumption | assumption ].
  Qed.

  Lemma type_of_value_record_inv : forall tl r,
      type_of_value (VRecord r) (TRecord tl) ->
      map fst tl = map fst r /\
        Forall2 (fun tp vp => type_of_value (snd vp) (snd tp)) tl r.
  Proof. intros tl r H. inversion H; subst. split; assumption. Qed.

  Lemma type_wf_record_atomic : forall tl,
      type_wf (TRecord tl) ->
      NoDup (map fst tl) /\ Forall (fun p => is_atomic_type (snd p)) tl.
  Proof. intros tl H. inversion H; subst. split; assumption. Qed.

  Lemma type_of_rexpr_inv : forall g_sig Genv el t,
      type_of_rexpr g_sig Genv (RRecord el) t ->
      exists tl, t = TRecord tl /\ type_wf (TRecord tl) /\
            Forall2 (fun ep tp => type_of_aexpr g_sig Genv (snd ep) (snd tp))
              (record_sort el) tl.
  Proof. intros g_sig Genv el t H. inversion H; subst. eauto. Qed.

  Lemma vars_clause_interp :
    forall (mk : string -> dvar) (ctx : context) (attrs : list string)
      (r : list (string * Value.value)) R,
      (forall a b, mk a = mk b -> a = b) ->
      attrs = map fst r ->
      NoDup (map fst r) ->
      clause.interp (vars_ctx mk ctx r)
        (mk_clause R (map (fun attr => expr.var (mk attr)) attrs))
        {| normal_fact.rel := R;
           normal_fact.args := map (fun p => atomic_dvalue (snd p)) r |}.
  Proof.
    intros mk ctx attrs r R Hinj Hattrs Hnd. unfold clause.interp.
    cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args].
    split; [ reflexivity | ].
    subst attrs. apply vars_ctx_interp; assumption.
  Qed.

  Lemma vars_clause_interp_other :
    forall (mk mk' : string -> dvar) (ctx : context)
      (r0 : list (string * Value.value)) (attrs : list string)
      (r : list (string * Value.value)) R,
      (forall a b, mk a <> mk' b) ->
      (forall a b, mk' a = mk' b -> a = b) ->
      attrs = map fst r ->
      NoDup (map fst r) ->
      clause.interp (vars_ctx mk (vars_ctx mk' ctx r) r0)
        (mk_clause R (map (fun attr => expr.var (mk' attr)) attrs))
        {| normal_fact.rel := R;
           normal_fact.args := map (fun p => atomic_dvalue (snd p)) r |}.
  Proof.
    intros mk mk' ctx r0 attrs r R Hne Hinj Hattrs Hnd. unfold clause.interp.
    cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args].
    split; [ reflexivity | ].
    subst attrs. apply vars_ctx_interp_other; [ assumption | ].
    apply vars_ctx_interp; assumption.
  Qed.

  (* A lowered set value is the column list of one of the set's rows, and the
     compiler's attribute list for the expression is that row's attributes *)
  Lemma set_value_rows : forall g_sig e t g_str vs,
      type_of_expr g_sig e (TSet t) ->
      sig_wf g_sig -> str_wf g_sig g_str ->
      In vs (lower_value (interp_expr g_str e)) ->
      exists l r,
        interp_expr g_str e = VSet l /\
          In (VRecord r) l /\
          type_of_value (VRecord r) t /\
          Forall (fun v => type_of_value v t) l /\
          vs = map (fun p => atomic_dvalue (snd p)) r /\
          args_of_type (compute_type_of_expr g_sig e) = map fst r /\
          NoDup (map fst r) /\
          type_wf t.
  Proof.
    intros g_sig e t g_str vs Hty Hsig Hstr Hin.
    pose proof (expr_type_sound _ _ _ _ Hty Hsig Hstr) as Hv.
    pose proof (type_of_expr__type_wf _ _ _ Hty Hsig) as Hwf.
    apply type_wf_set_record in Hwf. destruct Hwf as [tl [Heq [Hwfr [Hnd Hat]]]].
    subst t.
    apply type_of_value_set in Hv. destruct Hv as [l [Hl Hall]].
    rewrite Hl in Hin.
    apply (lower_value_set_inv _ _ _ Hall Hat) in Hin.
    destruct Hin as [r [Hr [Hrty Hvs]]].
    pose proof (type_of_value_record_inv _ _ Hrty) as [Hfst _].
    exists l, r.
    split; [ assumption | ]. split; [ assumption | ]. split; [ assumption | ].
    split; [ assumption | ]. split; [ assumption | ].
    split.
    - erewrite compute_type_of_expr_correct by exact Hty.
      cbn [args_of_type]. exact Hfst.
    - split; [ rewrite <- Hfst; assumption | assumption ].
  Qed.

  (* The rows of a set are exactly the lowered values of that set *)
  Lemma row_in_lower_value : forall t l r,
      type_wf t ->
      type_of_value (VRecord r) t ->
      In (VRecord r) l ->
      In (map (fun p => atomic_dvalue (snd p)) r) (lower_value (VSet l)).
  Proof.
    intros t l r Hwf Hty Hin.
    pose proof Hty as Hty'. inversion Hty'; subst.
    apply type_wf_record_atomic in Hwf. destruct Hwf as [Hnd Hat].
    eapply lower_value_set_intro; eassumption.
  Qed.

  Lemma lower_expr'_complete :
    forall g_sig g_str db e,
      sig_wf g_sig -> str_wf g_sig g_str -> db_has_str db g_str ->
      forall t Genv out rls out' vs,
        type_of_expr g_sig e t ->
        lower_expr' g_sig Genv out e = (rls, out') ->
        In vs (lower_value (interp_expr g_str e)) ->
        program.interp (mk_module rls) db (mk_fact (aux_rel out) vs).
  Proof.
    intros g_sig g_str db e Hsig Hstr Hdb.
    induction e as [ a | z | tl0 | r e IHe | e IHe y ps
                   | e1 IHe1 e2 IHe2 x1 x2 ps r | e IHe y r ];
      intros t Genv out rls out' vs Hty Hlow Hin.
    - (* EAtom *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_aexpr _ _ a _ |- _ => rename H into Hta end.
      cbn [lower_expr'] in Hlow.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      cbn [interp_expr] in Hin.
      pose proof (aexpr_type_sound _ _ _ _ Hta Hsig tenv_wf_empty g_str map.empty
                    Hstr (venv_wf_empty _)) as Hv.
      pose proof (type_of_aexpr_atomic _ _ _ _ Hta) as Hat.
      erewrite lower_value_atomic in Hin by eassumption.
      destruct Hin as [ <- | [] ].
      eapply mk_rule_derives_db with (ctx := store_ctx g_str).
      + rewrite <- Hrls. left. reflexivity.
      + unfold clause.interp.
        cbn [mk_rule mk_clause clause.rel clause.args mk_fact
               normal_fact.rel normal_fact.args].
        split; [ reflexivity | ].
        apply Forall2_cons; [ | apply Forall2_nil ].
        eapply lower_aexpr_complete;
          [ exact Hta | apply tenv_extends_empty | eassumption | apply tenv_wf_empty | eassumption
          | apply venv_wf_empty | apply store_ctx_models | apply models_env_empty ].
      + eapply lower_aexpr_hyps_complete;
          [ exact Hta | eassumption | apply store_ctx_models | eassumption ].
    - (* ELoc *)
      pose proof Hty as Hty'. inversion Hty'; subst.
      lazymatch goal with H : nth_error g_sig z = Some _ |- _ => rename H into Hnth end.
      cbn [lower_expr'] in Hlow. injection Hlow as Hrls Hout.
      pose proof Hin as Hin'.
      apply (set_value_rows _ _ _ _ _ Hty Hsig Hstr) in Hin.
      destruct Hin as [l [r [Hl [Hr [Hrty [Hall [Hvs [Hargs [Hnd Hwf]]]]]]]]].
      cbn [interp_expr] in Hl.
      destruct (nth_error g_str z) as [v | ] eqn:Hvnth; [ | discriminate Hl ].
      rewrite Hvs.
      eapply mk_rule_derives_db with (ctx := attrs_ctx map.empty r).
      + rewrite <- Hrls. left. reflexivity.
      + unfold attrs_ctx. apply vars_clause_interp;
          [ apply attr_var_inj | exact Hargs | assumption ].
      + apply Forall_cons; [ | apply Forall_nil ].
        exists {| normal_fact.rel := glob_rel (mut_rel z);
             normal_fact.args := map (fun p => atomic_dvalue (snd p)) r |}.
        split.
        * eapply Hdb; [ exact Hvnth | ].
          rewrite Hl. eapply row_in_lower_value; eassumption.
        * unfold attrs_ctx. apply vars_clause_interp;
            [ apply attr_var_inj | exact Hargs | assumption ].
    - (* EEmptySet *)
      cbn [lower_expr'] in Hlow. injection Hlow as Hrls Hout.
      cbn [interp_expr lower_value flat_map] in Hin. destruct Hin.
    - (* ESetInsert *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      cbn [lower_expr'] in Hlow.
      rewrite (surjective_pairing (lower_rexpr g_sig Genv r)) in Hlow.
      destruct (lower_expr' g_sig Genv (S out) e) as [rls_e out_e] eqn:Ee.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      cbn [interp_expr] in Hin. rewrite Hs in Hin.
      cbn [lower_value] in Hin. rewrite in_flat_map in Hin.
      destruct Hin as [w [Hw Hvs]].
      apply set_insert_incl in Hw.
      destruct Hw as [ -> | Hw ].
      + (* the inserted row *)
        destruct r as [el]. cbn [interp_rexpr] in Hvs.
        apply type_of_rexpr_inv in Hrty.
        destruct Hrty as [tl [Heqt [Hwfr Hcols]]].
        apply type_wf_record_atomic in Hwfr. destruct Hwfr as [Hnd Hat].
        cbn [lower_value] in Hvs. destruct Hvs as [ <- | [] ].
        eapply mk_rule_derives_db with (ctx := store_ctx g_str).
        * rewrite <- Hrls. left. reflexivity.
        * unfold clause.interp.
          cbn [mk_rule mk_clause clause.rel clause.args mk_fact
                 normal_fact.rel normal_fact.args lower_rexpr fst].
          split; [ reflexivity | ].
          eapply lower_rexpr_cols_complete;
            [ exact Hcols | apply tenv_extends_empty | exact Hat | eassumption | apply tenv_wf_empty
            | eassumption | apply venv_wf_empty | apply store_ctx_models
            | apply models_env_empty ].
        * cbn [lower_rexpr snd]. rewrite <- flat_map_concat_map.
          eapply lower_rexpr_cols_hyps;
            [ exact Hcols | eassumption | apply store_ctx_models | eassumption ].
      + (* a row already in the set *)
        assert (Hin_s : In vs (lower_value (interp_expr g_str e)))
          by (rewrite Hs; cbn [lower_value]; rewrite in_flat_map; eauto).
        pose proof (IHe _ _ _ _ _ _ Hety Ee Hin_s) as Hsub.
        apply (set_value_rows _ _ _ _ _ Hety Hsig Hstr) in Hin_s.
        destruct Hin_s as [l0 [r0 [Hl0 [Hr0 [Hr0ty [Hall0 [Hvs0 [Hargs [Hnd Hwf]]]]]]]]].
        rewrite Hvs0.
        eapply mk_rule_derives with (ctx := attrs_ctx map.empty r0)
          (fs := [ {| normal_fact.rel := aux_rel (S out);
                     normal_fact.args := map (fun p => atomic_dvalue (snd p)) r0 |} ]).
        * rewrite <- Hrls. right. left. reflexivity.
        * unfold attrs_ctx. apply vars_clause_interp;
            [ apply attr_var_inj | exact Hargs | assumption ].
        * apply Forall2_cons; [ | apply Forall2_nil ].
          unfold attrs_ctx. apply vars_clause_interp;
            [ apply attr_var_inj | exact Hargs | assumption ].
        * apply Forall_cons; [ | apply Forall_nil ].
          eapply interp_incl; [ | rewrite <- Hvs0; exact Hsub ].
          rewrite <- Hrls. apply incl_tl. apply incl_tl. apply incl_refl.
    - (* EFilter *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      lazymatch goal with H : Forall (fun p => type_of_aexpr _ _ p TBool) ps |- _ =>
        rename H into Hps end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S (S out)) e) as [rls_e out_e] eqn:Ee.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      pose proof Hve as Hve'.
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      cbn [interp_expr] in Hin. rewrite Hs in Hin.
      (* the derived row is one of the rows that pass the filter *)
      assert (Hfilt : In vs (lower_value
                               (interp_expr g_str (EFilter e y ps)))).
      { cbn [interp_expr]. rewrite Hs. exact Hin. }
      pose proof (type_of_expr__type_wf _ _ _ Hety Hsig) as Hwfs.
      pose proof Hwfs as Hwfs'. apply type_wf_set_record in Hwfs'.
      destruct Hwfs' as [tl [-> [Hwfr [Hndt Hat]]]].
      assert (Hallf : Forall (fun v => type_of_value v (TRecord tl))
                        (filter (fun r0 => forallb
                           (fun p => interp_guard g_str (map.put map.empty y r0) p) ps) s))
        by (eapply incl_Forall; [ apply incl_filter | exact Halls ]).
      apply (lower_value_set_inv _ _ _ Hallf Hat) in Hin.
      destruct Hin as [r0 [Hr0 [Hr0ty Hvs0]]].
      apply filter_In in Hr0. destruct Hr0 as [Hr0s Hpred].
      pose proof (type_of_value_record_inv _ _ Hr0ty) as [Hfst _].
      assert (Hargs : args_of_type (compute_type_of_expr g_sig e) = map fst r0).
      { erewrite compute_type_of_expr_correct by exact Hety.
        cbn [args_of_type]. exact Hfst. }
      assert (Helem : compute_elem_type (compute_type_of_expr g_sig e) = TRecord tl).
      { erewrite compute_type_of_expr_correct by exact Hety. reflexivity. }
      assert (Hnd : NoDup (map fst r0)) by (rewrite <- Hfst; assumption).
      assert (Htrue : program.interp (mk_module rls) db
                        (mk_fact (aux_rel (S out)) [DVBool true])).
      { apply true_rule_derives. rewrite <- Hrls. right. left. reflexivity. }
      edestruct guard_hyps_derivable
        with (ctx := row_ctx (store_ctx g_str) y r0)
             (env := map.put map.empty y (VRecord r0))
             (rls := rls)
             (Genv' := map.put Genv y
                         (compute_elem_type (compute_type_of_expr g_sig e)))
        as [fs [Hfs1 Hfs2]];
        [ exact Hps | rewrite Helem; apply tenv_extends_put1 | eassumption
        | apply tenv_wf_step; [ apply tenv_wf_empty | assumption ]
        | eassumption
        | apply venv_wf_step; [ apply venv_wf_empty | exact Hr0ty ]
        | apply row_ctx_models_str, store_ctx_models
        | apply row_ctx_models_env; assumption
        | eassumption
        | exact Hpred
        | exact Htrue
        | ].
      rewrite Hvs0.
      eapply mk_rule_derives with (ctx := row_ctx (store_ctx g_str) y r0)
        (fs := {| normal_fact.rel := aux_rel (S (S out));
                 normal_fact.args := map (fun p => atomic_dvalue (snd p)) r0 |} :: fs).
      + rewrite <- Hrls. left. reflexivity.
      + unfold row_ctx. apply vars_clause_interp;
          [ apply access_var_inj | exact Hargs | assumption ].
      + cbn [app]. apply Forall2_cons.
        * unfold row_ctx. apply vars_clause_interp;
            [ apply access_var_inj | exact Hargs | assumption ].
        * exact Hfs1.
      + apply Forall_cons.
        * eapply interp_incl;
            [ rewrite <- Hrls; apply incl_tl, incl_tl, incl_refl | ].
          eapply IHe; [ exact Hety | exact Ee | ].
          rewrite Hs. eapply row_in_lower_value; eassumption.
        * exact Hfs2.
    - (* EJoin *)
      inversion Hty; subst.
      lazymatch goal with H : x1 <> x2 |- _ => rename H into Hxne end.
      lazymatch goal with H : type_of_expr _ e1 _ |- _ => rename H into Hety1 end.
      lazymatch goal with H : type_of_expr _ e2 _ |- _ => rename H into Hety2 end.
      lazymatch goal with H : Forall (fun p => type_of_aexpr _ _ p TBool) ps |- _ =>
        rename H into Hps end.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S (S out)) e1) as [rls1 out1] eqn:Ee1.
      destruct (lower_expr' g_sig Genv (S out1) e2) as [rls2 out2] eqn:Ee2.
      erewrite (surjective_pairing (lower_rexpr _ _ r)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      (* the two operand sets *)
      pose proof (expr_type_sound _ _ _ _ Hety1 Hsig Hstr) as Hv1.
      pose proof (expr_type_sound _ _ _ _ Hety2 Hsig Hstr) as Hv2.
      apply type_of_value_set in Hv1. destruct Hv1 as [s1 [Hs1 Halls1]].
      apply type_of_value_set in Hv2. destruct Hv2 as [s2 [Hs2 Halls2]].
      cbn [interp_expr] in Hin. rewrite Hs1, Hs2 in Hin.
      apply (in_lower_value_perm _ _ _
               (Permutation.Permutation_sym (Permuted_value_sort _))) in Hin.
      cbn [lower_value] in Hin. rewrite in_flat_map in Hin.
      destruct Hin as [w [Hw Hvs]].
      rewrite in_flat_map in Hw. destruct Hw as [v1 [Hv1 Hw]].
      rewrite in_flat_map in Hw. destruct Hw as [v2 [Hv2 Hw]].
      destruct (forallb (fun p => interp_guard g_str
                    (map.put (map.put map.empty x1 v1) x2 v2) p) ps) eqn:Hpred;
        cbn [In] in Hw; [ | contradiction ].
      destruct Hw as [ <- | [] ].
      cbn [lower_value] in Hvs. destruct Hvs as [ <- | [] ].
      (* both operands are rows *)
      pose proof (type_of_expr__type_wf _ _ _ Hety1 Hsig) as Hwfs1.
      pose proof Hwfs1 as Hwfs1'. apply type_wf_set_record in Hwfs1'.
      destruct Hwfs1' as [tl1 [-> [Hwfr1 [Hndt1 Hat1]]]].
      pose proof (type_of_expr__type_wf _ _ _ Hety2 Hsig) as Hwfs2.
      pose proof Hwfs2 as Hwfs2'. apply type_wf_set_record in Hwfs2'.
      destruct Hwfs2' as [tl2 [-> [Hwfr2 [Hndt2 Hat2]]]].
      pose proof Halls1 as Halls1'. rewrite Forall_forall in Halls1'.
      pose proof (Halls1' _ Hv1) as Hv1ty.
      pose proof Halls2 as Halls2'. rewrite Forall_forall in Halls2'.
      pose proof (Halls2' _ Hv2) as Hv2ty.
      pose proof Hv1ty as Hv1ty'. pose proof Hv2ty as Hv2ty'.
      apply type_of_value_record in Hv1ty'.
      destruct Hv1ty' as [rv1 [Heqv1 [Hfst1 Hcols1]]].
      apply type_of_value_record in Hv2ty'.
      destruct Hv2ty' as [rv2 [Heqv2 [Hfst2 Hcols2]]].
      subst v1 v2.
      assert (Hargs1 : args_of_type (compute_type_of_expr g_sig e1) = map fst rv1)
        by (erewrite compute_type_of_expr_correct by exact Hety1;
            cbn [args_of_type]; exact Hfst1).
      assert (Hargs2 : args_of_type (compute_type_of_expr g_sig e2) = map fst rv2)
        by (erewrite compute_type_of_expr_correct by exact Hety2;
            cbn [args_of_type]; exact Hfst2).
      assert (Helem1 : compute_elem_type (compute_type_of_expr g_sig e1) = TRecord tl1)
        by (erewrite compute_type_of_expr_correct by exact Hety1; reflexivity).
      assert (Helem2 : compute_elem_type (compute_type_of_expr g_sig e2) = TRecord tl2)
        by (erewrite compute_type_of_expr_correct by exact Hety2; reflexivity).
      assert (Hnd1 : NoDup (map fst rv1)) by (rewrite <- Hfst1; assumption).
      assert (Hnd2 : NoDup (map fst rv2)) by (rewrite <- Hfst2; assumption).
      (* the record built by the join *)
      destruct r as [el].
      apply type_of_rexpr_inv in Hrty.
      destruct Hrty as [tlr [Heqr [Hwfrr Hcolsr]]].
      apply type_wf_record_atomic in Hwfrr. destruct Hwfrr as [Hndr Hatr].
      assert (Htenv : tenv_wf (map.put (map.put map.empty x1 (TRecord tl1))
                                 x2 (TRecord tl2)))
        by (apply tenv_wf_step; [ apply tenv_wf_step;
              [ apply tenv_wf_empty | assumption ] | assumption ]).
      assert (Hvenv : venv_wf (map.put (map.put map.empty x1 (TRecord tl1))
                                 x2 (TRecord tl2))
                        (map.put (map.put map.empty x1 (VRecord rv1))
                           x2 (VRecord rv2)))
        by (apply venv_wf_step; [ apply venv_wf_step;
              [ apply venv_wf_empty | exact Hv1ty ] | exact Hv2ty ]).
      assert (Hms : models_str (row_ctx (row_ctx (store_ctx g_str) x2 rv2) x1 rv1)
                      g_str)
        by (apply row_ctx_models_str, row_ctx_models_str, store_ctx_models).
      assert (Hme : models_env (row_ctx (row_ctx (store_ctx g_str) x2 rv2) x1 rv1)
                      (map.put (map.put map.empty x1 (VRecord rv1))
                         x2 (VRecord rv2)))
        by (apply row_ctx_models_env2; assumption).
      assert (Htrue : program.interp (mk_module rls) db
                        (mk_fact (aux_rel (S out)) [DVBool true])).
      { apply true_rule_derives. rewrite <- Hrls. right. left. reflexivity. }
      edestruct guard_hyps_derivable
        with (ctx := row_ctx (row_ctx (store_ctx g_str) x2 rv2) x1 rv1)
             (env := map.put (map.put map.empty x1 (VRecord rv1))
                       x2 (VRecord rv2))
             (rls := rls)
             (Genv' := map.put (map.put Genv x1
                          (compute_elem_type (compute_type_of_expr g_sig e1))) x2
                          (compute_elem_type (compute_type_of_expr g_sig e2)))
        as [fs [Hfs1 Hfs2]];
        [ exact Hps
        | rewrite Helem1, Helem2; apply tenv_extends_put2
        | eassumption | exact Htenv | eassumption | exact Hvenv
        | exact Hms | exact Hme | eassumption | exact Hpred | exact Htrue | ].
      edestruct clauses_hold_facts
        with (ctx := row_ctx (row_ctx (store_ctx g_str) x2 rv2) x1 rv1)
             (cs := snd (lower_rexpr g_sig (map.put (map.put Genv x1 (compute_elem_type (compute_type_of_expr g_sig e1)))
                            x2 (compute_elem_type (compute_type_of_expr g_sig e2))) (RRecord el)))
        as [fs0 [Hfs01 Hfs02]].
      { rewrite lower_rexpr_concat.
        eapply lower_rexpr_cols_hyps;
          [ exact Hcolsr | eassumption | exact Hms | eassumption ]. }
      eapply mk_rule_derives
        with (ctx := row_ctx (row_ctx (store_ctx g_str) x2 rv2) x1 rv1)
             (fs := {| normal_fact.rel := aux_rel (S (S out));
                      normal_fact.args :=
                        map (fun p => atomic_dvalue (snd p)) rv1 |}
                      :: {| normal_fact.rel := aux_rel (S out1);
                           normal_fact.args :=
                             map (fun p => atomic_dvalue (snd p)) rv2 |}
                      :: fs ++ fs0).
      + rewrite <- Hrls. left. reflexivity.
      + unfold clause.interp.
        cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args
               lower_rexpr fst].
        split; [ reflexivity | ].
        cbn [interp_rexpr].
        eapply lower_rexpr_cols_complete;
          [ exact Hcolsr | rewrite Helem1, Helem2; apply tenv_extends_put2
          | exact Hatr | eassumption | exact Htenv
          | eassumption | exact Hvenv | exact Hms | exact Hme ].
      + cbn [app]. apply Forall2_cons.
        * unfold row_ctx. apply vars_clause_interp;
            [ apply access_var_inj | exact Hargs1 | assumption ].
        * apply Forall2_cons.
          -- unfold row_ctx. apply vars_clause_interp_other;
               [ intros a b Heq; injection Heq as Heq; contradiction
               | apply access_var_inj | exact Hargs2 | assumption ].
          -- apply Forall2_app; [ exact Hfs1 | exact Hfs01 ].
      + apply Forall_cons.
        * eapply interp_incl;
            [ rewrite <- Hrls; apply incl_tl, incl_tl, incl_appl, incl_refl | ].
          eapply IHe1; [ exact Hety1 | exact Ee1 | ].
          rewrite Hs1. exact (row_in_lower_value _ _ _ Hwfr1 Hv1ty Hv1).
        * apply Forall_cons.
          -- eapply interp_incl;
               [ rewrite <- Hrls; apply incl_tl, incl_tl, incl_appr, incl_refl | ].
             eapply IHe2; [ exact Hety2 | exact Ee2 | ].
             rewrite Hs2. exact (row_in_lower_value _ _ _ Hwfr2 Hv2ty Hv2).
          -- rewrite Forall_app. split; [ exact Hfs2 | ].
             eapply Forall_impl; [ | exact Hfs02 ].
             intros nf0 H0. apply pftree.leaf. exact H0.
    - (* EProj *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S out) e) as [rls_e out_e] eqn:Ee.
      erewrite (surjective_pairing (lower_rexpr _ _ r)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      cbn [interp_expr] in Hin. rewrite Hs in Hin.
      apply (in_lower_value_perm _ _ _
               (Permutation.Permutation_sym (Permuted_value_sort _))) in Hin.
      cbn [lower_value] in Hin. rewrite in_flat_map in Hin.
      destruct Hin as [w [Hw Hvs]].
      rewrite in_map_iff in Hw. destruct Hw as [v0 [Heqw Hv0]].
      subst w. cbn [lower_value] in Hvs. destruct Hvs as [ <- | [] ].
      pose proof (type_of_expr__type_wf _ _ _ Hety Hsig) as Hwfs.
      pose proof Hwfs as Hwfs'. apply type_wf_set_record in Hwfs'.
      destruct Hwfs' as [tl [-> [Hwfr [Hndt Hat]]]].
      pose proof Halls as Halls'. rewrite Forall_forall in Halls'.
      pose proof (Halls' _ Hv0) as Hv0ty.
      pose proof Hv0ty as Hv0ty'. apply type_of_value_record in Hv0ty'.
      destruct Hv0ty' as [rv [Heqv [Hfst Hcols0]]]. subst v0.
      assert (Hargs : args_of_type (compute_type_of_expr g_sig e) = map fst rv)
        by (erewrite compute_type_of_expr_correct by exact Hety;
            cbn [args_of_type]; exact Hfst).
      assert (Hnd : NoDup (map fst rv)) by (rewrite <- Hfst; assumption).
      destruct r as [el].
      apply type_of_rexpr_inv in Hrty.
      destruct Hrty as [tlr [Heqr [Hwfrr Hcolsr]]].
      apply type_wf_record_atomic in Hwfrr. destruct Hwfrr as [Hndr Hatr].
      assert (Htenv : tenv_wf (map.put map.empty y (TRecord tl)))
        by (apply tenv_wf_step; [ apply tenv_wf_empty | assumption ]).
      assert (Hvenv : venv_wf (map.put map.empty y (TRecord tl))
                        (map.put map.empty y (VRecord rv)))
        by (apply venv_wf_step; [ apply venv_wf_empty | exact Hv0ty ]).
      assert (Hms : models_str (row_ctx (store_ctx g_str) y rv) g_str)
        by (apply row_ctx_models_str, store_ctx_models).
      assert (Hme : models_env (row_ctx (store_ctx g_str) y rv)
                      (map.put map.empty y (VRecord rv)))
        by (apply row_ctx_models_env; assumption).
      edestruct clauses_hold_facts
        with (ctx := row_ctx (store_ctx g_str) y rv)
             (cs := snd (lower_rexpr g_sig
                           (map.put Genv y (compute_elem_type (compute_type_of_expr g_sig e)))
                           (RRecord el)))
        as [fs0 [Hfs01 Hfs02]].
      { rewrite lower_rexpr_concat.
        eapply lower_rexpr_cols_hyps;
          [ exact Hcolsr | eassumption | exact Hms | eassumption ]. }
      eapply mk_rule_derives
        with (ctx := row_ctx (store_ctx g_str) y rv)
             (fs := {| normal_fact.rel := aux_rel (S out);
                      normal_fact.args :=
                        map (fun p => atomic_dvalue (snd p)) rv |} :: fs0).
      + rewrite <- Hrls. left. reflexivity.
      + unfold clause.interp.
        cbn [mk_clause clause.rel clause.args normal_fact.rel normal_fact.args
               lower_rexpr fst].
        split; [ reflexivity | ].
        cbn [interp_rexpr].
        eapply lower_rexpr_cols_complete;
          [ exact Hcolsr
          | erewrite compute_type_of_expr_correct by exact Hety; apply tenv_extends_put1
          | exact Hatr | eassumption | exact Htenv
          | eassumption | exact Hvenv | exact Hms | exact Hme ].
      + cbn [app]. apply Forall2_cons; [ | exact Hfs01 ].
        unfold row_ctx. apply vars_clause_interp;
          [ apply access_var_inj | exact Hargs | assumption ].
      + apply Forall_cons.
        * eapply interp_incl; [ rewrite <- Hrls; apply incl_tl, incl_refl | ].
          eapply IHe; [ exact Hety | exact Ee | ].
          rewrite Hs. exact (row_in_lower_value _ _ _ Hwfr Hv0ty Hv0).
        * eapply Forall_impl; [ | exact Hfs02 ].
          intros nf0 H0. apply pftree.leaf. exact H0.
  Qed.

  (* ===== Which relations a rule may mention ===== *)

  Definition clause_in_range (n1 n2 : nat) (c : clause) : Prop :=
    match c.(clause.rel) with
    | aux_rel a => n1 <= a /\ a < n2
    | glob_rel _ => True
    end.

  Definition hyps_in_range (n1 n2 : nat) (rl : rule) : Prop :=
    match rl with
    | rule.impl _ hyps => Forall (clause_in_range n1 n2) hyps
    | _ => False
    end.

  Definition concl_is_aux (rl : rule) : Prop :=
    match rl with
    | rule.impl [ c ] _ =>
        match c.(clause.rel) with
        | aux_rel _ => True
        | glob_rel _ => False
        end
    | _ => False
    end.

  Lemma concl_in_range_is_aux : forall n1 n2 rl,
      concl_in_range n1 n2 rl -> concl_is_aux rl.
  Proof.
    intros n1 n2 rl H. unfold concl_in_range, concl_is_aux in *.
    destruct rl as [concls hyps | ]; [ | contradiction ].
    destruct concls as [ | c [ | ] ]; try contradiction.
    destruct (clause.rel c); [ contradiction | exact I ].
  Qed.

  Lemma hyps_in_range_weaken : forall n1 n2 n1' n2' rls,
      Forall (hyps_in_range n1' n2') rls ->
      n1 <= n1' -> n2' <= n2 ->
      Forall (hyps_in_range n1 n2) rls.
  Proof.
    intros n1 n2 n1' n2' rls H H1 H2.
    eapply Forall_impl; [ | exact H ].
    intros rl Hrl. unfold hyps_in_range in *.
    destruct rl as [concls hyps | ]; [ | contradiction ].
    eapply Forall_impl; [ | exact Hrl ].
    intros c Hc. unfold clause_in_range in *.
    destruct (clause.rel c); [ exact I | ]. intuition lia.
  Qed.

  Lemma lower_aexpr_hyps_range : forall g_sig Genv a n1 n2,
      Forall (clause_in_range n1 n2) (snd (lower_aexpr g_sig Genv a)).
  Proof.
    intros g_sig Genv a. induction a; intros n1 n2; cbn [lower_aexpr snd];
      try (apply Forall_nil; fail).
    - (* ALoc *) apply Forall_cons; [ exact I | apply Forall_nil ].
    - (* ANot *) rewrite (surjective_pairing (lower_aexpr g_sig Genv a)). apply IHa.
    - (* AAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* APlus *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWAdd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWSub *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWMul *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWAnd *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWOr *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWXor *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AStringConcat *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AStringLength *) rewrite (surjective_pairing (lower_aexpr g_sig Genv a)). apply IHa.
    - (* ALt *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AWLtu *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
    - (* AEq *)
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; [ apply IHa1 | apply IHa2 ].
  Qed.

  Lemma lower_rexpr_hyps_range : forall g_sig Genv r n1 n2,
      Forall (clause_in_range n1 n2) (snd (lower_rexpr g_sig Genv r)).
  Proof.
    intros g_sig Genv r n1 n2. rewrite lower_rexpr_concat.
    destruct r as [l]. induction (record_sort l) as [ | [attr a] l0 IH ];
      cbn [flat_map]; [ apply Forall_nil | ].
    rewrite Forall_app. split; [ apply lower_aexpr_hyps_range | exact IH ].
  Qed.

  Lemma guard_clauses_range : forall g_sig Genv ps n1 n2 t_out,
      n1 <= t_out -> t_out < n2 ->
      Forall (clause_in_range n1 n2)
        (flat_map (fun '(p', hyps) => [mk_clause (aux_rel t_out) [p']] ++ hyps)
           (map (lower_aexpr g_sig Genv) ps)).
  Proof.
    intros g_sig Genv ps n1 n2 t_out H1 H2.
    induction ps as [ | p ps IH ]; cbn [map flat_map]; [ apply Forall_nil | ].
    rewrite (surjective_pairing (lower_aexpr g_sig Genv p)). cbn [app].
    apply Forall_cons; [ cbn; lia | ].
    rewrite Forall_app. split; [ apply lower_aexpr_hyps_range | exact IH ].
  Qed.

  Lemma lower_expr'_hyps_namespace : forall g_sig e Genv n1 rls n2,
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      Forall (hyps_in_range n1 n2) rls.
  Proof.
    intros g_sig e; revert g_sig.
    induction e; cbn; intros g_sig Genv n1 rls n2 H;
      repeat (destruct_match_hyp; []); invert_pair.
    - (* EAtom *)
      apply Forall_cons; [ | apply Forall_nil ].
      cbn [hyps_in_range mk_rule].
      lazymatch goal with E : lower_aexpr ?g ?G a = _ |- _ =>
        pose proof (lower_aexpr_hyps_range g G a n1 (S n1)) as Hr; rewrite E in Hr end.
      exact Hr.
    - (* ELoc *)
      apply Forall_cons; [ | apply Forall_nil ].
      cbn [hyps_in_range mk_rule]. apply Forall_cons; [ exact I | apply Forall_nil ].
    - (* EEmptySet *) apply Forall_nil.
    - (* ESetInsert *)
      lazymatch goal with E: lower_expr' _ _ (S n1) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      apply Forall_cons.
      { cbn [hyps_in_range mk_rule].
        lazymatch goal with E : lower_rexpr ?g ?G r = _ |- _ =>
          pose proof (lower_rexpr_hyps_range g G r n1 n2) as Hr; rewrite E in Hr end.
        exact Hr. }
      apply Forall_cons.
      { cbn [hyps_in_range mk_rule].
        apply Forall_cons; [ cbn; lia | apply Forall_nil ]. }
      eapply hyps_in_range_weaken; [ eassumption | lia | lia ].
    - (* EFilter *)
      lazymatch goal with E: lower_expr' _ _ (S (S n1)) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      apply Forall_cons.
      { cbn [hyps_in_range mk_rule].
        apply Forall_cons; [ cbn; lia | apply guard_clauses_range; lia ]. }
      apply Forall_cons; [ cbn [hyps_in_range mk_rule]; apply Forall_nil | ].
      eapply hyps_in_range_weaken; [ eassumption | lia | lia ].
    - (* EJoin *)
      lazymatch goal with E: lower_expr' _ _ (S (S n1)) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt1;
        apply IHe1 in E end.
      lazymatch goal with E: lower_expr' _ _ (S ?m) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt2;
        apply IHe2 in E end.
      apply Forall_cons.
      { cbn [hyps_in_range mk_rule].
        apply Forall_cons; [ cbn; lia | ].
        apply Forall_cons; [ cbn; lia | ].
        rewrite Forall_app. split; [ apply guard_clauses_range; lia | ].
        lazymatch goal with E : lower_rexpr ?g ?G r = _ |- _ =>
          pose proof (lower_rexpr_hyps_range g G r n1 n2) as Hr; rewrite E in Hr end.
        exact Hr. }
      apply Forall_cons; [ cbn [hyps_in_range mk_rule]; apply Forall_nil | ].
      rewrite Forall_app. split;
        eapply hyps_in_range_weaken; [ eassumption | lia | lia | eassumption | lia | lia ].
    - (* EProj *)
      lazymatch goal with E: lower_expr' _ _ (S n1) _ = _ |- _ =>
        pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ E) as Hlt;
        apply IHe in E end.
      apply Forall_cons.
      { cbn [hyps_in_range mk_rule].
        apply Forall_cons; [ cbn; lia | ].
        lazymatch goal with E : lower_rexpr ?g ?G r = _ |- _ =>
          pose proof (lower_rexpr_hyps_range g G r n1 n2) as Hr; rewrite E in Hr end.
        exact Hr. }
      eapply hyps_in_range_weaken; [ eassumption | lia | lia ].
  Qed.

  (* ===== Restricting a derivation to a sub-module ===== *)

  Lemma glob_aux_disj_ir : forall g a,
      @eq Intermediate.rel (glob_rel g) (aux_rel a) -> False.
  Proof. intros g a H. discriminate H. Qed.

  Lemma nth_error_map_inv : forall A B (f : A -> B) l n b,
      nth_error (map f l) n = Some b ->
      exists a, nth_error l n = Some a /\ b = f a.
  Proof.
    intros A B f l n b H. rewrite nth_error_map in H.
    destruct (nth_error l n) as [a | ] eqn:E; cbn [option_map] in H;
      [ | discriminate ].
    injection H as <-. eauto.
  Qed.

  Lemma glob_rel_inj_ir : forall g g',
      @eq Intermediate.rel (glob_rel g) (glob_rel g') -> g = g'.
  Proof. intros g g' H. injection H as H. assumption. Qed.

  Lemma mk_fact_inj_ir : forall R1 a1 R2 a2,
      @eq fact (mk_fact R1 a1) (mk_fact R2 a2) -> R1 = R2 /\ a1 = a2.
  Proof.
    intros R1 a1 R2 a2 H. unfold mk_fact in H. injection H as H1 H2. auto.
  Qed.

  Definition restricted (rls_sub : list rule) (db : fact -> Prop) (n1 n2 : nat)
    (nf : normal_fact) : Prop :=
    (forall g, nf.(normal_fact.rel) = glob_rel g -> db (fact.normal nf)) /\
      (forall a, nf.(normal_fact.rel) = aux_rel a -> n1 <= a -> a < n2 ->
            program.interp (mk_module rls_sub) db (fact.normal nf)).

  Lemma restrict_hyp_facts :
    forall (ctx : context) (rls_sub : list rule) db n1 n2 hyps0 fs,
      Forall2 (clause.interp ctx) hyps0 fs ->
      Forall (clause_in_range n1 n2) hyps0 ->
      Forall (restricted rls_sub db n1 n2) fs ->
      Forall (fun nf0 => program.interp (mk_module rls_sub) db (fact.normal nf0)) fs.
  Proof.
    intros ctx rls_sub db n1 n2 hyps0 fs H.
    induction H as [ | c nf hyps0' fs' Hc Hall IH ]; intros Hr HR;
      [ apply Forall_nil | ].
    apply Forall_cons.
    - pose proof (Forall_inv Hr) as Hcr.
      pose proof (Forall_inv HR) as [Hglob Haux].
      unfold clause_in_range in Hcr.
      destruct Hc as [Hrel _].
      destruct c as [crel cargs]. cbn [clause.rel] in Hcr, Hrel.
      destruct crel as [ g0 | a0 ].
      + apply pftree.leaf. eapply Hglob. symmetry. exact Hrel.
      + eapply Haux; [ symmetry; exact Hrel | apply Hcr | apply Hcr ].
    - apply IH; [ exact (Forall_inv_tail Hr) | exact (Forall_inv_tail HR) ].
  Qed.

  Lemma interp_restrict : forall (rls rls_sub : list rule) db n1 n2,
      Forall concl_is_aux rls ->
      (forall rl, In rl rls -> concl_in_range n1 n2 rl -> In rl rls_sub) ->
      Forall (hyps_in_range n1 n2) rls_sub ->
      forall f, program.interp (mk_module rls) db f ->
        match f with
        | fact.normal nf => restricted rls_sub db n1 n2 nf
        | fact.meta _ => True
        end.
  Proof.
    intros rls rls_sub db n1 n2 Haux Hsub Hhyps f Hd.
    induction Hd as [ f0 Hq | f0 l Hstep Hall IH ].
    - (* a fact of the database *)
      destruct f0 as [nf0 | mf0]; [ | exact I ].
      split.
      + intros g Hg. exact Hq.
      + intros a Ha H1 H2. apply pftree.leaf. exact Hq.
    - (* a rule fired *)
      inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst; [ | exact I ].
      cbn [mk_module program.rules] in Hex. rewrite Exists_exists in Hex.
      destruct Hex as [rl [Hin Hi]].
      pose proof Haux as Haux'. rewrite Forall_forall in Haux'.
      pose proof (Haux' _ Hin) as Hauxrl. unfold concl_is_aux in Hauxrl.
      destruct rl as [concls hyps0 | ]; [ | contradiction ].
      destruct concls as [ | c [ | ] ]; try contradiction.
      destruct (clause.rel c) as [ g0 | a0 ] eqn:Ec; [ contradiction | ].
      inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hhyps2 Heq1 Heq2 | ]; subst.
      inversion Hconcl as [? ? Hc | ? ? Hc]; subst;
        [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
      pose proof Hc as Hc'. destruct Hc' as [Hrel Hargs].
      assert (Hnfrel : normal_fact.rel nf = aux_rel a0)
        by (etransitivity; [ symmetry; exact Hrel | exact Ec ]).
      split.
      + intros g Hg. exfalso. eapply glob_aux_disj_ir.
        etransitivity; [ symmetry; exact Hg | exact Hnfrel ].
      + intros a Ha H1 H2.
        assert (a = a0) by (apply aux_rel_inj; etransitivity;
                            [ symmetry; exact Ha | exact Hnfrel ]).
        subst a.
        assert (Hinsub : In (rule.impl [ c ] hyps0) rls_sub).
        { apply Hsub; [ assumption | ].
          unfold concl_in_range. rewrite Ec. split; assumption. }
        pose proof Hhyps as Hhyps'. rewrite Forall_forall in Hhyps'.
        pose proof (Hhyps' _ Hinsub) as Hrange. cbn [hyps_in_range] in Hrange.
        eapply pftree.step with (l := map fact.normal fs).
        * apply program.rule_step. cbn [mk_module program.rules].
          rewrite Exists_exists. exists (rule.impl [ c ] hyps0).
          split; [ assumption | ].
          apply rule.interp_impl with (ctx := ctx);
            [ apply Exists_cons_hd; exact Hc | exact Hhyps2 ].
        * rewrite Forall_map.
          eapply restrict_hyp_facts; [ exact Hhyps2 | exact Hrange | ].
          rewrite Forall_map in IH. exact IH.
  Qed.

  (* ===== Inverting a module derivation ===== *)

  Definition clause_is_glob (c : clause) : Prop :=
    match c.(clause.rel) with
    | glob_rel _ => True
    | aux_rel _ => False
    end.

  Lemma clause_is_glob_in_range : forall n1 n2 c,
      clause_is_glob c -> clause_in_range n1 n2 c.
  Proof.
    intros n1 n2 c H. unfold clause_is_glob, clause_in_range in *.
    destruct (clause.rel c); [ exact I | contradiction ].
  Qed.

  Lemma lower_aexpr_hyps_glob : forall g_sig Genv a,
      Forall clause_is_glob (snd (lower_aexpr g_sig Genv a)).
  Proof.
    intros g_sig Genv a. induction a; cbn [lower_aexpr snd]; try (apply Forall_nil; fail).
    - apply Forall_cons; [ exact I | apply Forall_nil ].
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a)). apply IHa.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a)). apply IHa.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
    - rewrite (surjective_pairing (lower_aexpr g_sig Genv a1)),
        (surjective_pairing (lower_aexpr g_sig Genv a2)); cbn [snd].
      rewrite Forall_app. split; assumption.
  Qed.

  Lemma lower_rexpr_hyps_glob : forall g_sig Genv r,
      Forall clause_is_glob (snd (lower_rexpr g_sig Genv r)).
  Proof.
    intros g_sig Genv r. rewrite lower_rexpr_concat.
    destruct r as [l]. induction (record_sort l) as [ | [attr a] l0 IH ];
      cbn [flat_map]; [ apply Forall_nil | ].
    rewrite Forall_app. split; [ apply lower_aexpr_hyps_glob | exact IH ].
  Qed.

  Definition db_only_glob (db : fact -> Prop) : Prop :=
    forall nf, db (fact.normal nf) -> exists g, nf.(normal_fact.rel) = glob_rel g.

  Lemma glob_fact_in_db : forall (rls : list rule) db nf g,
      Forall concl_is_aux rls ->
      nf.(normal_fact.rel) = glob_rel g ->
      program.interp (mk_module rls) db (fact.normal nf) ->
      db (fact.normal nf).
  Proof.
    intros rls db nf g Haux Hrel Hd.
    apply pftree.invert in Hd. destruct Hd as [ Hq | [l [Hstep Hall]] ];
      [ exact Hq | ].
    exfalso.
    inversion Hstep as [nf0 hyps Hex Heqf | mf hyps Hex Heqf]; subst.
    cbn [mk_module program.rules] in Hex. rewrite Exists_exists in Hex.
    destruct Hex as [rl [Hin Hi]].
    rewrite Forall_forall in Haux. pose proof (Haux _ Hin) as Hauxrl.
    unfold concl_is_aux in Hauxrl.
    destruct rl as [concls hyps0 | ]; [ | contradiction ].
    destruct concls as [ | c [ | ] ]; try contradiction.
    destruct c as [crel cargs]. cbn [clause.rel] in Hauxrl.
    destruct crel as [ g0 | a0 ]; [ contradiction | ].
    inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hhyps2 Heq1 Heq2 | ]; subst.
    inversion Hconcl as [? ? Hc | ? ? Hc]; subst;
      [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
    destruct Hc as [Hrel2 _]. cbn [clause.rel] in Hrel2.
    eapply glob_aux_disj_ir.
    etransitivity; [ symmetry; exact Hrel | symmetry; exact Hrel2 ].
  Qed.

  Lemma glob_clauses_hold : forall (rls : list rule) db ctx hyps fs,
      Forall concl_is_aux rls ->
      Forall clause_is_glob hyps ->
      Forall2 (clause.interp ctx) hyps fs ->
      Forall (fun nf => program.interp (mk_module rls) db (fact.normal nf)) fs ->
      clauses_hold ctx db hyps.
  Proof.
    intros rls db ctx hyps fs Haux Hglob Hf2.
    unfold clauses_hold. induction Hf2 as [ | c nf hyps' fs' Hc Hall IH ];
      intros Hfs; [ apply Forall_nil | ].
    apply Forall_cons.
    - exists nf. split; [ | exact Hc ].
      pose proof (Forall_inv Hglob) as Hc0.
      pose proof (Forall_inv Hfs) as Hnf.
      destruct Hc as [Hrel _].
      destruct c as [crel cargs]. cbn [clause.rel] in Hc0, Hrel.
      destruct crel as [ g0 | a0 ]; [ | contradiction ].
      eapply glob_fact_in_db; [ exact Haux | symmetry; exact Hrel | exact Hnf ].
    - apply IH; [ exact (Forall_inv_tail Hglob) | exact (Forall_inv_tail Hfs) ].
  Qed.

  Lemma derives_aux_inv : forall (rls : list rule) db out vs,
      Forall concl_is_aux rls ->
      db_only_glob db ->
      program.interp (mk_module rls) db (mk_fact (aux_rel out) vs) ->
      exists c hyps ctx fs,
        In (mk_rule c hyps) rls /\
          c.(clause.rel) = aux_rel out /\
          Forall2 (expr.interp ctx) c.(clause.args) vs /\
          Forall2 (clause.interp ctx) hyps fs /\
          Forall (fun nf => program.interp (mk_module rls) db (fact.normal nf)) fs.
  Proof.
    intros rls db out vs Haux Hglob Hd.
    apply pftree.invert in Hd. destruct Hd as [ Hq | [l [Hstep Hall]] ].
    - exfalso. apply Hglob in Hq. destruct Hq as [g Hg].
      cbn [normal_fact.rel] in Hg. eapply glob_aux_disj_ir. symmetry. exact Hg.
    - inversion Hstep as [nf hyps Hex Heqf | mf hyps Hex Heqf]; subst.
      cbn [mk_module program.rules] in Hex. rewrite Exists_exists in Hex.
      destruct Hex as [rl [Hin Hi]].
      pose proof Haux as Haux'. rewrite Forall_forall in Haux'.
      pose proof (Haux' _ Hin) as Hauxrl. unfold concl_is_aux in Hauxrl.
      destruct rl as [concls hyps0 | ]; [ | contradiction ].
      destruct concls as [ | c [ | ] ]; try contradiction.
      inversion Hi as [concls' hyps' ctx nf' fs Hconcl Hhyps2 Heq1 Heq2 | ]; subst.
      inversion Hconcl as [? ? Hc | ? ? Hc]; subst;
        [ | lazymatch goal with He : Exists _ [] |- _ => inversion He end ].
      destruct Hc as [Hrel Hargs].
      cbn [mk_fact normal_fact.rel normal_fact.args] in Hrel, Hargs.
      exists c, hyps0, ctx, fs.
      split; [ exact Hin | ]. split; [ exact Hrel | ]. split; [ exact Hargs | ].
      split; [ exact Hhyps2 | ].
      rewrite Forall_map in Hall. exact Hall.
  Qed.

  Lemma sub_rule_concl_range : forall g_sig e Genv n1 rls n2 c hyps a,
      lower_expr' g_sig Genv n1 e = (rls, n2) ->
      In (mk_rule c hyps) rls ->
      c.(clause.rel) = aux_rel a ->
      n1 <= a /\ a < n2.
  Proof.
    intros g_sig e Genv n1 rls n2 c hyps a Hlow Hin Hrel.
    pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ Hlow) as Hns.
    rewrite Forall_forall in Hns. pose proof (Hns _ Hin) as Hr.
    unfold concl_in_range, mk_rule in Hr.
    destruct c as [crel cargs]. cbn [clause.rel] in Hrel, Hr.
    subst crel. exact Hr.
  Qed.

  (* ===== Set insertion ===== *)

  Lemma set_insert_in : forall l v, In v (set_insert v l).
  Proof.
    induction l as [ | v' l IH ]; cbn; intros v; [ auto | ].
    destruct (value_ltb v v'); [ left; reflexivity | ].
    destruct (value_eqb v v') eqn:E.
    - apply value_eqb_eq in E. subst v'. left. reflexivity.
    - right. apply IH.
  Qed.

  Lemma set_insert_keeps : forall l v w, In w l -> In w (set_insert v l).
  Proof.
    induction l as [ | v' l IH ]; cbn; intros v w H; [ contradiction | ].
    destruct (value_ltb v v'); [ right; exact H | ].
    destruct (value_eqb v v') eqn:E; [ exact H | ].
    destruct H as [ -> | H ]; [ left; reflexivity | right; apply IH; exact H ].
  Qed.

  (* ===== Reading a row out of the context ===== *)

  Lemma row_interp_get : forall (ctx : context) x r attr v,
      access_record r attr = Success v ->
      Forall2 (expr.interp ctx)
        (map (fun a => expr.var (access_var x a)) (map fst r))
        (map (fun p => atomic_dvalue (snd p)) r) ->
      map.get ctx (access_var x attr) = Some (atomic_dvalue v).
  Proof.
    induction r as [ | [a v0] r IH ]; cbn [map fst snd access_record];
      intros attr v Hacc Hf2; [ discriminate | ].
    inversion Hf2 as [ | ? w ? ws Hw Hws ]; subst.
    destruct (String.eqb attr a) eqn:E.
    - apply String.eqb_eq in E. subst a. injection Hacc as <-.
      inversion Hw; subst. assumption.
    - eapply IH; eassumption.
  Qed.

  Lemma row_clause_models_env : forall (ctx : context) x r,
      Forall2 (expr.interp ctx)
        (map (fun a => expr.var (access_var x a)) (map fst r))
        (map (fun p => atomic_dvalue (snd p)) r) ->
      models_env ctx (map.put map.empty x (VRecord r)).
  Proof.
    intros ctx x r Hf2 y r0 attr v dv Hget Hacc Hlow.
    apply lower_atomic_value_single_inv in Hlow. subst dv.
    destruct (String.eqb y x) eqn:Ey.
    - apply String.eqb_eq in Ey. subst y.
      rewrite map.get_put_same in Hget. injection Hget as <-.
      eapply row_interp_get; eassumption.
    - rewrite map.get_put_diff in Hget
        by (intros Heq; subst; rewrite String.eqb_refl in Ey; discriminate).
      rewrite map.get_empty in Hget. discriminate.
  Qed.

  Lemma row_clauses_models_env2 : forall (ctx : context) x1 r1 x2 r2,
      x1 <> x2 ->
      Forall2 (expr.interp ctx)
        (map (fun a => expr.var (access_var x1 a)) (map fst r1))
        (map (fun p => atomic_dvalue (snd p)) r1) ->
      Forall2 (expr.interp ctx)
        (map (fun a => expr.var (access_var x2 a)) (map fst r2))
        (map (fun p => atomic_dvalue (snd p)) r2) ->
      models_env ctx (map.put (map.put map.empty x1 (VRecord r1)) x2 (VRecord r2)).
  Proof.
    intros ctx x1 r1 x2 r2 Hne Hf1 Hf2 y r0 attr v dv Hget Hacc Hlow.
    apply lower_atomic_value_single_inv in Hlow. subst dv.
    destruct (String.eqb y x2) eqn:E2.
    - apply String.eqb_eq in E2. subst y.
      rewrite map.get_put_same in Hget. injection Hget as <-.
      eapply row_interp_get; eassumption.
    - rewrite map.get_put_diff in Hget
        by (intros Heq; subst; rewrite String.eqb_refl in E2; discriminate).
      destruct (String.eqb y x1) eqn:E1.
      + apply String.eqb_eq in E1. subst y.
        rewrite map.get_put_same in Hget. injection Hget as <-.
        eapply row_interp_get; eassumption.
      + rewrite map.get_put_diff in Hget
          by (intros Heq; subst; rewrite String.eqb_refl in E1; discriminate).
        rewrite map.get_empty in Hget. discriminate.
  Qed.

  Lemma interp_blit_inv : forall (ctx : context) b w,
      expr.interp ctx (expr.app (fnB (fn_BLit b)) []) w -> w = DVBool b.
  Proof.
    intros ctx b w H. apply interp_app_inv in H. destruct H as [ws [Hws Hfn]].
    inversion Hws; subst. cbn in Hfn. injection Hfn as <-. reflexivity.
  Qed.

  Lemma true_rule_facts : forall (rls : list rule) db t_out nf,
      Forall concl_is_aux rls ->
      db_only_glob db ->
      (forall c hyps, In (mk_rule c hyps) rls -> c.(clause.rel) = aux_rel t_out ->
                 c.(clause.args) = [expr.app (fnB (fn_BLit true)) []]) ->
      program.interp (mk_module rls) db (fact.normal nf) ->
      nf.(normal_fact.rel) = aux_rel t_out ->
      nf.(normal_fact.args) = [DVBool true].
  Proof.
    intros rls db t_out nf Haux Hdbg Htrue Hd Hrel.
    destruct nf as [nfrel nfargs].
    cbn [normal_fact.rel normal_fact.args] in Hrel |- *. subst nfrel.
    apply derives_aux_inv in Hd; [ | exact Haux | exact Hdbg ].
    destruct Hd as [c [hyps [ctx [fs [Hin [Hcrel [Hargs _]]]]]]].
    pose proof (Htrue _ _ Hin Hcrel) as Hcargs.
    rewrite Hcargs in Hargs.
    apply Forall2_singleton_inv in Hargs. destruct Hargs as [w [-> Hw]].
    apply interp_blit_inv in Hw. subst w. reflexivity.
  Qed.

  Lemma guard_hyps_sound :
    forall g_sig Genv Genv' (ps : list Expr.aexpr) g_str env (ctx : context) db
      (rls : list rule) t_out fs,
      Forall (fun p => type_of_aexpr g_sig Genv p TBool) ps ->
      tenv_extends Genv' Genv ->
      sig_wf g_sig -> tenv_wf Genv -> str_wf g_sig g_str -> venv_wf Genv env ->
      db_reads_str db g_str -> models_env ctx env ->
      Forall concl_is_aux rls ->
      (forall nf, program.interp (mk_module rls) db (fact.normal nf) ->
             nf.(normal_fact.rel) = aux_rel t_out ->
             nf.(normal_fact.args) = [DVBool true]) ->
      Forall2 (clause.interp ctx)
        (flat_map (fun '(p', hyps) => [mk_clause (aux_rel t_out) [p']] ++ hyps)
           (map (lower_aexpr g_sig Genv') ps)) fs ->
      Forall (fun nf => program.interp (mk_module rls) db (fact.normal nf)) fs ->
      forallb (fun p => interp_guard g_str env p) ps = true.
  Proof.
    intros g_sig Genv Genv' ps g_str env ctx db rls t_out fs Hps Hext Hsig Hgenv
      Hstr Henv Hread Hme Haux Htrue.
    revert fs. induction ps as [ | p ps IH ]; intros fs Hf2 Hfs;
      cbn [forallb]; [ reflexivity | ].
    cbn [map flat_map] in Hf2.
    rewrite (surjective_pairing (lower_aexpr g_sig Genv' p)) in Hf2.
    cbn [app] in Hf2.
    inversion Hf2 as [ | ? nf0 ? fs0 Hc0 Hrest ]; subst.
    pose proof (Forall_inv Hfs) as Hnf0.
    pose proof (Forall_inv_tail Hfs) as Hfs0.
    apply Forall2_app_inv_l in Hrest.
    destruct Hrest as [fs1 [fs2 [Hf21 [Hf22 Heqfs]]]]. subst fs0.
    rewrite Forall_app in Hfs0. destruct Hfs0 as [Hfs1 Hfs2].
    (* the predicate's own value *)
    destruct Hc0 as [Hrel0 Hargs0].
    cbn [mk_clause clause.rel clause.args] in Hrel0, Hargs0.
    apply Forall2_singleton_inv in Hargs0. destruct Hargs0 as [w [Hnfargs Hw]].
    pose proof (Htrue _ Hnf0 ltac:(symmetry; exact Hrel0)) as Htrue0.
    assert (Hweq : [w] = [DVBool true])
      by (etransitivity; [ symmetry; exact Hnfargs | exact Htrue0 ]).
    injection Hweq as Hweq'. subst w.
    pose proof (Forall_inv Hps) as Hwp.
    assert (Hch : clauses_hold ctx db (snd (lower_aexpr g_sig Genv' p))).
    { eapply glob_clauses_hold;
        [ exact Haux | apply lower_aexpr_hyps_glob | exact Hf21 | exact Hfs1 ]. }
    pose proof (lower_guard_sound _ _ Genv' _ _ _ _ _ _ Hwp Hext Hsig Hgenv Hstr
                  Henv Hread Hch Hme Hw) as Hpv.
    injection Hpv as Hpv. rewrite <- Hpv. cbn [andb].
    eapply IH; [ exact (Forall_inv_tail Hps) | exact Hf22 | exact Hfs2 ].
  Qed.

  Lemma restrict_to_sub : forall (rls rls_e : list rule) db g_sig e Genv n1 n2 a vs,
      lower_expr' g_sig Genv n1 e = (rls_e, n2) ->
      Forall concl_is_aux rls ->
      (forall rl, In rl rls -> concl_in_range n1 n2 rl -> In rl rls_e) ->
      n1 <= a -> a < n2 ->
      program.interp (mk_module rls) db (mk_fact (aux_rel a) vs) ->
      program.interp (mk_module rls_e) db (mk_fact (aux_rel a) vs).
  Proof.
    intros rls rls_e db g_sig e Genv n1 n2 a vs Hlow Haux Hsub H1 H2 Hd.
    pose proof (lower_expr'_hyps_namespace _ _ _ _ _ _ Hlow) as Hhr.
    eapply (interp_restrict rls rls_e db n1 n2) in Hd;
      [ | exact Haux | exact Hsub | exact Hhr ].
    cbn [mk_fact] in Hd. destruct Hd as [_ Hauxd].
    eapply Hauxd; [ reflexivity | assumption | assumption ].
  Qed.

  Lemma lower_expr'_sound :
    forall g_sig g_str db e,
      sig_wf g_sig -> str_wf g_sig g_str ->
      db_reads_str db g_str -> db_only_glob db ->
      forall t Genv out rls out' vs,
        type_of_expr g_sig e t ->
        lower_expr' g_sig Genv out e = (rls, out') ->
        program.interp (mk_module rls) db (mk_fact (aux_rel out) vs) ->
        In vs (lower_value (interp_expr g_str e)).
  Proof.
    intros g_sig g_str db e Hsig Hstr Hread Hdbg.
    induction e as [ a | z | tl0 | r e IHe | e IHe y ps
                   | e1 IHe1 e2 IHe2 x1 x2 ps r | e IHe y r ];
      intros t Genv out rls out' vs Hty Hlow Hd;
      pose proof Hlow as Hlow0;
      pose proof (lower_expr'_concl_namespace _ _ _ _ _ _ Hlow0) as Hns;
      assert (Hauxrls : Forall concl_is_aux rls)
        by (eapply Forall_impl; [ | exact Hns ]; intros rl0 Hr0;
            eapply concl_in_range_is_aux; exact Hr0);
      apply (derives_aux_inv _ _ _ _ Hauxrls Hdbg) in Hd;
      destruct Hd as [c [hyps [ctx [fs [Hin [Hcrel [Hargs [Hhyps Hfs]]]]]]]].
    - (* EAtom *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_aexpr _ _ a _ |- _ => rename H into Hta end.
      cbn [lower_expr'] in Hlow.
      rewrite (surjective_pairing (lower_aexpr g_sig Genv a)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | [] ].
      unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
      cbn [mk_clause clause.rel clause.args] in Hargs.
      apply Forall2_singleton_inv in Hargs. destruct Hargs as [w [-> Hw]].
      assert (Hch : clauses_hold ctx db (snd (lower_aexpr g_sig Genv a)))
        by (eapply glob_clauses_hold;
            [ exact Hauxrls | apply lower_aexpr_hyps_glob | exact Hhyps | exact Hfs ]).
      pose proof (lower_aexpr_sound _ _ _ _ _ _ map.empty _ _ _ Hta (tenv_extends_empty _) Hsig tenv_wf_empty
                    Hstr (venv_wf_empty _) Hread Hch (models_env_empty _) Hw) as Hws.
      subst w. cbn [interp_expr].
      erewrite lower_value_atomic with (t := t).
      + left. reflexivity.
      + eapply type_of_aexpr_atomic; exact Hta.
      + eapply aexpr_type_sound;
          [ exact Hta | exact Hsig | apply tenv_wf_empty | exact Hstr
          | apply venv_wf_empty ].
    - (* ELoc *)
      pose proof Hty as Hty'. inversion Hty'; subst.
      cbn [lower_expr'] in Hlow. injection Hlow as Hrls Hout.
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | [] ].
      unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
      cbn [mk_clause clause.rel clause.args] in Hargs.
      inversion Hhyps as [ | ? nf0 ? fs0 Hc0 Hrest ]; subst.
      destruct Hc0 as [Hrel0 Hargs0].
      cbn [mk_clause clause.rel clause.args] in Hrel0, Hargs0.
      assert (Hnfargs : normal_fact.args nf0 = vs)
        by (eapply Forall2_interp_det; [ exact Hargs0 | exact Hargs ]).
      pose proof (Forall_inv Hfs) as Hnf0d.
      assert (Hdbf : db (fact.normal nf0))
        by (eapply glob_fact_in_db;
            [ exact Hauxrls | symmetry; exact Hrel0 | exact Hnf0d ]).
      destruct nf0 as [nfrel nfargs].
      cbn [normal_fact.rel normal_fact.args] in Hrel0, Hnfargs.
      subst nfrel nfargs.
      apply Hread in Hdbf. destruct Hdbf as [v [Hvnth Hvin]].
      cbn [interp_expr]. rewrite Hvnth. exact Hvin.
    - (* EEmptySet *)
      cbn [lower_expr'] in Hlow. injection Hlow as Hrls Hout.
      rewrite <- Hrls in Hin. destruct Hin.
    - (* ESetInsert *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      cbn [lower_expr'] in Hlow.
      erewrite (surjective_pairing (lower_rexpr _ _ r)) in Hlow.
      destruct (lower_expr' g_sig Genv (S out) e) as [rls_e out_e] eqn:Ee.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ Ee) as Hlt.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | [ Heq | Hin ] ].
      + (* the rule for the inserted row *)
        unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
        cbn [mk_clause clause.rel clause.args lower_rexpr fst] in Hargs.
        assert (Hch : clauses_hold ctx db (snd (lower_rexpr g_sig Genv r)))
          by (eapply glob_clauses_hold;
              [ exact Hauxrls | apply lower_rexpr_hyps_glob | exact Hhyps | exact Hfs ]).
        destruct r as [el].
        apply type_of_rexpr_inv in Hrty.
        destruct Hrty as [tlr [Heqr [Hwfr Hcolsr]]].
        apply type_wf_record_atomic in Hwfr. destruct Hwfr as [Hndr Hatr].
        rewrite lower_rexpr_concat in Hch.
        pose proof (lower_rexpr_cols_sound _ _ _ _ _ _ map.empty _ _ _ Hcolsr (tenv_extends_empty _) Hatr
                      Hsig tenv_wf_empty Hstr (venv_wf_empty _) Hread Hch
                      (models_env_empty _) Hargs) as Hvs.
        cbn [interp_expr]. rewrite Hs. cbn [lower_value]. rewrite in_flat_map.
        exists (VRecord (interp_rexpr g_str map.empty (RRecord el))).
        split; [ apply set_insert_in | ].
        cbn [interp_rexpr lower_value]. rewrite Hvs. left. reflexivity.
      + (* the rule that copies the rest of the set *)
        unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
        cbn [mk_clause clause.rel clause.args] in Hargs.
        inversion Hhyps as [ | ? nf0 ? fs0 Hc0 Hrest ]; subst.
        destruct Hc0 as [Hrel0 Hargs0].
        cbn [mk_clause clause.rel clause.args] in Hrel0, Hargs0.
        assert (Hnfargs : normal_fact.args nf0 = vs)
          by (eapply Forall2_interp_det; [ exact Hargs0 | exact Hargs ]).
        pose proof (Forall_inv Hfs) as Hnf0d.
        destruct nf0 as [nfrel nfargs].
        cbn [normal_fact.rel normal_fact.args] in Hrel0, Hnfargs.
        subst nfrel nfargs.
        assert (Hsubd : program.interp (mk_module rls_e) db
                          (mk_fact (aux_rel (S out)) vs)).
        { eapply restrict_to_sub with (n1 := S out);
            [ exact Ee | exact Hauxrls | | lia | lia | exact Hnf0d ].
          try rewrite <- Hrls. intros rl0 Hin0 Hr0.
          destruct Hin0 as [ <- | [ <- | Hin0 ] ];
            [ cbn in Hr0; lia | cbn in Hr0; lia | exact Hin0 ]. }
        pose proof (IHe _ _ _ _ _ _ Hety Ee Hsubd) as IHv.
        rewrite Hs in IHv. cbn [lower_value] in IHv. rewrite in_flat_map in IHv.
        destruct IHv as [w [Hw Hvsw]].
        cbn [interp_expr]. rewrite Hs. cbn [lower_value]. rewrite in_flat_map.
        exists w. split; [ apply set_insert_keeps; exact Hw | exact Hvsw ].
      + exfalso.
        pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee Hin Hcrel) as [H1 _]. lia.
    - (* EFilter *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      lazymatch goal with H : Forall (fun p => type_of_aexpr _ _ p TBool) ps |- _ =>
        rename H into Hps end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S (S out)) e) as [rls_e out_e] eqn:Ee.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ Ee) as Hlt.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      pose proof (type_of_expr__type_wf _ _ _ Hety Hsig) as Hwfs.
      pose proof Hwfs as Hwfs'. apply type_wf_set_record in Hwfs'.
      destruct Hwfs' as [tl [-> [Hwfr [Hndt Hat]]]].
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      assert (Htrue : forall nf, program.interp (mk_module rls) db (fact.normal nf) ->
                 nf.(normal_fact.rel) = aux_rel (S out) ->
                 nf.(normal_fact.args) = [DVBool true]).
      { intros nf Hnfd Hnfrel.
        eapply true_rule_facts;
          [ exact Hauxrls | exact Hdbg | | exact Hnfd | exact Hnfrel ].
        intros c0 hyps0 Hin0 Hrel0'. rewrite <- Hrls in Hin0.
        destruct Hin0 as [ Heq0 | [ Heq0 | Hin0 ] ].
        - unfold mk_rule in Heq0. injection Heq0 as Hc0 _. subst c0.
          cbn [mk_clause clause.rel] in Hrel0'.
          apply aux_rel_inj in Hrel0'. lia.
        - unfold mk_rule in Heq0. injection Heq0 as Hc0 _. subst c0.
          cbn [mk_clause clause.args]. reflexivity.
        - exfalso.
          pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee Hin0 Hrel0') as [H1 _].
          lia. }
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | [ Heq | Hin ] ].
      + (* the filter rule *)
        unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
        cbn [mk_clause clause.rel clause.args] in Hargs.
        cbn [app] in Hhyps.
        inversion Hhyps as [ | ? nf0 ? fs0 Hc0 Hrest ]; subst.
        destruct Hc0 as [Hrel0 Hargs0].
        cbn [mk_clause clause.rel clause.args] in Hrel0, Hargs0.
        assert (Hnfargs : normal_fact.args nf0 = vs)
          by (eapply Forall2_interp_det; [ exact Hargs0 | exact Hargs ]).
        pose proof (Forall_inv Hfs) as Hnf0d.
        pose proof (Forall_inv_tail Hfs) as Hfs0.
        destruct nf0 as [nfrel nfargs].
        cbn [normal_fact.rel normal_fact.args] in Hrel0, Hnfargs.
        subst nfrel nfargs.
        assert (Hsubd : program.interp (mk_module rls_e) db
                          (mk_fact (aux_rel (S (S out))) vs)).
        { eapply restrict_to_sub with (n1 := S (S out));
            [ exact Ee | exact Hauxrls | | lia | lia | exact Hnf0d ].
          try rewrite <- Hrls. intros rl0 Hin0 Hr0.
          destruct Hin0 as [ <- | [ <- | Hin0 ] ];
            [ cbn in Hr0; lia | cbn in Hr0; lia | exact Hin0 ]. }
        pose proof (IHe _ _ _ _ _ _ Hety Ee Hsubd) as IHv.
        rewrite Hs in IHv.
        apply (lower_value_set_inv _ _ _ Halls Hat) in IHv.
        destruct IHv as [r0 [Hr0 [Hr0ty Hvs0]]].
        pose proof (type_of_value_record_inv _ _ Hr0ty) as [Hfst _].
        assert (Hargsr : args_of_type (compute_type_of_expr g_sig e) = map fst r0)
          by (erewrite compute_type_of_expr_correct by exact Hety;
              cbn [args_of_type]; exact Hfst).
        assert (Hme : models_env ctx (map.put map.empty y (VRecord r0))).
        { apply row_clause_models_env. rewrite <- Hargsr, <- Hvs0. exact Hargs. }
        assert (Helem : compute_elem_type (compute_type_of_expr g_sig e) = TRecord tl)
          by (erewrite compute_type_of_expr_correct by exact Hety; reflexivity).
        assert (Hforall : forallb (fun p => interp_guard g_str
                              (map.put map.empty y (VRecord r0)) p) ps = true).
        { eapply guard_hyps_sound
            with (Genv' := map.put Genv y
                    (compute_elem_type (compute_type_of_expr g_sig e)));
            [ exact Hps | rewrite Helem; apply tenv_extends_put1 | exact Hsig
            | apply tenv_wf_step; [ apply tenv_wf_empty | exact Hwfr ]
            | exact Hstr
            | apply venv_wf_step; [ apply venv_wf_empty | exact Hr0ty ]
            | exact Hread | exact Hme | exact Hauxrls | exact Htrue
            | exact Hrest | exact Hfs0 ]. }
        cbn [interp_expr]. rewrite Hs, Hvs0.
        eapply lower_value_set_intro; [ exact Hat | exact Hr0ty | ].
        apply filter_In. split; [ exact Hr0 | exact Hforall ].
      + exfalso. unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c.
        cbn [mk_clause clause.rel] in Hcrel. apply aux_rel_inj in Hcrel. lia.
      + exfalso.
        pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee Hin Hcrel) as [H1 _]. lia.
    - (* EJoin *)
      inversion Hty; subst.
      lazymatch goal with H : x1 <> x2 |- _ => rename H into Hxne end.
      lazymatch goal with H : type_of_expr _ e1 _ |- _ => rename H into Hety1 end.
      lazymatch goal with H : type_of_expr _ e2 _ |- _ => rename H into Hety2 end.
      lazymatch goal with H : Forall (fun p => type_of_aexpr _ _ p TBool) ps |- _ =>
        rename H into Hps end.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S (S out)) e1) as [rls1 out1] eqn:Ee1.
      destruct (lower_expr' g_sig Genv (S out1) e2) as [rls2 out2] eqn:Ee2.
      erewrite (surjective_pairing (lower_rexpr _ _ r)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ Ee1) as Hlt1.
      pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ Ee2) as Hlt2.
      pose proof (expr_type_sound _ _ _ _ Hety1 Hsig Hstr) as Hve1.
      pose proof (expr_type_sound _ _ _ _ Hety2 Hsig Hstr) as Hve2.
      pose proof (type_of_expr__type_wf _ _ _ Hety1 Hsig) as Hwfs1.
      pose proof Hwfs1 as Hwfs1'. apply type_wf_set_record in Hwfs1'.
      destruct Hwfs1' as [tl1 [-> [Hwfr1 [Hndt1 Hat1]]]].
      pose proof (type_of_expr__type_wf _ _ _ Hety2 Hsig) as Hwfs2.
      pose proof Hwfs2 as Hwfs2'. apply type_wf_set_record in Hwfs2'.
      destruct Hwfs2' as [tl2 [-> [Hwfr2 [Hndt2 Hat2]]]].
      apply type_of_value_set in Hve1. destruct Hve1 as [s1 [Hs1 Halls1]].
      apply type_of_value_set in Hve2. destruct Hve2 as [s2 [Hs2 Halls2]].
      assert (Htrue : forall nf, program.interp (mk_module rls) db (fact.normal nf) ->
                 nf.(normal_fact.rel) = aux_rel (S out) ->
                 nf.(normal_fact.args) = [DVBool true]).
      { intros nf Hnfd Hnfrel.
        eapply true_rule_facts;
          [ exact Hauxrls | exact Hdbg | | exact Hnfd | exact Hnfrel ].
        intros c0 hyps0 Hin0 Hrel0'. rewrite <- Hrls in Hin0.
        destruct Hin0 as [ Heq0 | [ Heq0 | Hin0 ] ].
        - unfold mk_rule in Heq0. injection Heq0 as Hc0 _. subst c0.
          cbn [mk_clause clause.rel] in Hrel0'.
          apply aux_rel_inj in Hrel0'. lia.
        - unfold mk_rule in Heq0. injection Heq0 as Hc0 _. subst c0.
          cbn [mk_clause clause.args]. reflexivity.
        - exfalso. apply in_app_or in Hin0. destruct Hin0 as [Hin0 | Hin0].
          + pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee1 Hin0 Hrel0')
              as [H1 _]. lia.
          + pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee2 Hin0 Hrel0')
              as [H1 _]. lia. }
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | [ Heq | Hin ] ].
      + (* the join rule *)
        unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
        cbn [mk_clause clause.rel clause.args lower_rexpr fst] in Hargs.
        cbn [app] in Hhyps.
        inversion Hhyps as [ | ? nf1 ? fs1 Hc1 Hrest1 ]; subst.
        inversion Hrest1 as [ | ? nf2 ? fs2 Hc2 Hrest2 ]; subst.
        apply Forall2_app_inv_l in Hrest2.
        destruct Hrest2 as [fsp [fsr [Hfsp [Hfsr Heqfs]]]]. subst.
        destruct Hc1 as [Hrel1 Hargs1]. destruct Hc2 as [Hrel2 Hargs2].
        cbn [mk_clause clause.rel clause.args] in Hrel1, Hargs1, Hrel2, Hargs2.
        pose proof (Forall_inv Hfs) as Hnf1d.
        pose proof (Forall_inv_tail Hfs) as Hfs1'.
        pose proof (Forall_inv Hfs1') as Hnf2d.
        pose proof (Forall_inv_tail Hfs1') as Hfs2'.
        rewrite Forall_app in Hfs2'. destruct Hfs2' as [Hfsp' Hfsr'].
        destruct nf1 as [nfrel1 nfargs1]. destruct nf2 as [nfrel2 nfargs2].
        cbn [normal_fact.rel normal_fact.args] in Hrel1, Hargs1, Hrel2, Hargs2.
        subst nfrel1 nfrel2.
        assert (Hsub1 : program.interp (mk_module rls1) db
                          (mk_fact (aux_rel (S (S out))) nfargs1)).
        { eapply restrict_to_sub with (n1 := S (S out));
            [ exact Ee1 | exact Hauxrls | | lia | lia | exact Hnf1d ].
          try rewrite <- Hrls. intros rl0 Hin0 Hr0.
          destruct Hin0 as [ <- | [ <- | Hin0 ] ];
            [ cbn in Hr0; lia | cbn in Hr0; lia | ].
          apply in_app_or in Hin0. destruct Hin0 as [Hin0 | Hin0]; [ exact Hin0 | ].
          exfalso. unfold concl_in_range in Hr0.
          destruct rl0 as [concls0 hyps1 | ]; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; try contradiction.
          destruct c0 as [crel0 cargs0]. cbn [clause.rel] in Hr0.
          destruct crel0 as [ g0 | a0 ]; [ contradiction | ].
          pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee2 Hin0
                        ltac:(reflexivity)) as [H1 _]. lia. }
        assert (Hsub2 : program.interp (mk_module rls2) db
                          (mk_fact (aux_rel (S out1)) nfargs2)).
        { eapply restrict_to_sub with (n1 := S out1);
            [ exact Ee2 | exact Hauxrls | | lia | lia | exact Hnf2d ].
          try rewrite <- Hrls. intros rl0 Hin0 Hr0.
          destruct Hin0 as [ <- | [ <- | Hin0 ] ];
            [ cbn in Hr0; lia | cbn in Hr0; lia | ].
          apply in_app_or in Hin0. destruct Hin0 as [Hin0 | Hin0]; [ | exact Hin0 ].
          exfalso. unfold concl_in_range in Hr0.
          destruct rl0 as [concls0 hyps1 | ]; [ | contradiction ].
          destruct concls0 as [ | c0 [ | ] ]; try contradiction.
          destruct c0 as [crel0 cargs0]. cbn [clause.rel] in Hr0.
          destruct crel0 as [ g0 | a0 ]; [ contradiction | ].
          pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee1 Hin0
                        ltac:(reflexivity)) as [_ H2]. lia. }
        pose proof (IHe1 _ _ _ _ _ _ Hety1 Ee1 Hsub1) as IHv1.
        pose proof (IHe2 _ _ _ _ _ _ Hety2 Ee2 Hsub2) as IHv2.
        rewrite Hs1 in IHv1. rewrite Hs2 in IHv2.
        apply (lower_value_set_inv _ _ _ Halls1 Hat1) in IHv1.
        apply (lower_value_set_inv _ _ _ Halls2 Hat2) in IHv2.
        destruct IHv1 as [r1 [Hr1 [Hr1ty Hvs1]]].
        destruct IHv2 as [r2 [Hr2 [Hr2ty Hvs2]]].
        pose proof (type_of_value_record_inv _ _ Hr1ty) as [Hfst1 _].
        pose proof (type_of_value_record_inv _ _ Hr2ty) as [Hfst2 _].
        assert (Hargsr1 : args_of_type (compute_type_of_expr g_sig e1) = map fst r1)
          by (erewrite compute_type_of_expr_correct by exact Hety1;
              cbn [args_of_type]; exact Hfst1).
        assert (Hargsr2 : args_of_type (compute_type_of_expr g_sig e2) = map fst r2)
          by (erewrite compute_type_of_expr_correct by exact Hety2;
              cbn [args_of_type]; exact Hfst2).
        assert (Hme : models_env ctx
                        (map.put (map.put map.empty x1 (VRecord r1)) x2 (VRecord r2))).
        { apply row_clauses_models_env2; [ exact Hxne | | ].
          - rewrite <- Hargsr1, <- Hvs1. exact Hargs1.
          - rewrite <- Hargsr2, <- Hvs2. exact Hargs2. }
        assert (Helem1 : compute_elem_type (compute_type_of_expr g_sig e1) = TRecord tl1)
          by (erewrite compute_type_of_expr_correct by exact Hety1; reflexivity).
        assert (Helem2 : compute_elem_type (compute_type_of_expr g_sig e2) = TRecord tl2)
          by (erewrite compute_type_of_expr_correct by exact Hety2; reflexivity).
        assert (Htenv : tenv_wf (map.put (map.put map.empty x1 (TRecord tl1))
                                   x2 (TRecord tl2)))
          by (apply tenv_wf_step; [ apply tenv_wf_step;
                [ apply tenv_wf_empty | exact Hwfr1 ] | exact Hwfr2 ]).
        assert (Hvenv : venv_wf (map.put (map.put map.empty x1 (TRecord tl1))
                                   x2 (TRecord tl2))
                          (map.put (map.put map.empty x1 (VRecord r1))
                             x2 (VRecord r2)))
          by (apply venv_wf_step; [ apply venv_wf_step;
                [ apply venv_wf_empty | exact Hr1ty ] | exact Hr2ty ]).
        assert (Hforall : forallb (fun p => interp_guard g_str
                              (map.put (map.put map.empty x1 (VRecord r1))
                                 x2 (VRecord r2)) p) ps = true).
        { eapply guard_hyps_sound
            with (Genv' := map.put (map.put Genv x1
                    (compute_elem_type (compute_type_of_expr g_sig e1))) x2
                    (compute_elem_type (compute_type_of_expr g_sig e2)));
            [ exact Hps | rewrite Helem1, Helem2; apply tenv_extends_put2
            | exact Hsig | exact Htenv | exact Hstr | exact Hvenv
            | exact Hread | exact Hme | exact Hauxrls | exact Htrue
            | exact Hfsp | exact Hfsp' ]. }
        destruct r as [el].
        apply type_of_rexpr_inv in Hrty.
        destruct Hrty as [tlr [Heqr [Hwfrr Hcolsr]]].
        apply type_wf_record_atomic in Hwfrr. destruct Hwfrr as [Hndr Hatr].
        assert (Hch : clauses_hold ctx db
                        (snd (lower_rexpr g_sig (map.put (map.put Genv x1 (compute_elem_type (compute_type_of_expr g_sig e1)))
                       x2 (compute_elem_type (compute_type_of_expr g_sig e2)))
                                (RRecord el)))).
        { eapply glob_clauses_hold;
            [ exact Hauxrls | apply lower_rexpr_hyps_glob | exact Hfsr | exact Hfsr' ]. }
        rewrite lower_rexpr_concat in Hch.
        assert (Hext : tenv_extends (map.put (map.put Genv x1 (compute_elem_type (compute_type_of_expr g_sig e1)))
                       x2 (compute_elem_type (compute_type_of_expr g_sig e2)))
                         (map.put (map.put map.empty x1 (TRecord tl1)) x2 (TRecord tl2)))
          by (rewrite Helem1, Helem2; apply tenv_extends_put2).
        pose proof (lower_rexpr_cols_sound _ _ _ _ _ _ _ _ _ _ Hcolsr Hext Hatr Hsig
                      Htenv Hstr Hvenv Hread Hch Hme Hargs) as Hvs.
        cbn [interp_expr]. rewrite Hs1, Hs2.
        eapply in_lower_value_perm; [ apply Permuted_value_sort | ].
        cbn [lower_value]. rewrite in_flat_map.
        exists (VRecord (interp_rexpr g_str
                  (map.put (map.put map.empty x1 (VRecord r1)) x2 (VRecord r2))
                  (RRecord el))).
        split.
        * rewrite in_flat_map. exists (VRecord r1). split; [ exact Hr1 | ].
          rewrite in_flat_map. exists (VRecord r2). split; [ exact Hr2 | ].
          rewrite Hforall. left. reflexivity.
        * cbn [interp_rexpr lower_value]. rewrite Hvs. left. reflexivity.
      + exfalso. unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c.
        cbn [mk_clause clause.rel] in Hcrel. apply aux_rel_inj in Hcrel. lia.
      + exfalso. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee1 Hin Hcrel) as [H1 _].
          lia.
        * pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee2 Hin Hcrel) as [H1 _].
          lia.
    - (* EProj *)
      inversion Hty; subst.
      lazymatch goal with H : type_of_expr _ e _ |- _ => rename H into Hety end.
      lazymatch goal with H : type_of_rexpr _ _ r _ |- _ => rename H into Hrty end.
      cbn [lower_expr'] in Hlow.
      destruct (lower_expr' g_sig Genv (S out) e) as [rls_e out_e] eqn:Ee.
      erewrite (surjective_pairing (lower_rexpr _ _ r)) in Hlow.
      cbn [fst snd] in Hlow. injection Hlow as Hrls Hout.
      pose proof (lower_expr'_in_lt_out _ _ _ _ _ _ Ee) as Hlt.
      pose proof (expr_type_sound _ _ _ _ Hety Hsig Hstr) as Hve.
      pose proof (type_of_expr__type_wf _ _ _ Hety Hsig) as Hwfs.
      pose proof Hwfs as Hwfs'. apply type_wf_set_record in Hwfs'.
      destruct Hwfs' as [tl [-> [Hwfr [Hndt Hat]]]].
      apply type_of_value_set in Hve. destruct Hve as [s [Hs Halls]].
      rewrite <- Hrls in Hin.
      destruct Hin as [ Heq | Hin ].
      2: { exfalso.
           pose proof (sub_rule_concl_range _ _ _ _ _ _ _ _ _ Ee Hin Hcrel) as [H1 _].
           lia. }
      unfold mk_rule in Heq. injection Heq as Hceq Hheq. subst c hyps.
      cbn [mk_clause clause.rel clause.args lower_rexpr fst] in Hargs.
      cbn [app] in Hhyps.
      inversion Hhyps as [ | ? nf0 ? fs0 Hc0 Hrest ]; subst.
      destruct Hc0 as [Hrel0 Hargs0].
      cbn [mk_clause clause.rel clause.args] in Hrel0, Hargs0.
      pose proof (Forall_inv Hfs) as Hnf0d.
      pose proof (Forall_inv_tail Hfs) as Hfs0.
      destruct nf0 as [nfrel nfargs].
      cbn [normal_fact.rel normal_fact.args] in Hrel0, Hargs0.
      subst nfrel.
      assert (Hsubd : program.interp (mk_module rls_e) db
                        (mk_fact (aux_rel (S out)) nfargs)).
      { eapply restrict_to_sub with (n1 := S out);
          [ exact Ee | exact Hauxrls | | lia | lia | exact Hnf0d ].
        try rewrite <- Hrls. intros rl0 Hin0 Hr0.
        destruct Hin0 as [ <- | Hin0 ]; [ cbn in Hr0; lia | exact Hin0 ]. }
      pose proof (IHe _ _ _ _ _ _ Hety Ee Hsubd) as IHv.
      rewrite Hs in IHv.
      apply (lower_value_set_inv _ _ _ Halls Hat) in IHv.
      destruct IHv as [r0 [Hr0 [Hr0ty Hvs0]]].
      pose proof (type_of_value_record_inv _ _ Hr0ty) as [Hfst _].
      assert (Hargsr : args_of_type (compute_type_of_expr g_sig e) = map fst r0)
        by (erewrite compute_type_of_expr_correct by exact Hety;
            cbn [args_of_type]; exact Hfst).
      assert (Hme : models_env ctx (map.put map.empty y (VRecord r0))).
      { apply row_clause_models_env. rewrite <- Hargsr, <- Hvs0. exact Hargs0. }
      assert (Htenv : tenv_wf (map.put map.empty y (TRecord tl)))
        by (apply tenv_wf_step; [ apply tenv_wf_empty | exact Hwfr ]).
      assert (Hvenv : venv_wf (map.put map.empty y (TRecord tl))
                        (map.put map.empty y (VRecord r0)))
        by (apply venv_wf_step; [ apply venv_wf_empty | exact Hr0ty ]).
      destruct r as [el].
      apply type_of_rexpr_inv in Hrty.
      destruct Hrty as [tlr [Heqr [Hwfrr Hcolsr]]].
      apply type_wf_record_atomic in Hwfrr. destruct Hwfrr as [Hndr Hatr].
      assert (Hch : clauses_hold ctx db (snd (lower_rexpr g_sig (map.put Genv y (compute_elem_type (compute_type_of_expr g_sig e))) (RRecord el)))).
      { eapply glob_clauses_hold;
          [ exact Hauxrls | apply lower_rexpr_hyps_glob | exact Hrest | exact Hfs0 ]. }
      rewrite lower_rexpr_concat in Hch.
      assert (Hext : tenv_extends (map.put Genv y (compute_elem_type (compute_type_of_expr g_sig e))) (map.put map.empty y (TRecord tl)))
        by (erewrite compute_type_of_expr_correct by exact Hety; apply tenv_extends_put1).
      pose proof (lower_rexpr_cols_sound _ _ _ _ _ _ _ _ _ _ Hcolsr Hext Hatr Hsig
                    Htenv Hstr Hvenv Hread Hch Hme Hargs) as Hvs.
      cbn [interp_expr]. rewrite Hs.
      eapply in_lower_value_perm; [ apply Permuted_value_sort | ].
      cbn [lower_value]. rewrite in_flat_map.
      exists (VRecord (interp_rexpr g_str (map.put map.empty y (VRecord r0))
                (RRecord el))).
      split.
      + apply in_map_iff. exists (VRecord r0). split; [ reflexivity | exact Hr0 ].
      + cbn [interp_rexpr lower_value]. rewrite Hvs. left. reflexivity.
  Qed.

  (* ===== Correctness criteria =====

     At step [ts], the facts derived by the compiled IR program are exactly the
     lowered source state: completeness is "lowered state is derived", soundness
     is "everything derived is lowered state". *)

  Lemma lower_cfg_complete :
    forall (ts : nat) (g : cfg) (g_d : cfg_dynamic),
      cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts = Some g_d ->
      well_typed_cfg g ->
      db_subset
        (lower_state g_d)
        (dprog_impl (lower_cfg g.(sig_blks).(sig) g) ts).
  Proof.
    intros ts g. destruct g as [g_s g_d0]. cbn [sig_blks str_ptr].
    revert g_d0.
    induction ts as [ | ts IHts ]; intros g_d0 g_d Hsteps Hwt f Hf.
    - (* the initial state *)
      cbn [cfg_steps] in Hsteps. injection Hsteps as <-.
      cbn [dprog_impl dblocks_impl lower_cfg mk_dprog dprog_init dprog_blks].
      apply lower_init_complete. exact Hf.
    - (* one block has run *)
      cbn [cfg_steps] in Hsteps.
      destruct (cfg_steps g_s g_d0 ts) as [g_d1 | ] eqn:Hsteps1; [ | discriminate ].
      pose proof (cfg_steps_preservation _ _ _ _ Hwt Hsteps1) as Hwt1.
      pose proof (IHts _ _ Hsteps1 Hwt) as IH.
      pose proof Hwt as Hwt'. unfold well_typed_cfg in Hwt'. cbn [sig_blks str_ptr] in Hwt'.
      destruct Hwt' as (Hsig & Hblks & _ & _).
      pose proof Hwt1 as Hwt1'. unfold well_typed_cfg in Hwt1'.
      cbn [sig_blks str_ptr] in Hwt1'.
      destruct Hwt1' as (_ & _ & Hstr1 & _).
      unfold cfg_step in Hsteps.
      destruct (ptr g_d1) as [n | ] eqn:Hptr1; [ | discriminate ].
      destruct (nth_error (blks g_s) n) as [ [asgns fl] | ] eqn:Hblk; [ | discriminate ].
      injection Hsteps as <-.
      rewrite Forall_forall in Hblks.
      pose proof (Hblks _ (nth_error_In _ _ Hblk)) as Hwtb.
      unfold well_typed_block in Hwtb. destruct Hwtb as [Hasgns Hflow].
      unfold well_typed_asgns in Hasgns.
      (* the store of the previous state is already in the database *)
      assert (Hdbstr : db_has_str
                         (dprog_impl (lower_cfg (sig g_s)
                            {| sig_blks := g_s; str_ptr := g_d0 |}) ts) (str g_d1)).
      { intros x0 v0 vs0 Hnth0 Hin0. apply IH. left.
        exists x0, v0, vs0. auto. }
      cbn [dprog_impl dblocks_impl lower_cfg mk_dprog dprog_blks dprog_init].
      exists n, (lower_block (sig g_s) (Blk asgns fl)).
      split; [ | split ].
      + (* the block is active *)
        apply IH. right. rewrite Hptr1. reflexivity.
      + apply map_nth_error. exact Hblk.
      + destruct Hf as [Hfstr | Hfptr].
        * (* a fact about the new store *)
          right.
          destruct Hfstr as [x [v [vs [Hnthv [Hvin Hfeq]]]]].
          cbn [str] in Hnthv. rewrite nth_error_map in Hnthv.
          destruct (nth_error asgns x) as [e | ] eqn:Hnthe;
            cbn [option_map] in Hnthv; [ | discriminate ].
          injection Hnthv as <-.
          edestruct Forall2_nth_error_l as [te [Hsigte Hetye]];
            [ exact Hasgns | exact Hnthe | ].
          exists x, (lower_expr (sig g_s) e), vs.
          split; [ | split ].
          -- cbn [lower_block mk_dblock dblock_asgns].
             apply map_nth_error. exact Hnthe.
          -- unfold lower_expr.
             eapply lower_expr'_complete;
               [ exact Hsig | exact Hstr1 | exact Hdbstr | exact Hetye
               | apply surjective_pairing | exact Hvin ].
          -- exact Hfeq.
        * (* a fact about the new program counter *)
          left.
          cbn [ptr] in Hfptr.
          destruct fl; cbn [lower_block mk_dblock dblock_fl lower_flow mk_flow_db
                              flow_step lower_ptr] in Hfptr |- *.
          -- exact Hfptr.
          -- inversion Hflow; subst.
             lazymatch goal with H : type_of_expr _ _ TBool |- _ =>
               rename H into Hpty end.
             pose proof (expr_type_sound _ _ _ _ Hpty Hsig Hstr1) as Hpv.
             apply type_of_value_bool in Hpv. destruct Hpv as [b Hb].
             rewrite Hb.
             assert (Hpd : program.interp (lower_expr (sig g_s) e)
                             (dprog_impl (lower_cfg (sig g_s)
                                {| sig_blks := g_s; str_ptr := g_d0 |}) ts)
                             (mk_fact (aux_rel 0) [DVBool b])).
             { unfold lower_expr.
               eapply lower_expr'_complete;
                 [ exact Hsig | exact Hstr1 | exact Hdbstr | exact Hpty
                 | apply surjective_pairing | ].
               rewrite Hb. cbn [lower_value lower_atomic_value]. left. reflexivity. }
             destruct b; [ left | right ]; (split; [ exact Hpd | reflexivity ]).
          -- exact Hfptr.
  Qed.

  Lemma lower_cfg_sound :
    forall (g : cfg) (ts : nat),
      well_typed_cfg g ->
      db_subset
        (dprog_impl (lower_cfg g.(sig_blks).(sig) g) ts)
        (lower_option_state (cfg_steps (venv:=venv) g.(sig_blks) g.(str_ptr) ts)).
  Proof.
    intros g. destruct g as [g_s g_d0]. cbn [sig_blks str_ptr].
    induction ts as [ | ts IHts ]; intros Hwt f Hf.
    - (* the initial state *)
      cbn [cfg_steps lower_option_state].
      cbn [dprog_impl dblocks_impl lower_cfg mk_dprog dprog_init dprog_blks] in Hf.
      apply lower_init_sound. exact Hf.
    - (* one block has run *)
      pose proof (IHts Hwt) as IH.
      pose proof Hwt as Hwt'. unfold well_typed_cfg in Hwt'.
      cbn [sig_blks str_ptr] in Hwt'.
      destruct Hwt' as (Hsig & Hblks & _ & _).
      cbn [dprog_impl dblocks_impl lower_cfg mk_dprog dprog_blks] in Hf.
      destruct Hf as [k [blk [Hblkf [Hnth Hcases]]]].
      pose proof (IH _ Hblkf) as Hblk1.
      cbn [cfg_steps].
      destruct (cfg_steps g_s g_d0 ts) as [g_d1 | ] eqn:Hsteps1;
        [ | cbn [lower_option_state] in Hblk1; contradiction ].
      cbn [lower_option_state] in Hblk1.
      pose proof (cfg_steps_preservation _ _ _ _ Hwt Hsteps1) as Hwt1.
      pose proof Hwt1 as Hwt1'. unfold well_typed_cfg in Hwt1'.
      cbn [sig_blks str_ptr] in Hwt1'.
      destruct Hwt1' as (_ & _ & Hstr1 & _).
      (* what the database of the previous step contains *)
      assert (Hdbglob : db_only_glob
                (dprog_impl (lower_cfg (sig g_s)
                   {| sig_blks := g_s; str_ptr := g_d0 |}) ts)).
      { intros nf Hfact. pose proof (IH _ Hfact) as Hst.
        try rewrite Hsteps1 in Hst. cbn [lower_option_state] in Hst.
        destruct Hst as [Hstr' | Hptr'].
        - destruct Hstr' as [x0 [v [vs0 [_ [_ Heq0]]]]].
          unfold mk_fact in Heq0. injection Heq0 as Heq0. subst nf.
          cbn [normal_fact.rel]. eauto.
        - destruct (ptr g_d1) as [n | ]; cbn [lower_ptr] in Hptr';
            unfold mk_fact in Hptr'; injection Hptr' as Hptr'; subst nf;
            cbn [normal_fact.rel]; eauto. }
      assert (Hdbread : db_reads_str
                (dprog_impl (lower_cfg (sig g_s)
                   {| sig_blks := g_s; str_ptr := g_d0 |}) ts) (str g_d1)).
      { intros x vs Hfact. pose proof (IH _ Hfact) as Hst.
        try rewrite Hsteps1 in Hst. cbn [lower_option_state] in Hst.
        destruct Hst as [Hstr' | Hptr'].
        - destruct Hstr' as [x0 [v [vs0 [Hnth0 [Hin0 Heq0]]]]].
          apply mk_fact_inj_ir in Heq0. destruct Heq0 as [Hr Ha].
          apply glob_rel_inj_ir in Hr. injection Hr as <-. subst vs.
          exists v. split; assumption.
        - exfalso. destruct (ptr g_d1) as [n | ]; cbn [lower_ptr] in Hptr';
            apply mk_fact_inj_ir in Hptr'; destruct Hptr' as [Hr _];
            apply glob_rel_inj_ir in Hr; discriminate Hr. }
      (* the program counter pointed at block k *)
      assert (Hptr1 : ptr g_d1 = Some k).
      { destruct Hblk1 as [Hstr' | Hptr'].
        - exfalso. destruct Hstr' as [x [v [vs' [_ [_ Heq]]]]].
          apply mk_fact_inj_ir in Heq. destruct Heq as [Hr _].
          apply glob_rel_inj_ir in Hr. discriminate Hr.
        - destruct (ptr g_d1) as [n | ]; cbn [lower_ptr] in Hptr';
            apply mk_fact_inj_ir in Hptr'; destruct Hptr' as [Hr _];
            apply glob_rel_inj_ir in Hr; [ injection Hr as <-; reflexivity | ].
          discriminate Hr. }
      cbn [lower_cfg mk_dprog dprog_blks sig_blks str_ptr] in Hnth.
      apply nth_error_map_inv in Hnth.
      destruct Hnth as [blk0 [Hblk0 ->]]. destruct blk0 as [asgns fl].
      rewrite Forall_forall in Hblks.
      pose proof (Hblks _ (nth_error_In _ _ Hblk0)) as Hwtb.
      unfold well_typed_block in Hwtb. destruct Hwtb as [Hasgns Hflow].
      unfold well_typed_asgns in Hasgns.
      unfold cfg_step. rewrite Hptr1, Hblk0.
      cbn [lower_option_state lower_state str ptr].
      destruct Hcases as [Hfl | Hasgn].
      + (* the block's control flow *)
        right.
        cbn [lower_block mk_dblock dblock_fl] in Hfl.
        destruct fl;
          cbn [lower_flow mk_flow_db flow_step lower_ptr] in Hfl |- *.
        * exact Hfl.
        * inversion Hflow; subst.
          lazymatch goal with H : type_of_expr _ _ TBool |- _ =>
            rename H into Hpty end.
          pose proof (expr_type_sound _ _ _ _ Hpty Hsig Hstr1) as Hpv.
          apply type_of_value_bool in Hpv. destruct Hpv as [b Hb].
          rewrite Hb.
          destruct Hfl as [[Hcond Hfeq] | [Hcond Hfeq]];
            unfold lower_expr in Hcond;
            (eapply lower_expr'_sound in Hcond;
             [ | exact Hsig | exact Hstr1 | exact Hdbread | exact Hdbglob
             | exact Hpty | apply surjective_pairing ]);
            rewrite Hb in Hcond; cbn [lower_value lower_atomic_value] in Hcond;
            destruct Hcond as [ Hcond | [] ]; injection Hcond as Hcond;
            [ | ]; subst b; exact Hfeq.
        * exact Hfl.
      + (* an assignment *)
        left.
        destruct Hasgn as [x [asgn [args [Hnthx [Hderiv Hfeq]]]]].
        cbn [lower_block mk_dblock dblock_asgns] in Hnthx.
        apply nth_error_map_inv in Hnthx.
        destruct Hnthx as [e [Hnthe ->]].
        edestruct Forall2_nth_error_l as [te [Hsigte Hetye]];
          [ exact Hasgns | exact Hnthe | ].
        exists x, (interp_expr (str g_d1) e), args.
        split; [ apply map_nth_error; exact Hnthe | ].
        split; [ | exact Hfeq ].
        unfold lower_expr in Hderiv.
        eapply lower_expr'_sound;
          [ exact Hsig | exact Hstr1 | exact Hdbread | exact Hdbglob | exact Hetye
          | apply surjective_pairing | exact Hderiv ].
  Qed.

End WithMap.
End WithWidth.
