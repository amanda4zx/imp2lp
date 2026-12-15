From imp2lp.withvarSet Require Import Expr SrcLang StructLang.
From imp2lp Require Import Value.
From Stdlib Require Import List String Arith ZArith Zmod Lia.
From coqutil Require Import Map.Interface.
From coqutil Require Datatypes.List.

Import ListNotations.

(* Compiler from the structured language to the CFG language.  Each assignment
   and each [CSkip] becomes one block, and each conditional a block ending in
   [FIf] whose branches rejoin at the block after the conditional.  A loop
   becomes an initialization block, a test block, its body and an increment
   block that jumps back to the test.  A final block returns.  Every block reassigns every location, so the locations a
   command does not assign are reassigned to themselves. *)

(* The number of blocks a command compiles to *)
Fixpoint cmd_size (c : cmd) : nat :=
  match c with
  | CSkip | CAssign _ _ => 1
  | CSeq c1 c2 => cmd_size c1 + cmd_size c2
  | CIf _ c1 c2 => 1 + cmd_size c1 + cmd_size c2
  | CFor _ _ _ _ c => 3 + cmd_size c
  end.

(* Reads location [y], of type [t] *)
Definition loc_expr (y : nat) (t : type) : expr :=
  match t with
  | TSet _ => ELoc y
  | _ => EAtom (ALoc y)
  end.

(* Reassigns locations [y], [y+1], ... to themselves *)
Fixpoint id_asgns' (y : nat) (g_sig : list type) : list expr :=
  match g_sig with
  | [] => []
  | t :: g_sig' => loc_expr y t :: id_asgns' (S y) g_sig'
  end.

Definition id_asgns (g_sig : list type) : list expr := id_asgns' 0 g_sig.

Lemma map_upd : forall A B (f : A -> B) l i x,
    map f (List.upd l i x) = List.upd (map f l) i (f x).
Proof.
  induction l as [| a l IH]; intros i x.
  - rewrite !List.upd_nil; reflexivity.
  - destruct i as [| i].
    + unfold List.upd, List.upds; cbn.
      rewrite !firstn_nil; reflexivity.
    + cbn [map]; rewrite !List.upd_cons_S; cbn [map].
      rewrite IH; reflexivity.
Qed.

Section WithGsig.
  Context (g_sig : list type).

  (* The blocks of [c], placed from index [n] on, with the entry at [n]; when
     [c] is done, control goes to block [k]. *)
  Fixpoint compile_cmd (c : cmd) (n k : nat) : list block :=
    match c with
    | CSkip => [ Blk (id_asgns g_sig) (FGoto k) ]
    | CAssign x e => [ Blk (List.upd (id_asgns g_sig) x e) (FGoto k) ]
    | CSeq c1 c2 =>
        compile_cmd c1 n (n + cmd_size c1) ++ compile_cmd c2 (n + cmd_size c1) k
    | CIf p c1 c2 =>
        Blk (id_asgns g_sig) (FIf p (S n) (S n + cmd_size c1))
          :: compile_cmd c1 (S n) k ++ compile_cmd c2 (S n + cmd_size c1) k
    | CFor i h lo hi c =>
        (* n: initialization; S n: test; S (S n): body;
           S (S n) + cmd_size c: increment.  The test has its own block
           because [FIf] reads the store before its block's assignments. *)
        Blk (List.upd (List.upd (id_asgns g_sig) i lo) h hi) (FGoto (S n))
          :: Blk (id_asgns g_sig) (FIf (EAtom (AWLtu (ALoc i) (ALoc h))) (S (S n)) k)
          :: compile_cmd c (S (S n)) (S (S n) + cmd_size c)
          ++ [ Blk (List.upd (id_asgns g_sig) i (incr_loc i)) (FGoto (S n)) ]
    end.
End WithGsig.

Lemma compile_cmd_length : forall g_sig c n k,
    List.length (compile_cmd g_sig c n k) = cmd_size c.
Proof.
  induction c; intros n k; cbn [compile_cmd cmd_size];
    rewrite ?length_app; cbn [List.length]; rewrite ?length_app, ?IHc1, ?IHc2, ?IHc;
    cbn [List.length]; lia.
Qed.

Lemma Forall2_upd : forall A B (R : A -> B -> Prop) l1 l2 x a b,
    Forall2 R l1 l2 ->
    nth_error l2 x = Some b ->
    R a b ->
    Forall2 R (List.upd l1 x a) l2.
Proof.
  intros A B R l1 l2 x a b H; revert x.
  induction H as [| a1 b1 l1 l2 Hab H IH]; intros x Hx Hr.
  - rewrite List.upd_nil; constructor.
  - destruct x as [| x]; cbn in Hx.
    + injection Hx as ->.
      unfold List.upd, List.upds; cbn.
      rewrite firstn_nil; cbn.
      constructor; assumption.
    + rewrite List.upd_cons_S.
      constructor; [exact Hab | apply IH; assumption].
Qed.

(* Incrementing a word below another one does not wrap around *)
Lemma unsigned_incr : forall m (x y : Zmod m),
    (0 <= m)%Z ->
    (Zmod.unsigned x < Zmod.unsigned y)%Z ->
    Zmod.unsigned (Zmod.add x (Zmod.of_Z m 1)) = (Zmod.unsigned x + 1)%Z.
Proof.
  intros m x y Hm Hxy.
  rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
  destruct (Z.eq_dec m 0) as [-> | Hm0].
  - rewrite !Z.mod_0_r; reflexivity.
  - rewrite Z.add_mod_idemp_r by exact Hm0.
    apply Z.mod_small.
    pose proof (Zmod.unsigned_pos_bound x ltac:(lia)).
    pose proof (Zmod.unsigned_pos_bound y ltac:(lia)).
    lia.
Qed.

Lemma cmd_size_pos : forall c, 1 <= cmd_size c.
Proof.
  induction c; cbn [cmd_size]; lia.
Qed.

(* ===== Block placement ===== *)

(* The blocks [cs] occur in [bs] from index [n] on *)
Definition blocks_at (bs : list block) (n : nat) (cs : list block) : Prop :=
  forall j b, nth_error cs j = Some b -> nth_error bs (n + j) = Some b.

Lemma blocks_at_prefix : forall cs bs,
    blocks_at (cs ++ bs) 0 cs.
Proof.
  unfold blocks_at; intros cs bs j b Hj; cbn [Nat.add].
  rewrite nth_error_app1; [exact Hj |].
  apply nth_error_Some; rewrite Hj; discriminate.
Qed.

Lemma blocks_at_cons : forall bs n b cs,
    blocks_at bs n (b :: cs) ->
    nth_error bs n = Some b /\ blocks_at bs (S n) cs.
Proof.
  unfold blocks_at; intros bs n b cs H; split.
  - rewrite <- (Nat.add_0_r n); apply H; reflexivity.
  - intros j b' Hj.
    rewrite Nat.add_succ_comm; apply H; exact Hj.
Qed.

Lemma blocks_at_app_l : forall bs n cs1 cs2,
    blocks_at bs n (cs1 ++ cs2) -> blocks_at bs n cs1.
Proof.
  unfold blocks_at; intros bs n cs1 cs2 H j b Hj.
  apply H.
  rewrite nth_error_app1; [exact Hj |].
  apply nth_error_Some; rewrite Hj; discriminate.
Qed.

Lemma blocks_at_app_r : forall bs n cs1 cs2,
    blocks_at bs n (cs1 ++ cs2) -> blocks_at bs (n + List.length cs1) cs2.
Proof.
  unfold blocks_at; intros bs n cs1 cs2 H j b Hj.
  rewrite <- Nat.add_assoc; apply H.
  rewrite nth_error_app2 by lia.
  replace (List.length cs1 + j - List.length cs1) with j by lia.
  exact Hj.
Qed.

Section WithWidth.
  Context {W : Width}.

  Definition compile (g_sig : list type) (c : cmd) (s : list value) : cfg :=
    {| sig_blks := {| sig := g_sig;
                      blks := compile_cmd g_sig c 0 (cmd_size c)
                                ++ [ Blk (id_asgns g_sig) FRet ] |};
       str_ptr := {| str := s; ptr := Some 0 |} |}.
End WithWidth.

Section WithMap.
  Context {W : Width}.
  Context {venv : map.map string value} {venv_ok : map.ok venv}.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.

  (* ===== Identity assignments ===== *)

  Lemma interp_loc_expr : forall s y t,
      interp_expr (venv:=venv) s (loc_expr y t)
      = match nth_error s y with Some v => v | None => default_value end.
  Proof.
    destruct t; reflexivity.
  Qed.

  (* Reassigning the locations of [s2] to themselves, in the store [s1 ++ s2] *)
  Lemma id_asgns'_interp : forall g_sig' s1 s2,
      List.length s2 = List.length g_sig' ->
      map (interp_expr (venv:=venv) (s1 ++ s2)) (id_asgns' (List.length s1) g_sig')
      = s2.
  Proof.
    induction g_sig' as [| t g_sig' IH]; intros s1 s2 Hlen.
    - destruct s2; [reflexivity | discriminate].
    - destruct s2 as [| v s2]; [discriminate |].
      cbn [id_asgns' map].
      rewrite interp_loc_expr, nth_error_app2, Nat.sub_diag by lia; cbn.
      f_equal.
      replace (S (List.length s1)) with (List.length (s1 ++ [v]))
        by (rewrite length_app; cbn; lia).
      replace (s1 ++ v :: s2) with ((s1 ++ [v]) ++ s2)
        by (rewrite <- app_assoc; reflexivity).
      apply IH; cbn in Hlen; lia.
  Qed.

  Lemma id_asgns_interp : forall g_sig s,
      List.length s = List.length g_sig ->
      map (interp_expr (venv:=venv) s) (id_asgns g_sig) = s.
  Proof.
    intros g_sig s Hlen.
    exact (id_asgns'_interp g_sig [] s Hlen).
  Qed.

  (* ===== Running blocks ===== *)

  Lemma cfg_step_blk : forall g_s s n asgns fl,
      nth_error g_s.(blks) n = Some (Blk asgns fl) ->
      cfg_step (venv:=venv) g_s {| str := s; ptr := Some n |}
      = Some {| str := map (interp_expr (venv:=venv) s) asgns;
                ptr := flow_step (venv:=venv) s fl |}.
  Proof.
    intros g_s s n asgns fl H.
    unfold cfg_step; cbn [ptr str].
    rewrite H; reflexivity.
  Qed.

  Lemma interp_incr_loc : forall s i w,
      nth_error s i = Some (VWord w) ->
      interp_expr (venv:=venv) s (incr_loc i) = VWord (Zmod.add w (Zmod.of_Z _ 1)).
  Proof.
    intros s i w H.
    cbn; rewrite H; reflexivity.
  Qed.

  Lemma value_word_cases : forall v : value,
      (exists w, v = VWord w) \/ (forall w, v <> VWord w).
  Proof.
    destruct v; try (left; eexists; reflexivity).
    all: right; intros w Hw; discriminate Hw.
  Qed.

  (* From the test block of a loop, with [i] holding [wi], [h] holding [wu],
     and [r] iterations left, the loop runs to [k] with the store the
     remaining iterations give. *)
  Lemma for_loop_sim : forall g_sig g_s n k i h c,
      nth_error g_s.(blks) (S n)
      = Some (Blk (id_asgns g_sig)
                (FIf (EAtom (AWLtu (ALoc i) (ALoc h))) (S (S n)) k)) ->
      nth_error g_s.(blks) (S (S n) + cmd_size c)
      = Some (Blk (List.upd (id_asgns g_sig) i (incr_loc i)) (FGoto (S n))) ->
      (forall s, List.length s = List.length g_sig ->
                 exists t, cfg_steps (venv:=venv) g_s {| str := s; ptr := Some (S (S n)) |} t
                           = Some {| str := interp_cmd (venv:=venv) c s;
                                     ptr := Some (S (S n) + cmd_size c) |}) ->
      i <> h -> ~ assigns c i -> ~ assigns c h ->
      forall r s (wi wu : bits width),
        List.length s = List.length g_sig ->
        nth_error s i = Some (VWord wi) ->
        nth_error s h = Some (VWord wu) ->
        r = Z.to_nat (Zmod.unsigned wu - Zmod.unsigned wi) ->
        exists t, cfg_steps (venv:=venv) g_s {| str := s; ptr := Some (S n) |} t
                  = Some {| str := Nat.iter r
                                     (fun s => let s' := interp_cmd (venv:=venv) c s in
                                               List.upd s' i (interp_expr (venv:=venv) s' (incr_loc i)))
                                     s;
                            ptr := Some k |}.
  Proof.
    intros g_sig g_s n k i h c Htest Hincr Hbody Hih Hci Hch.
    induction r as [| r IH]; intros s wi wu Hlen Hi Hh Hr.
    - (* the test fails *)
      exists 1; cbn [cfg_steps].
      rewrite cfg_step_blk with (1 := Htest), id_asgns_interp by exact Hlen.
      cbn [flow_step interp_expr interp_aexpr]; rewrite Hi, Hh.
      destruct (Z.ltb_spec (Zmod.unsigned wi) (Zmod.unsigned wu)); [lia |].
      reflexivity.
    - (* the test succeeds: run the body, increment, and loop *)
      assert (Hlt : (Zmod.unsigned wi < Zmod.unsigned wu)%Z) by lia.
      destruct (Hbody s Hlen) as [tb Htb].
      pose (s1 := interp_cmd (venv:=venv) c s).
      assert (Hs1i : nth_error s1 i = Some (VWord wi))
        by (unfold s1; rewrite interp_cmd_unassigned by exact Hci; exact Hi).
      assert (Hs1h : nth_error s1 h = Some (VWord wu))
        by (unfold s1; rewrite interp_cmd_unassigned by exact Hch; exact Hh).
      assert (Hlen1 : List.length s1 = List.length g_sig)
        by (unfold s1; rewrite interp_cmd_length; exact Hlen).
      pose (s2 := List.upd s1 i (interp_expr (venv:=venv) s1 (incr_loc i))).
      assert (Hi1 : i < List.length s1)
        by (apply nth_error_Some; rewrite Hs1i; discriminate).
      destruct (IH s2 (Zmod.add wi (Zmod.of_Z _ 1)) wu) as [t' Ht'].
      + unfold s2; rewrite List.upd_length; exact Hlen1.
      + unfold s2; rewrite interp_incr_loc with (1 := Hs1i).
        apply List.nth_error_upd_same; exact Hi1.
      + unfold s2; rewrite List.nth_error_upd_diff by congruence; exact Hs1h.
      + rewrite unsigned_incr with (y := wu) by (try apply Z.pow_nonneg; lia).
        lia.
      + exists (1 + tb + 1 + t').
        rewrite Nat.iter_succ_r.
        eapply cfg_steps_trans; [| exact Ht'].
        eapply cfg_steps_trans.
        2:{ cbn [cfg_steps].
            rewrite cfg_step_blk with (1 := Hincr), map_upd, id_asgns_interp
              by exact Hlen1.
            reflexivity. }
        eapply cfg_steps_trans; [| exact Htb].
        cbn [cfg_steps].
        rewrite cfg_step_blk with (1 := Htest), id_asgns_interp by exact Hlen.
        cbn [flow_step interp_expr interp_aexpr]; rewrite Hi, Hh.
        destruct (Z.ltb_spec (Zmod.unsigned wi) (Zmod.unsigned wu)); [| lia].
        reflexivity.
  Qed.

  (* ===== Simulation ===== *)

  (* Entered at [n] with store [s], the compiled blocks of [c] reach [k] with
     the store [interp_cmd c s]. *)
  Lemma compile_cmd_sim : forall g_sig c g_s n k s,
      well_typed_cmd (tenv:=tenv) g_sig c ->
      blocks_at g_s.(blks) n (compile_cmd g_sig c n k) ->
      List.length s = List.length g_sig ->
      exists t, cfg_steps (venv:=venv) g_s {| str := s; ptr := Some n |} t
                = Some {| str := interp_cmd (venv:=venv) c s; ptr := Some k |}.
  Proof.
    intros g_sig c.
    induction c as [| c1 IHc1 c2 IHc2 | x e | p c1 IHc1 c2 IHc2 | i h lo hi c IHc];
      intros g_s n k s Hwt Hat Hlen;
      inversion Hwt; subst; cbn [compile_cmd] in Hat; cbn [interp_cmd].
    - (* CSkip *)
      apply blocks_at_cons in Hat as [Hb _].
      exists 1; cbn [cfg_steps].
      rewrite cfg_step_blk with (1 := Hb), id_asgns_interp by exact Hlen.
      reflexivity.
    - (* CSeq *)
      pose proof (blocks_at_app_l _ _ _ _ Hat) as Hat1.
      apply blocks_at_app_r in Hat; rewrite compile_cmd_length in Hat.
      destruct (IHc1 g_s n (n + cmd_size c1) s ltac:(assumption) Hat1 Hlen) as [t1 Ht1].
      destruct (IHc2 g_s (n + cmd_size c1) k (interp_cmd (venv:=venv) c1 s)
                  ltac:(assumption) Hat ltac:(rewrite interp_cmd_length; exact Hlen))
        as [t2 Ht2].
      exists (t1 + t2); eapply cfg_steps_trans; [exact Ht1 | exact Ht2].
    - (* CAssign *)
      apply blocks_at_cons in Hat as [Hb _].
      exists 1; cbn [cfg_steps].
      rewrite cfg_step_blk with (1 := Hb), map_upd, id_asgns_interp by exact Hlen.
      reflexivity.
    - (* CIf *)
      apply blocks_at_cons in Hat as [Hb Hat].
      pose proof (blocks_at_app_l _ _ _ _ Hat) as Hat1.
      apply blocks_at_app_r in Hat; rewrite compile_cmd_length in Hat.
      assert (Hstep : cfg_steps (venv:=venv) g_s {| str := s; ptr := Some n |} 1
                      = Some {| str := s;
                                ptr := flow_step (venv:=venv) s
                                         (FIf p (S n) (S n + cmd_size c1)) |}).
      { cbn [cfg_steps].
        rewrite cfg_step_blk with (1 := Hb), id_asgns_interp by exact Hlen.
        reflexivity. }
      cbn [flow_step] in Hstep.
      destruct (IHc1 g_s (S n) k s ltac:(assumption) Hat1 Hlen) as [t1 Ht1].
      destruct (IHc2 g_s (S n + cmd_size c1) k s ltac:(assumption) Hat Hlen) as [t2 Ht2].
      remember (interp_expr (venv:=venv) s p) as v eqn:Hv; clear Hv.
      destruct v; try (exists (1 + t2); eapply cfg_steps_trans; [exact Hstep | exact Ht2]).
      lazymatch goal with
      | |- context[match ?b with true => _ | false => _ end] => destruct b
      end.
      + exists (1 + t1); eapply cfg_steps_trans; [exact Hstep | exact Ht1].
      + exists (1 + t2); eapply cfg_steps_trans; [exact Hstep | exact Ht2].
    - (* CFor *)
      apply blocks_at_cons in Hat as [Hinit Hat].
      apply blocks_at_cons in Hat as [Htest Hat].
      pose proof (blocks_at_app_l _ _ _ _ Hat) as Hatc.
      apply blocks_at_app_r in Hat; rewrite compile_cmd_length in Hat.
      apply blocks_at_cons in Hat as [Hincr _].
      assert (Hinit_step :
               cfg_steps (venv:=venv) g_s {| str := s; ptr := Some n |} 1
               = Some {| str := List.upd (List.upd s i (interp_expr (venv:=venv) s lo))
                                  h (interp_expr (venv:=venv) s hi);
                         ptr := Some (S n) |}).
      { cbn [cfg_steps].
        rewrite cfg_step_blk with (1 := Hinit), !map_upd, id_asgns_interp by exact Hlen.
        reflexivity. }
      assert (Hbody : forall s',
                 List.length s' = List.length g_sig ->
                 exists t, cfg_steps (venv:=venv) g_s
                             {| str := s'; ptr := Some (S (S n)) |} t
                           = Some {| str := interp_cmd (venv:=venv) c s';
                                     ptr := Some (S (S n) + cmd_size c) |}).
      { intros s' Hlen'; eapply IHc; eassumption. }
      assert (Hi_lt : i < List.length s)
        by (rewrite Hlen; apply nth_error_Some; congruence).
      assert (Hh_lt : h < List.length s)
        by (rewrite Hlen; apply nth_error_Some; congruence).
      remember (interp_expr (venv:=venv) s lo) as vlo eqn:Hvlo; clear Hvlo.
      remember (interp_expr (venv:=venv) s hi) as vhi eqn:Hvhi; clear Hvhi.
      pose (s1 := List.upd (List.upd s i vlo) h vhi).
      assert (Hs1i : nth_error s1 i = Some vlo).
      { unfold s1; rewrite List.nth_error_upd_diff by congruence.
        apply List.nth_error_upd_same; exact Hi_lt. }
      assert (Hs1h : nth_error s1 h = Some vhi).
      { unfold s1; apply List.nth_error_upd_same.
        rewrite List.upd_length; exact Hh_lt. }
      assert (Hlen1 : List.length s1 = List.length g_sig)
        by (unfold s1; rewrite !List.upd_length; exact Hlen).
      (* When a bound is not a word, the loop exits at once *)
      assert (Hexit : cfg_steps (venv:=venv) g_s {| str := s; ptr := Some n |} (1 + 1)
                      = Some {| str := s1;
                                ptr := flow_step (venv:=venv) s1
                                         (FIf (EAtom (AWLtu (ALoc i) (ALoc h)))
                                            (S (S n)) k) |}).
      { eapply cfg_steps_trans; [exact Hinit_step |].
        cbn [cfg_steps].
        rewrite cfg_step_blk with (1 := Htest), id_asgns_interp by exact Hlen1.
        reflexivity. }
      cbn [flow_step interp_expr interp_aexpr] in Hexit; rewrite Hs1i, Hs1h in Hexit.
      destruct (value_word_cases vlo) as [[wl ->] | Hnl].
      + destruct (value_word_cases vhi) as [[wu ->] | Hnh].
        * destruct (for_loop_sim g_sig g_s n k i h c Htest Hincr Hbody
                      ltac:(assumption) ltac:(assumption) ltac:(assumption)
                      _ s1 wl wu Hlen1 Hs1i Hs1h eq_refl) as [t Ht].
          exists (1 + t); eapply cfg_steps_trans; [exact Hinit_step | exact Ht].
        * exists (1 + 1); rewrite Hexit.
          destruct vhi; try reflexivity.
          exfalso; eapply Hnh; reflexivity.
      + exists (1 + 1); rewrite Hexit.
        destruct vlo; try reflexivity.
        exfalso; eapply Hnl; reflexivity.
  Qed.

  (* ===== Typing ===== *)

  Lemma loc_expr_typed : forall g_sig y t,
      nth_error g_sig y = Some t ->
      type_wf t -> loc_type t ->
      type_of_expr (tenv:=tenv) g_sig (loc_expr y t) t.
  Proof.
    intros g_sig y t Hy Hwf Hloc.
    inversion Hwf; subst; cbn in Hloc |- *.
    1-4: constructor; constructor; [exact Hy | exact I].
    - contradiction.
    - constructor; exact Hy.
  Qed.

  Lemma id_asgns'_typed : forall g_sig sig2 sig1,
      g_sig = sig1 ++ sig2 ->
      sig_wf g_sig -> Forall loc_type g_sig ->
      Forall2 (type_of_expr (tenv:=tenv) g_sig) (id_asgns' (List.length sig1) sig2) sig2.
  Proof.
    intros g_sig sig2; induction sig2 as [| t sig2 IH]; intros sig1 Hg Hwf Hloc.
    - constructor.
    - cbn [id_asgns']; constructor.
      + assert (Ht : nth_error g_sig (List.length sig1) = Some t)
          by (rewrite Hg, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        apply loc_expr_typed; [exact Ht | |].
        * eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Ht].
        * eapply Forall_forall; [exact Hloc | eapply nth_error_In; exact Ht].
      + replace (S (List.length sig1)) with (List.length (sig1 ++ [t]))
          by (rewrite length_app; cbn; lia).
        apply IH; [| exact Hwf | exact Hloc].
        rewrite Hg, <- app_assoc; reflexivity.
  Qed.

  Lemma id_asgns_typed : forall g_sig,
      sig_wf g_sig -> Forall loc_type g_sig ->
      well_typed_asgns (tenv:=tenv) g_sig (id_asgns g_sig).
  Proof.
    intros g_sig Hwf Hloc.
    exact (id_asgns'_typed g_sig g_sig [] eq_refl Hwf Hloc).
  Qed.

  (* The blocks of [c], placed at [n], with jumps to [k], are well typed in a
     CFG of [N] blocks. *)
  Lemma compile_cmd_typed : forall g_sig c n k N,
      sig_wf g_sig -> Forall loc_type g_sig ->
      well_typed_cmd (tenv:=tenv) g_sig c ->
      n + cmd_size c <= N -> k < N ->
      Forall (well_typed_block (tenv:=tenv) g_sig N) (compile_cmd g_sig c n k).
  Proof.
    intros g_sig c.
    induction c as [| c1 IHc1 c2 IHc2 | x e | p c1 IHc1 c2 IHc2 | i h lo hi c IHc];
      intros n k N Hwf Hloc Hwt Hn Hk;
      inversion Hwt; subst; cbn [compile_cmd cmd_size] in *.
    - (* CSkip *)
      repeat constructor; [apply id_asgns_typed; assumption | exact Hk].
    - (* CSeq *)
      pose proof (cmd_size_pos c2).
      apply Forall_app; split.
      + apply IHc1; auto; lia.
      + apply IHc2; auto; lia.
    - (* CAssign *)
      constructor; [| constructor]; split.
      + eapply Forall2_upd; [apply id_asgns_typed; assumption | eassumption | eassumption].
      + constructor; exact Hk.
    - (* CIf *)
      pose proof (cmd_size_pos c1); pose proof (cmd_size_pos c2).
      constructor; [split |].
      + apply id_asgns_typed; assumption.
      + constructor; [lia | lia | assumption].
      + apply Forall_app; split.
        * apply IHc1; auto; lia.
        * apply IHc2; auto; lia.
    - (* CFor *)
      constructor; [split |].
      + (* initialization *)
        eapply Forall2_upd; [eapply Forall2_upd | |];
          [apply id_asgns_typed; assumption | eassumption ..].
      + constructor; lia.
      + constructor; [split |].
        * (* test *)
          apply id_asgns_typed; assumption.
        * constructor; [lia | exact Hk |].
          apply TEAtom, TAWLtu; (apply TALoc; [assumption | exact I]).
        * apply Forall_app; split.
          -- apply IHc; auto; lia.
          -- (* increment *)
             constructor; [split | constructor].
             ++ eapply Forall2_upd; [apply id_asgns_typed; assumption | eassumption |].
                apply TEAtom, TAWAdd; [apply TALoc; [eassumption | exact I] | apply TAWord].
             ++ constructor; lia.
  Qed.

  (* The compiled CFG is well typed, and runs to completion with the store the
     structured semantics gives. *)
  Definition compile_correct_statement : Prop :=
    forall g_sig c s,
      sig_wf g_sig ->
      Forall loc_type g_sig ->
      well_typed_cmd (tenv:=tenv) g_sig c ->
      str_wf g_sig s ->
      well_typed_cfg (tenv:=tenv) (compile g_sig c s) /\
        exists t, cfg_steps (venv:=venv) (compile g_sig c s).(sig_blks)
                    (compile g_sig c s).(str_ptr) t
                  = Some {| str := interp_cmd (venv:=venv) c s; ptr := None |}.

  Theorem compile_correct : compile_correct_statement.
  Proof.
    unfold compile_correct_statement; intros g_sig c s Hwf Hloc Hwt Hstr.
    assert (Hlen : List.length s = List.length g_sig)
      by (eapply Forall2_length; exact Hstr).
    assert (Hnum : List.length (compile_cmd g_sig c 0 (cmd_size c)
                                  ++ [Blk (id_asgns g_sig) FRet])
                   = cmd_size c + 1)
      by (rewrite length_app, compile_cmd_length; reflexivity).
    split.
    - (* typing *)
      unfold well_typed_cfg, compile; cbn [sig_blks str_ptr sig blks str ptr].
      rewrite Hnum.
      split; [exact Hwf |].
      split; [| split; [exact Hstr | lia]].
      apply Forall_app; split.
      + apply compile_cmd_typed; auto; lia.
      + constructor; [split | constructor].
        * apply id_asgns_typed; assumption.
        * constructor.
    - (* run: the blocks of [c], then the returning block *)
      destruct (compile_cmd_sim g_sig c (compile g_sig c s).(sig_blks) 0 (cmd_size c) s
                  Hwt (blocks_at_prefix _ _) Hlen) as [t Ht].
      exists (t + 1).
      eapply cfg_steps_trans; [exact Ht |].
      cbn [cfg_steps].
      rewrite cfg_step_blk with (asgns := id_asgns g_sig) (fl := FRet).
      + rewrite id_asgns_interp by (rewrite interp_cmd_length; exact Hlen).
        reflexivity.
      + cbn [compile sig_blks blks].
        rewrite nth_error_app2 by (rewrite compile_cmd_length; lia).
        rewrite compile_cmd_length, Nat.sub_diag; reflexivity.
  Qed.
End WithMap.
