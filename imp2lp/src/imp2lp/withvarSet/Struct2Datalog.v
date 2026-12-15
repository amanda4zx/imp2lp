From imp2lp.withvarSet Require Import Expr SrcLang StructLang Struct2Src
  Intermediate Utils TargetLang Src2IR IR2Datalog ResRules Src2Datalog.
From imp2lp Require Import Value.
From Stdlib Require Import List String.
From Datalog Require Import Datalog.
From coqutil Require Import Map.Interface.

Import ListNotations.

(* The whole pipeline: from the structured language, through the CFG language
   ([Struct2Src]), to plain Datalog with result relations ([Src2Datalog]). *)

Section WithMap.
  Context {W : Width}.
  Context {context : map.map dvar dvalue} {context_ok : map.ok context}.
  Context {value_set : map.map (list dvalue) unit} {value_set_ok : map.ok value_set}.
  Context {context' : map.map var' dvalue} {context'_ok : map.ok context'}.
  Context {tenv : map.map String.string type} {tenv_ok : map.ok tenv}.
  Context {venv : map.map String.string Value.value} {venv_ok : map.ok venv}.

  (* The Datalog program for the command [c] run from the store [s] *)
  Definition compile (g_sig : list type) (c : cmd) (s : list Value.value) : program :=
    Src2Datalog.compile (Struct2Src.compile g_sig c s).

  (* Every fact the Datalog program derives on the result relation of a
     location is a row of that location's value in the store the structured
     semantics gives. *)
  Theorem compile_result_sound :
    forall g_sig c s (x : nat) (vs : list dvalue),
      sig_wf g_sig ->
      Forall loc_type g_sig ->
      well_typed_cmd (tenv:=tenv) g_sig c ->
      str_wf g_sig s ->
      program.interp (compile g_sig c s) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x;
                        normal_fact.args := vs |}) ->
      exists v,
        nth_error (interp_cmd (venv:=venv) c s) x = Some v /\
          In vs (lower_value v).
  Proof.
    intros g_sig c s x vs Hwf Hloc Hwt Hstr Hd.
    destruct (compile_correct (venv:=venv) (tenv:=tenv) g_sig c s Hwf Hloc Hwt Hstr)
      as [Hwtc [t Ht]].
    unfold compile in Hd.
    destruct (Src2Datalog.compile_result_sound _ x vs Hwtc Hd)
      as [ts [g_d [v [Hsteps [Hptr [Hnth Hin]]]]]].
    pose proof (cfg_steps_stopped_unique _ _ _ _ _ _ Hsteps Hptr Ht eq_refl) as ->.
    exists v; split; assumption.
  Qed.

  (* Every row of the value of a location, in the store the structured
     semantics gives, is a fact the Datalog program derives on that location's
     result relation. *)
  Theorem compile_result_complete :
    forall g_sig c s (x : nat) (v : Value.value) (vs : list dvalue),
      sig_wf g_sig ->
      Forall loc_type g_sig ->
      well_typed_cmd (tenv:=tenv) g_sig c ->
      str_wf g_sig s ->
      nth_error (interp_cmd (venv:=venv) c s) x = Some v ->
      In vs (lower_value v) ->
      program.interp (compile g_sig c s) (fun _ => False)
        (fact.normal {| normal_fact.rel := res_rel' x;
                        normal_fact.args := vs |}).
  Proof.
    intros g_sig c s x v vs Hwf Hloc Hwt Hstr Hnth Hin.
    destruct (compile_correct (venv:=venv) (tenv:=tenv) g_sig c s Hwf Hloc Hwt Hstr)
      as [Hwtc [t Ht]].
    unfold compile.
    eapply Src2Datalog.compile_result_complete;
      [exact Hwtc | exact Ht | reflexivity | exact Hnth | exact Hin].
  Qed.

  (* The two directions together: the result relation of a location holds
     exactly the rows of its value in the store the structured semantics
     gives.  Unlike the CFG version, no run needs to be assumed: structured
     programs always stop. *)
  Corollary compile_result_exact :
    forall g_sig c s (x : nat) (v : Value.value),
      sig_wf g_sig ->
      Forall loc_type g_sig ->
      well_typed_cmd (tenv:=tenv) g_sig c ->
      str_wf g_sig s ->
      nth_error (interp_cmd (venv:=venv) c s) x = Some v ->
      forall vs,
        program.interp (compile g_sig c s) (fun _ => False)
          (fact.normal {| normal_fact.rel := res_rel' x;
                          normal_fact.args := vs |})
        <-> In vs (lower_value v).
  Proof.
    intros g_sig c s x v Hwf Hloc Hwt Hstr Hnth.
    destruct (compile_correct (venv:=venv) (tenv:=tenv) g_sig c s Hwf Hloc Hwt Hstr)
      as [Hwtc [t Ht]].
    exact (Src2Datalog.compile_result_exact _ _ _ x v Hwtc Ht eq_refl Hnth).
  Qed.
End WithMap.
