(* Straight-line x86-64 register fragment. Input ECX contains an opaque u16,
   EDX is zero. Counts, addresses, completion and the fixed instruction
   sequence are public. Reads of a secret register and exceptions/interrupts
   are outside the observation model. The two MOV forms leave FLAGS alone.
   All writes to 32-bit registers clear their upper halves in 64-bit mode. *)
From Coq Require Import List NArith Bool.
Import ListNotations.
Inductive ins := copy_cd | copy_dc | clear_c | clear_d.
Record regs (A : Type) := pair { c : A; d : A }.
Arguments pair {A} _ _.
Arguments c {A} _.
Arguments d {A} _.

Definition step {A} (zero : A) (op : ins) (s : regs A) : regs A :=
  match op with
  | copy_cd => pair (c s) (c s)
  | copy_dc => pair (d s) (d s)
  | clear_c => pair zero (d s)
  | clear_d => pair (c s) zero
  end.

Fixpoint run {A} (zero : A) (ops : list ins) (s : regs A) :=
  match ops with
  | [] => s
  | op :: rest => run zero rest (step zero op s)
  end.

(* Instruction boundaries come from consuming actual bytes. The entire
   buffer must decode. There are no indirect jumps, memory operands or calls. *)
Fixpoint decode (bytes : list nat) : option (list ins) :=
  match bytes with
  | [] => Some []
  | 137 :: 202 :: rest => option_map (cons copy_cd) (decode rest)
  | 137 :: 209 :: rest => option_map (cons copy_dc) (decode rest)
  | 185 :: 0 :: 0 :: 0 :: 0 :: rest => option_map (cons clear_c) (decode rest)
  | 186 :: 0 :: 0 :: 0 :: 0 :: rest => option_map (cons clear_d) (decode rest)
  | _ => None
  end.

Definition clean (ops : list ins) : bool :=
  let tags := run false ops (pair true false) in
  negb (orb (c tags) (d tags)).

Definition check (bytes : list nat) :=
  match decode bytes with Some ops => clean ops | None => false end.

Definition represents (input : N) (tags : regs bool) (s : regs N) :=
  s = pair (if c tags then input else 0%N) (if d tags then input else 0%N).

Lemma tracks_run input ops : forall tags s,
  represents input tags s ->
  represents input (run false ops tags) (run 0%N ops s).
Proof.
  induction ops as [|op ops IH]; simpl; auto.
  intros tags s H. apply IH. unfold represents in *. subst s.
  destruct op; reflexivity.
Qed.

Theorem validated_exit_clears_all bytes :
  check bytes = true ->
  exists ops, decode bytes = Some ops /\
  forall input : N, run 0%N ops (pair input 0%N) = pair 0%N 0%N.
Proof.
  unfold check. destruct (decode bytes) as [ops|] eqn:E; [|discriminate].
  intro H. exists ops. split; [reflexivity|]. intro input.
  pose proof (tracks_run input ops (pair true false) (pair input 0%N) eq_refl) as T.
  unfold clean in H. unfold represents in T.
  destruct (run false ops (pair true false)) as [a b]. destruct a,b; simpl in *; congruence.
Qed.

(* This projection contains all observations of a completed fragment in the
   stated model: fetched instruction boundaries in order and final registers.
   Fetch starts at a public address, so the lengths also determine addresses. *)
Definition width (op : ins) := match op with copy_cd | copy_dc => 2 | _ => 5 end.
Definition observation ops input := (map width ops, run 0%N ops (pair input 0%N)).
Theorem validated_observation_independent bytes ops :
  check bytes = true -> decode bytes = Some ops ->
  forall x y, observation ops x = observation ops y.
Proof.
  intros H E x y. destruct (validated_exit_clears_all bytes H) as [actual [D Z]].
  rewrite E in D. inversion D; subst. unfold observation. rewrite !Z. reflexivity.
Qed.

Example copied_then_cleared : check [137;202;185;0;0;0;0;186;0;0;0;0] = true.
Proof. reflexivity. Qed.
Example residual_copy : check [137;202;185;0;0;0;0] = false.
Proof. reflexivity. Qed.