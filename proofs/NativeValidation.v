(* Abstract obligations and byte-range rules for public native validation.
   Instruction decoding, symbolic identities, and the OS remain premises. *)
From Coq Require Import List Arith Bool Lia.
Require Import PublicIntegers.
Import ListNotations.

Definition contract := list word -> Prop.

Inductive operation :=
| arithmetic_operation (op : arithmetic) (left right : word)
| call_operation (precondition : contract) (actuals : list word).

Definition justified (op : operation) : Prop :=
  match op with
  | arithmetic_operation ar a b =>
      exists result : word, computes ar (number a) (number b) (number result)
  | call_operation requires actuals => requires actuals
  end.

(* Each decoded arithmetic or call event consumes the next obligation,
   including when its result never contributes to a returned value. *)
Inductive matches_operations : list operation -> list operation -> Prop :=
| matches_empty : matches_operations [] []
| matches_next op decoded semantic : matches_operations decoded semantic ->
    matches_operations (op :: decoded) (op :: semantic).

Theorem matched_operations_are_justified : forall decoded semantic,
  matches_operations decoded semantic -> Forall justified semantic ->
  Forall justified decoded.
Proof. intros decoded semantic matched. induction matched; intros checked; inversion checked; subst; auto. Qed.

Theorem checked_division_is_defined : forall a b,
  justified (arithmetic_operation divide a b) -> number b <> 0.
Proof. intros a b [result [nonzero _]]. exact nonzero. Qed.

Theorem checked_remainder_is_defined : forall a b,
  justified (arithmetic_operation remainder a b) -> number b <> 0.
Proof. intros a b [result [nonzero _]]. exact nonzero. Qed.

Theorem modular_call_returns_under_contract : forall pre actuals
  (body : list word -> word -> Prop) (post : word -> Prop),
  justified (call_operation pre actuals) ->
  (forall args, pre args -> exists result : word, body args result /\ post result) ->
  exists result, body actuals result /\ post result.
Proof. intros pre actuals body post valid callee. now apply callee. Qed.

Inductive plan :=
| finish (operations : list operation) (result : word)
| guard (operations : list operation) (condition : bool) (yes no : plan).

Fixpoint active_operations (p : plan) : list operation :=
  match p with
  | finish ops _ => ops
  | guard ops cond yes no => ops ++ active_operations (if cond then yes else no)
  end.

Fixpoint public_result (p : plan) : word :=
  match p with
  | finish _ result => result
  | guard _ cond yes no => public_result (if cond then yes else no)
  end.

Inductive matches_plan : plan -> plan -> Prop :=
| matches_finish machine semantic w : matches_operations machine semantic ->
    matches_plan (finish machine w) (finish semantic w)
| matches_guard machine semantic condition my mn sy sn :
    matches_operations machine semantic -> matches_plan my sy -> matches_plan mn sn ->
    matches_plan (guard machine condition my mn) (guard semantic condition sy sn).

Theorem matching_plan_preserves_result_and_safety : forall machine semantic,
  matches_plan machine semantic -> Forall justified (active_operations semantic) ->
  public_result machine = public_result semantic /\ Forall justified (active_operations machine).
Proof.
  intros machine semantic agreement. induction agreement; intros valid; simpl in *.
  - split; [reflexivity | eapply matched_operations_are_justified; eauto].
  - apply Forall_app in valid as [prefix rest]. destruct condition; simpl in *.
    + destruct (IHagreement1 rest). split; [assumption | apply Forall_app; eauto using matched_operations_are_justified].
    + destruct (IHagreement2 rest). split; [assumption | apply Forall_app; eauto using matched_operations_are_justified].
Qed.

Inductive width := byte | word16 | dword | qword.
Definition bytes (w : width) : nat :=
  match w with byte => 1 | word16 => 2 | dword => 4 | qword => 8 end.
Record cell := { offset : nat; cell_width : width; contents : nat }.

Definition outside (start count : nat) (c : cell) : bool :=
  (start + count <=? offset c) || (offset c + bytes (cell_width c) <=? start).

Definition invalidate start count (memory : list cell) := filter (outside start count) memory.
Definition write (location : nat) (w : width) value memory :=
  {| offset := location; cell_width := w; contents := value |} ::
  invalidate location (bytes w) memory.

Theorem invalidation_preserves_only_disjoint_cells : forall start count memory c,
  In c (invalidate start count memory) ->
  start + count <= offset c \/ offset c + bytes (cell_width c) <= start.
Proof.
  intros start count memory c member. apply filter_In in member as [_ keep].
  unfold outside in keep. apply orb_true_iff in keep as [before | after];
    [left; now apply Nat.leb_le | right; now apply Nat.leb_le].
Qed.

Corollary a_write_defines_its_whole_cell : forall location w value memory c,
  In c (write location w value memory) ->
  c = {| offset := location; cell_width := w; contents := value |} \/
  location + bytes w <= offset c \/ offset c + bytes (cell_width c) <= location.
Proof.
  intros location w value memory c [same | retained].
  - left. symmetry. exact same.
  - right. eapply invalidation_preserves_only_disjoint_cells. exact retained.
Qed.

Definition load (location : nat) (w : width) (memory : list cell) : option cell :=
  find (fun c => (location =? offset c) && (bytes w =? bytes (cell_width c))) memory.

Theorem load_requires_exact_cell : forall location w memory c,
  load location w memory = Some c ->
  In c memory /\ offset c = location /\ cell_width c = w.
Proof.
  intros location w memory c found. unfold load in found.
  apply find_some in found as [member exact_cell].
  apply andb_true_iff in exact_cell as [at_location has_width].
  apply Nat.eqb_eq in at_location. split; [exact member |].
  split; [symmetry; exact at_location |].
  destruct w, (cell_width c); simpl in has_width; congruence.
Qed.

Fixpoint stack_cost (frames : list nat) : nat :=
  match frames with [] => 0 | frame :: rest => frame + 8 + stack_cost rest end.

Theorem aggregate_stack_includes_saved_returns : forall frames stride,
  Forall (fun n => n + 8 <= stride) frames -> stack_cost frames <= stride * length frames.
Proof.
  intros frames stride small. induction small.
  - simpl. rewrite Nat.mul_0_r. lia.
  - change (x + 8 + stack_cost l <= stride * S (length l)).
    rewrite Nat.mul_succ_r. lia.
Qed.

Corollary aggregate_with_startup_fits_budget : forall frames stride depth startup startup_limit,
  Forall (fun n => n + 8 <= stride) frames -> length frames <= depth -> startup <= startup_limit ->
  startup + stack_cost frames <= startup_limit + stride * depth.
Proof.
  intros frames stride depth startup startup_limit small height entry.
  apply Nat.add_le_mono; [exact entry |].
  transitivity (stride * length frames).
  - now apply aggregate_stack_includes_saved_returns.
  - now apply Nat.mul_le_mono_l.
Qed.

Theorem call_stack_alignment : forall entry frame after aligned_entry aligned_frame,
  entry = 16 * aligned_entry + 8 -> frame = 16 * aligned_frame + 8 ->
  after + frame = entry -> exists aligned, after = 16 * aligned.
Proof. intros. exists (aligned_entry - aligned_frame). lia. Qed.

Theorem matched_frame_release_preserves_return_address : forall entry after frame restored,
  after + frame = entry -> restored = after + frame -> restored = entry.
Proof. intros. congruence. Qed.

Inductive abi := windows_x64 | linux_x64.
Definition register_arguments (target : abi) : nat :=
  match target with windows_x64 => 4 | linux_x64 => 6 end.
Definition shadow_bytes (target : abi) : nat :=
  match target with windows_x64 => 32 | linux_x64 => 0 end.
Definition stack_argument target index :=
  shadow_bytes target + (index - register_arguments target) * 8.

Theorem caller_and_callee_agree_on_stack_argument : forall target index caller entry bottom frame,
  register_arguments target <= index -> bottom + frame = entry -> entry + 8 = caller ->
  bottom + (frame + 8 + stack_argument target index) = caller + stack_argument target index.
Proof. intros. lia. Qed.

Theorem local_store_does_not_touch_saved_return : forall bottom frame entry location w,
  bottom + frame = entry -> location + bytes w <= frame ->
  bottom + location + bytes w <= entry.
Proof. intros. lia. Qed.

Theorem each_probed_frame_stays_within_one_stride : forall caller entry bottom frame stride,
  entry + 8 = caller -> bottom + frame = entry -> frame + 8 <= stride ->
  caller <= bottom + stride.
Proof. intros. lia. Qed.
