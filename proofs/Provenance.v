(* Origins introduced by the body of a callee and those inherited from its
   arguments travel separately. The argument flag conservatively selects all
   argument dependencies, matching the current function summaries. *)
From Coq Require Import List Bool.
Import ListNotations.

Inductive origin := argument | external | assumption.

Definition at_call (depends : bool) (direct : list origin)
    (arguments : list (list origin)) : list origin :=
  direct ++ (if depends then concat arguments else []).

Theorem origin_at_call : forall o depends direct arguments,
  In o (at_call depends direct arguments) <->
  In o direct \/ (depends = true /\ exists arg, In arg arguments /\ In o arg).
Proof.
  intros o [] direct arguments; unfold at_call;
    rewrite in_app_iff; simpl.
  - rewrite in_concat. firstorder.
  - firstorder discriminate.
Qed.

Definition returned (value : list origin) (selectors : list (list origin)) :=
  value ++ concat selectors.

Theorem origin_from_selector : forall o value selectors selector,
  In selector selectors -> In o selector ->
  In o (returned value selectors).
Proof.
  intros. unfold returned. apply in_or_app. right.
  apply in_concat. eauto.
Qed.
