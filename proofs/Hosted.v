(* Hosted read-and-discard: abstract total comparisons over one linear
   protected slot. No public release exists, so execution can eliminate its
   intermediate results. Acquisition and cleanup are observable, mandatory
   operations. The trusted kernel/provider controls availability. *)
From Coq Require Import Bool List Arith Lia.
Import ListNotations.
Inductive kind := word | boolean.
Inductive value := w (n:nat) | b (v:bool).
Definition class x := match x with w _ => word | b _ => boolean end.
Inductive op := move (k:kind)
             | compare_word (f:nat -> bool)
             | compare_bool (f:bool -> bool).
Definition types o k :=
  match o,k with
  | move word,word => Some word | move boolean,boolean => Some boolean
  | compare_word _,word | compare_bool _,boolean => Some boolean
  | _,_ => None end.
Definition step o x :=
  match o,x with
  | move word,w _ | move boolean,b _ => Some x
  | compare_word f,w n => Some (b (f n))
  | compare_bool f,b v => Some (b (f v))
  | _,_ => None end.
Fixpoint chain {A:Type} (trans:op->A->option A) ops x :=
  match ops with [] => Some x | h::t =>
    match trans h x with None => None | Some v => chain trans t v end end.
Lemma total_chain ops : forall x k,
  chain types ops (class x) = Some k ->
  exists y, chain step ops x = Some y /\ class y = k.
Proof.
  induction ops as [|o t IH]; intros x k H; simpl in *.
  - inversion H; subst. exists x; auto.
  - destruct o as [ty|f|f]; try destruct ty; destruct x; simpl in *;
    try discriminate; eapply IH; exact H.
Qed.
Definition finish {A} (r:nat) (v:option A) := option_map (fun _=>r) v.
Theorem erasure_preserves_public_return ops n k r :
  chain types ops word = Some k ->
  finish r (chain step ops (w n)) = Some r.
Proof.
  intro H. destruct (total_chain ops (w n) k H) as [v [E _]].
  unfold finish. rewrite E. reflexivity.
Qed.

(* One public counter iteration overwrites the next byte. Successful
   mapping, nonwrapping public addresses, a nonzero public extent and
   uninterrupted execution are preconditions. No load uses prior contents. *)
Fixpoint clear (start:nat) (page:list nat) : list nat * list nat :=
  match page with [] => ([],[]) | _::rest =>
    let '(trace,after_page) := clear (S start) rest in
    (start::trace,0::after_page) end.
Theorem clear_trace_and_storage page : forall start,
  clear start page = (seq start (length page), repeat 0 (length page)).
Proof.
  induction page as [|x rest IH]; intro start; simpl; auto.
  rewrite IH. reflexivity.
Qed.
Theorem equal_extent_equal_observation a b start :
  length a = length b -> clear start a = clear start b.
Proof. intro H. rewrite !clear_trace_and_storage,H. reflexivity. Qed.

(* Byte-level entry rule. The checked branch displacement is -11 from
   offset 11, so each non-final iteration returns to the byte store at 0.
   INC/DEC/JNZ see only the public pointer/count. MOV EAX,imm32
   zero-extends its public argument. RET consumes the public return address. *)
Inductive abi := win64 | sysv.
Definition decode_leaf (target:abi) (bs:list nat) : option nat :=
  match bs with
  | [198; rm; 0; 72; 255; inc; 72; 255; dec; 117; 245;
     184; lo; hi; 0; 0; 195] =>
    let '(p,i,c) := match target with win64 => (1,193,202) | sysv => (7,199,206) end in
    if (rm =? p) && (inc =? i) && (dec =? c) && (lo <? 256) && (hi <? 256)
    then Some (lo+256*hi) else None
  | _ => None end.

Definition memory := nat -> nat.
Definition store_zero (m:memory) p : memory := fun addr => if Nat.eqb addr p then 0 else m addr.
Fixpoint machine_clear n p (m:memory) : memory :=
  match n with 0 => m | S rest => machine_clear rest (S p) (store_zero m p) end.
Theorem machine_clear_region n : forall p m a,
  machine_clear n p m a = if (p <=? a) && (a <? p+n) then 0 else m a.
Proof.
  induction n as [|n IH]; intros p m a; simpl.
  - rewrite Nat.add_0_r. destruct (Nat.leb_spec p a), (Nat.ltb_spec a p); simpl; try lia; reflexivity.
  - rewrite IH. unfold store_zero.
    destruct (Nat.leb_spec (S p) a), (Nat.ltb_spec a (S p+n)),
             (Nat.eqb_spec a p), (Nat.leb_spec p a), (Nat.ltb_spec a (p+S n));
      simpl; try lia; reflexivity.
Qed.
Definition hosted_exec target bytes count ptr m :=
  match decode_leaf target bytes, count with
  | Some public_result, S _ => Some (public_result, seq ptr count, machine_clear count ptr m)
  | _,_ => None end.
Theorem checked_hosted_entry target bytes public_result count ptr m :
  decode_leaf target bytes = Some public_result -> count > 0 ->
  exists post,
    hosted_exec target bytes count ptr m = Some (public_result,seq ptr count,post) /\
    (forall a, ptr <= a < ptr+count -> post a = 0) /\
    (forall a, a < ptr \/ a >= ptr+count -> post a = m a).
Proof.
  intros D N. exists (machine_clear count ptr m).
  split.
  - unfold hosted_exec. rewrite D. destruct count; [lia|reflexivity].
  - split; intros a H; rewrite machine_clear_region;
    destruct (Nat.leb_spec ptr a),(Nat.ltb_spec a (ptr+count)); simpl; try lia; reflexivity.
Qed.
