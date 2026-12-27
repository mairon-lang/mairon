(* Native fixed-length array storage, checked layout, multidimensional address
   calculation, snapshot preservation, aggregate transfer, call isolation, and
   bounded loop-carried storage reuse.

   Scope and trust boundary:
   - This file proves mathematical properties of the abstract layout, byte-memory,
     representation codec, transfer, and isolation model.
   - Correspondence between this model, the Rust implementation in Forge/Shaper/Council,
     x86-64 instruction decoding, evidence extraction, and hardware execution remains
     outside this mechanized proof. *)

From Coq Require Import List Arith ZArith Lia Bool.
Import ListNotations.
Open Scope Z_scope.

Definition align_up (off align : Z) : Z :=
  if align <=? 0 then off
  else
    let r := off mod align in
    if r =? 0 then off else off + (align - r).

Lemma align_up_ge : forall off align,
  0 <= off -> 0 < align -> off <= align_up off align.
Proof.
  intros off align Hoff Halign. unfold align_up.
  destruct (align <=? 0) eqn:E; [apply Z.leb_le in E; lia|].
  assert (Hmod : 0 <= off mod align < align) by (apply Z.mod_pos_bound; lia).
  destruct (off mod align =? 0) eqn:R; lia.
Qed.

Lemma align_up_divisible : forall off align,
  0 <= off -> 0 < align -> (align_up off align) mod align = 0.
Proof.
  intros off align Hoff Halign. unfold align_up.
  destruct (align <=? 0) eqn:E; [apply Z.leb_le in E; lia|].
  assert (Hmod : 0 <= off mod align < align) by (apply Z.mod_pos_bound; lia).
  destruct (off mod align =? 0) eqn:R.
  - apply Z.eqb_eq in R. exact R.
  - assert (Heq : off + (align - off mod align) = (off / align + 1) * align).
    { pose proof (Z.div_mod off align ltac:(lia)) as Hdm. lia. }
    rewrite Heq. apply Z_mod_mult.
Qed.

Record Layout := mkLayout {
  l_size : Z;
  l_align : Z;
  l_stride : Z;
}.

Definition layout_valid (l : Layout) : Prop :=
  0 < l_align l /\
  0 <= l_size l /\
  (l_size l) mod (l_align l) = 0.

Definition array_layout (count : Z) (elem : Layout) : Layout :=
  mkLayout (if (count =? 0) || (l_size elem =? 0) then 0 else count * l_size elem)
           (l_align elem)
           (l_size elem).

Lemma array_layout_valid : forall count elem,
  0 <= count -> layout_valid elem -> layout_valid (array_layout count elem).
Proof.
  intros count elem Hc [Ha [Hs Hm]]. unfold array_layout, layout_valid; simpl.
  destruct ((count =? 0) || (l_size elem =? 0)) eqn:E.
  - repeat split; try lia.
  - repeat split; try nia.
    rewrite Z.mul_mod; [rewrite Hm, Z.mul_0_r; apply Z.mod_0_l; lia | lia].
Qed.

(* Zero-length arrays and zero-sized elements occupy zero bytes. *)
Lemma zero_length_size_zero : forall elem,
  l_size (array_layout 0 elem) = 0.
Proof. intros elem. reflexivity. Qed.

Lemma zero_sized_elem_size_zero : forall count elem,
  l_size elem = 0 -> l_size (array_layout count elem) = 0.
Proof.
  intros count elem Hz. unfold array_layout; simpl.
  rewrite Hz, Z.eqb_refl, orb_true_r. reflexivity.
Qed.

Definition elem_addr (base stride i : Z) : Z :=
  base + i * stride.

Lemma elem_contained : forall base count stride i,
  0 <= base -> 0 <= stride -> 0 <= i < count ->
  base <= elem_addr base stride i /\
  elem_addr base stride i + stride <= base + count * stride.
Proof.
  intros base count stride i Hb Hs [Hi Hic]. unfold elem_addr. split.
  - assert (0 <= i * stride) by nia. lia.
  - assert ((i + 1) * stride <= count * stride) by nia. lia.
Qed.

Lemma elem_aligned : forall base stride align i,
  0 < align ->
  base mod align = 0 ->
  stride mod align = 0 ->
  (elem_addr base stride i) mod align = 0.
Proof.
  intros base stride align i Ha Hb Hs. unfold elem_addr.
  rewrite Z.add_mod; [|lia].
  rewrite Z.mul_mod; [|lia].
  rewrite Hb, Hs, Z.mul_0_r, Z.mod_0_l by lia.
  simpl. reflexivity.
Qed.

(* 2D nested multidimensional address calculation *)
Definition addr_2d (base cols stride i j : Z) : Z :=
  elem_addr (elem_addr base (cols * stride) i) stride j.

Lemma addr_2d_contained : forall base rows cols stride i j,
  0 <= base -> 0 <= stride ->
  0 <= i < rows -> 0 <= j < cols ->
  base <= addr_2d base cols stride i j /\
  addr_2d base cols stride i j + stride <= base + rows * (cols * stride).
Proof.
  intros base rows cols stride i j Hb Hs Hi Hj. unfold addr_2d.
  assert (Hcs : 0 <= cols * stride) by nia.
  destruct (elem_contained base rows (cols * stride) i Hb Hcs Hi) as [H1 H2].
  destruct (elem_contained (elem_addr base (cols * stride) i) cols stride j ltac:(lia) Hs Hj) as [H3 H4].
  lia.
Qed.

Definition disjoint_range (a1 s1 a2 s2 : Z) : Prop :=
  a1 + s1 <= a2 \/ a2 + s2 <= a1.

Lemma distinct_elems_disjoint : forall base stride i j,
  0 < stride -> i <> j ->
  disjoint_range (elem_addr base stride i) stride
                 (elem_addr base stride j) stride.
Proof.
  intros base stride i j Hs Hneq. unfold disjoint_range, elem_addr.
  assert (i + 1 <= j \/ j + 1 <= i) by lia.
  destruct H as [Hlt | Hgt]; [left | right]; nia.
Qed.

Record IntCodec := mkCodec {
  c_min : Z;
  c_max : Z;
  c_width : Z;
  c_encode : Z -> list Z;
  c_decode : list Z -> Z;
  c_roundtrip : forall v, c_min <= v <= c_max -> c_decode (c_encode v) = v;
  c_len : forall v, c_min <= v <= c_max -> Z.of_nat (length (c_encode v)) = c_width;
}.

Lemma codec_preserves_value : forall c v,
  c_min c <= v <= c_max c ->
  c_decode c (c_encode c v) = v.
Proof. intros c v H. apply c_roundtrip; exact H. Qed.

Definition Mem := Z -> option Z.

Definition region_initialized (m : Mem) (base size : Z) : Prop :=
  forall off, 0 <= off < size -> exists b, m (base + off) = Some b.

Definition region_equal (m1 m2 : Mem) (base size : Z) : Prop :=
  forall off, 0 <= off < size -> m1 (base + off) = m2 (base + off).

Definition write_byte (m : Mem) (addr val : Z) : Mem :=
  fun a => if a =? addr then Some val else m a.

Fixpoint write_bytes (m : Mem) (base : Z) (bs : list Z) : Mem :=
  match bs with
  | [] => m
  | b :: rest => write_bytes (write_byte m base b) (base + 1) rest
  end.

Lemma write_bytes_outside : forall bs m base a,
  (a < base \/ base + Z.of_nat (length bs) <= a) ->
  write_bytes m base bs a = m a.
Proof.
  induction bs as [|b rest IH]; intros m base a Hout; simpl in *.
  - reflexivity.
  - rewrite IH by lia. unfold write_byte.
    destruct (a =? base) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma write_bytes_preserves_init : forall bs m base rbase rsize,
  region_initialized m rbase rsize ->
  region_initialized (write_bytes m base bs) rbase rsize.
Proof.
  induction bs as [|b rest IH]; intros m base rbase rsize Hinit; simpl.
  - exact Hinit.
  - apply IH. intros off Hoff. unfold write_byte.
    destruct (rbase + off =? base) eqn:E.
    + exists b. reflexivity.
    + apply Hinit; exact Hoff.
Qed.

Lemma write_bytes_initializes_target : forall bs m base,
  region_initialized (write_bytes m base bs) base (Z.of_nat (length bs)).
Proof.
  induction bs as [|b rest IH]; intros m base; simpl.
  - intros off Hoff. lia.
  - intros off Hoff.
    destruct (Z.eq_dec off 0) as [-> | Hnz].
    + rewrite Z.add_0_r. rewrite write_bytes_outside by lia.
      unfold write_byte. rewrite Z.eqb_refl. exists b. reflexivity.
    + assert (H1 : base + off = (base + 1) + (off - 1)) by lia.
      rewrite H1. apply IH. lia.
Qed.

Lemma write_other_coord_unchanged : forall m base stride i j bs,
  0 < stride -> i <> j -> Z.of_nat (length bs) = stride ->
  region_equal (write_bytes m (elem_addr base stride i) bs) m
               (elem_addr base stride j) stride.
Proof.
  intros m base stride i j bs Hs Hneq Hlen off Hoff.
  apply write_bytes_outside.
  destruct (distinct_elems_disjoint base stride i j Hs Hneq) as [H1 | H2]; lia.
Qed.

Lemma disjoint_snapshot_preserved : forall m dst_base dst_size snap_base snap_size bs,
  disjoint_range dst_base dst_size snap_base snap_size ->
  Z.of_nat (length bs) <= dst_size ->
  region_equal (write_bytes m dst_base bs) m snap_base snap_size.
Proof.
  intros m dst_base dst_size snap_base snap_size bs Hdisj Hlen off Hoff.
  apply write_bytes_outside.
  destruct Hdisj as [H1 | H2]; lia.
Qed.

Definition copy_region (m : Mem) (dst src len : Z) : Mem :=
  fun a =>
    if (dst <=? a) && (a <? dst + len)
    then m (src + (a - dst))
    else m a.

Lemma copy_region_exact : forall m dst src len,
  0 <= len ->
  (forall off, 0 <= off < len -> copy_region m dst src len (dst + off) = m (src + off)) /\
  (forall a, (a < dst \/ dst + len <= a) -> copy_region m dst src len a = m a).
Proof.
  intros m dst src len Hlen. split.
  - intros off Hoff. unfold copy_region.
    assert (H1 : (dst <=? dst + off) = true) by (apply Z.leb_le; lia).
    assert (H2 : (dst + off <? dst + len) = true) by (apply Z.ltb_lt; lia).
    rewrite H1, H2. simpl. f_equal. lia.
  - intros a Hout. unfold copy_region.
    destruct (dst <=? a) eqn:E1; [|reflexivity].
    destruct (a <? dst + len) eqn:E2; [|reflexivity].
    apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma copy_region_zero_noop : forall m dst src a,
  copy_region m dst src 0 a = m a.
Proof.
  intros m dst src a. unfold copy_region.
  destruct (dst <=? a) eqn:E1; [|reflexivity].
  destruct (a <? dst + 0) eqn:E2; [|reflexivity].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Definition confined_to (m m' : Mem) (r1_base r1_size r2_base r2_size : Z) : Prop :=
  forall a,
    (a < r1_base \/ r1_base + r1_size <= a) ->
    (a < r2_base \/ r2_base + r2_size <= a) ->
    m' a = m a.

Lemma callee_isolation : forall m m' cframe_b cframe_s sret_b sret_s caller_b caller_s,
  confined_to m m' cframe_b cframe_s sret_b sret_s ->
  disjoint_range cframe_b cframe_s caller_b caller_s ->
  disjoint_range sret_b sret_s caller_b caller_s ->
  region_equal m' m caller_b caller_s.
Proof.
  intros m m' cb cs sb ss kb ks Hconf Hdc Hds off Hoff.
  apply Hconf; [destruct Hdc; lia | destruct Hds; lia].
Qed.

Definition step_in_region (r_base r_size : Z) (m m' : Mem) : Prop :=
  (forall a, (a < r_base \/ r_base + r_size <= a) -> m' a = m a) /\
  (region_initialized m r_base r_size -> region_initialized m' r_base r_size).

Inductive multi_step (r_base r_size : Z) : nat -> Mem -> Mem -> Prop :=
| ms_zero : forall m, multi_step r_base r_size 0%nat m m
| ms_succ : forall k m1 m2 m3,
    step_in_region r_base r_size m1 m2 ->
    multi_step r_base r_size k m2 m3 ->
    multi_step r_base r_size (S k) m1 m3.

Lemma loop_reuse_preserves_snapshot_and_init :
  forall r_base r_size snap_base snap_size k m m',
    disjoint_range r_base r_size snap_base snap_size ->
    multi_step r_base r_size k m m' ->
    region_equal m' m snap_base snap_size /\
    (region_initialized m r_base r_size -> region_initialized m' r_base r_size).
Proof.
  intros rb rs sb ss k m m' Hdisj Hms.
  induction Hms as [m | k m1 m2 m3 [Hout Hinit] Hrest [IHeq IHinit]].
  - split; [intros off _; reflexivity | intros H; exact H].
  - split.
    + intros off Hoff. rewrite IHeq by exact Hoff.
      apply Hout. destruct Hdisj; lia.
    + intros H1. apply IHinit, Hinit, H1.
Qed.

(* Disjoint staging for whole-aggregate replacement preserves the destination's
   preceding state throughout RHS evaluation, then publishes the staged bytes
   without altering any disjoint snapshot. *)
Lemma staged_replacement_preserves_preceding_and_publishes :
  forall m dst tmp snap len snap_len bs,
    0 <= len ->
    Z.of_nat (length bs) = len ->
    disjoint_range tmp len dst len ->
    disjoint_range tmp len snap snap_len ->
    disjoint_range dst len snap snap_len ->
    let m_staged := write_bytes m tmp bs in
    let m_final := copy_region m_staged dst tmp len in
    region_equal m_staged m dst len /\
    (forall off, 0 <= off < len -> m_final (dst + off) = m_staged (tmp + off)) /\
    region_equal m_final m snap snap_len.
Proof.
  intros m dst tmp snap len snap_len bs Hlen Hbs Htd Hts Hds m_staged m_final.
  repeat split.
  - intros off Hoff. unfold m_staged.
    apply write_bytes_outside. destruct Htd; lia.
  - intros off Hoff. unfold m_final.
    destruct (copy_region_exact m_staged dst tmp len Hlen) as [Hcopy _].
    apply Hcopy; exact Hoff.
  - intros off Hoff. unfold m_final, m_staged.
    destruct (copy_region_exact (write_bytes m tmp bs) dst tmp len Hlen) as [_ Hout].
    rewrite Hout by (destruct Hds; lia).
    apply write_bytes_outside. destruct Hts; lia.
Qed.

(* Simultaneously live temporaries occupying disjoint ranges do not interfere. *)
Lemma disjoint_live_temps_isolated : forall m t1 s1 t2 s2 bs,
  disjoint_range t1 s1 t2 s2 ->
  Z.of_nat (length bs) <= s1 ->
  region_equal (write_bytes m t1 bs) m t2 s2.
Proof.
  intros m t1 s1 t2 s2 bs Hdisj Hlen off Hoff.
  apply write_bytes_outside. destruct Hdisj; lia.
Qed.

(* Representation sufficiency is monotone under sub-intervals. *)
Lemma rep_sufficient_monotone : forall c lo hi lo' hi' v,
  c_min c <= lo' -> hi' <= c_max c ->
  lo' <= lo -> hi <= hi' ->
  lo <= v <= hi ->
  c_decode c (c_encode c v) = v.
Proof.
  intros c lo hi lo' hi' v Hmin Hmax Hlo Hhi Hv.
  apply codec_preserves_value. lia.
Qed.

(* Call-chain resource accounting: adding a caller frame with return address
   preserves both the maximum frame depth and cumulative stack bound. *)
Lemma call_chain_accounting : forall own_bytes child_bytes child_frames max_bytes max_frames,
  0 <= own_bytes -> 0 <= child_bytes ->
  own_bytes + (child_bytes + 8) <= max_bytes ->
  (child_frames + 1 <= max_frames)%nat ->
  own_bytes + child_bytes + 8 <= max_bytes /\
  (S child_frames <= max_frames)%nat.
Proof.
  intros. lia.
Qed.

(* During aggregate construction in [dst, dst + total), any temporary disjoint from
   the enclosing destination preserves every previously initialized prefix byte. *)
Lemma construction_prefix_preserved :
  forall m dst total prefix_len tmp tlen bs,
    0 <= prefix_len <= total ->
    disjoint_range tmp tlen dst total ->
    Z.of_nat (length bs) <= tlen ->
    region_equal (write_bytes m tmp bs) m dst prefix_len /\
    (region_initialized m dst prefix_len ->
     region_initialized (write_bytes m tmp bs) dst prefix_len).
Proof.
  intros m dst total prefix_len tmp tlen bs Hpref Hdisj Hlen. split.
  - intros off Hoff. apply write_bytes_outside. destruct Hdisj; lia.
  - intros Hinit. apply write_bytes_preserves_init; exact Hinit.
Qed.

(* A nested child region contained within a parent under construction is disjoint
   from every temporary disjoint from the parent. *)
Lemma nested_child_disjoint_from_temps :
  forall dst total child_off child_len tmp tlen,
    0 <= child_off -> 0 <= child_len ->
    child_off + child_len <= total ->
    disjoint_range tmp tlen dst total ->
    disjoint_range tmp tlen (dst + child_off) child_len.
Proof.
  intros dst total child_off child_len tmp tlen Hco Hcl Hcont Hdisj.
  unfold disjoint_range in *. destruct Hdisj; lia.
Qed.

(* Composition of maximum cumulative stack bytes and maximum call-chain depth
   across a list of callees. *)
Fixpoint max_callees (cs : list (Z * nat)) : Z * nat :=
  match cs with
  | [] => (0, 0%nat)
  | (b, d) :: rest =>
      let '(rb, rd) := max_callees rest in
      (Z.max (b + 8) rb, Nat.max d rd)
  end.

Lemma max_callees_bounds_all : forall cs b d,
  In (b, d) cs ->
  b + 8 <= fst (max_callees cs) /\ (d <= snd (max_callees cs))%nat.
Proof.
  induction cs as [|[b0 d0] rest IH]; intros b d Hin; simpl in *.
  - contradiction.
  - destruct (max_callees rest) as [rb rd] eqn:E. simpl in *.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. split; [apply Z.le_max_l | apply Nat.le_max_l].
    + destruct (IH b d Hin) as [Hb Hd]. split; lia.
Qed.

(* Compact aligned final extent: `align_up end align` is the unique minimal
   multiple of `align` that is at least `end`, leaving strictly less than
   `align` bytes of trailing padding. *)
Lemma align_up_minimal : forall off align s,
  0 <= off -> 0 < align ->
  off <= s -> s mod align = 0 ->
  align_up off align <= s /\ align_up off align < off + align.
Proof.
  intros off align s Hoff Halign Hos Hsmod.
  unfold align_up.
  destruct (align <=? 0) eqn:E; [apply Z.leb_le in E; lia|].
  assert (Hmod : 0 <= off mod align < align) by (apply Z.mod_pos_bound; lia).
  pose proof (Z.div_mod off align ltac:(lia)) as Hdm_off.
  pose proof (Z.div_mod s align ltac:(lia)) as Hdm_s.
  destruct (off mod align =? 0) eqn:R.
  - apply Z.eqb_eq in R. lia.
  - apply Z.eqb_neq in R. split; [|lia].
    assert (Hlt : off / align < s / align) by nia.
    nia.
Qed.
