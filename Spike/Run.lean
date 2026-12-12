import Spike.Basic

namespace Spike

/- In the residue-one case write u = t - 1, so n = uL + L + 1.
   Index the first 2u+1 occurrences of one color in increasing order. -/
private def Spaced (L n u : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < j → j ≤ 2*u → f i < f j ∧ ¬ Ban L n (f j - f i)

private theorem span {L n u : Nat} {f : Nat → Nat} (hf : Spaced L n u f)
    (i d : Nat) (hd : i + d ≤ 2*u) :
    f i + d*L ≤ f (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (by omega)
    obtain ⟨hlt, hban⟩ := hf (i+d) (i+(d+1)) (by omega) hd
    have hgap : L ≤ f (i+(d+1)) - f (i+d) := by
      apply Classical.byContradiction
      intro hsmall
      exact hban (.inl ⟨by omega, by omega⟩)
    rw [Nat.succ_mul]
    omega

/- If the first u gaps cover less than n, all have size L. The next
   point is at least n from the first, and the forbidden interval
   [n-L,n) propagates this inequality along the run. -/
private theorem short_span {L n u : Nat} {f : Nat → Nat}
    (hL : 0 < L) (hu : 2 ≤ u) (hn : n = u*L + L + 1) (hf : Spaced L n u f)
    (hshort : f u < f 0 + n) : f 0 + 2*n ≤ f (2*u) := by
  have hfirst := span hf 0 u (by omega)
  rw [Nat.zero_add] at hfirst
  obtain ⟨_, hban⟩ := hf 0 u (by omega) (by omega)
  have heq : f u = f 0 + u*L := by
    apply Classical.byContradiction
    intro hne
    exact hban (.inr (.inl ⟨by omega, by omega⟩))
  have hexact (i : Nat) (hi : i ≤ u) : f i = f 0 + i*L := by
    have hleft := span hf 0 i (by omega)
    rw [Nat.zero_add] at hleft
    have hright := span hf i (u-i) (by omega)
    rw [show i + (u-i) = u by omega] at hright
    have hid : i*L + (u-i)*L = u*L := by
      rw [← Nat.add_mul, show i + (u-i) = u by omega]
    omega
  have hnext := span hf u 1 (by omega)
  rw [Nat.one_mul] at hnext
  have bridge (i : Nat) (hi : i ≤ u) (h : f i + n ≤ f (u+1) + L) :
      f i + n ≤ f (u+1) := by
    obtain ⟨_, hb⟩ := hf i (u+1) (by omega) (by omega)
    apply Classical.byContradiction
    intro hlt
    exact hb (.inr (.inl ⟨by omega, by omega⟩))
  have hfar (i : Nat) (hi : i ≤ u) : f i + n ≤ f (u+1) := by
    induction i with
    | zero => exact bridge 0 hi (by omega)
    | succ i ih =>
      have h₁ := hexact i (by omega)
      have h₂ := hexact (i+1) hi
      rw [Nat.succ_mul] at h₂
      have h₃ := ih (by omega)
      exact bridge (i+1) hi (by omega)
  have hlarge : f u + n < f (u+1) := by
    have h := hfar u (by omega)
    apply Classical.byContradiction
    intro hle
    exact (hf 0 (u+1) (by omega) (by omega)).2 (.inr (.inr (by omega)))
  have htail := span hf (u+1) (u-1) (by omega)
  rw [show u+1+(u-1) = 2*u by omega] at htail
  have hprod : (u-1)*L + L = u*L := by
    rw [← Nat.succ_mul, show (u-1).succ = u by omega]
  have hlower : 2*L ≤ u*L := Nat.mul_le_mul_right L hu
  omega

private theorem span_twice {L n u : Nat} {f : Nat → Nat}
    (hL : 0 < L) (hu : 2 ≤ u) (hn : n = u*L + L + 1) (hf : Spaced L n u f) :
    f 0 + 2*n ≤ f (2*u) := by
  by_cases h : f u < f 0 + n
  · exact short_span hL hu hn hf h
  by_cases h' : f (2*u) < f u + n
  · let g (i : Nat) := f (2*u) - f (2*u-i)
    have hbound (i : Nat) (hi : i ≤ 2*u) : f i ≤ f (2*u) := by
      by_cases heq : i = 2*u
      · exact Nat.le_of_eq (congrArg f heq)
      · exact Nat.le_of_lt (hf i (2*u) (by omega) (by omega)).1
    have hg : Spaced L n u g := by
      intro i j hij hj
      obtain ⟨hlt, hban⟩ := hf (2*u-j) (2*u-i) (by omega) (by omega)
      have hle := hbound (2*u-i) (by omega)
      unfold g
      refine ⟨by omega, ?_⟩
      rwa [show f (2*u) - f (2*u-j) - (f (2*u) - f (2*u-i)) =
        f (2*u-i) - f (2*u-j) by omega]
    have hmid := (hf 0 u (by omega) (by omega)).1
    have hshort : g u < g 0 + n := by
      unfold g
      rw [show 2*u-u = u by omega]
      omega
    have hrev := short_span hL hu hn hg hshort
    simp [g] at hrev
    omega
  · omega

private theorem split_count (p : Nat → Bool) (xs : List Nat) :
    xs.length = (xs.filter p).length + (xs.filter (fun i => !p i)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem palette_count {k b : Nat} {xs : List Nat} (c : Nat → Nat)
    (hpal : ∀ i ∈ xs, c i < k)
    (hsize : ∀ v, (xs.filter (fun i => decide (c i = v))).length ≤ b) :
    xs.length ≤ k*b := by
  induction k generalizing xs with
  | zero =>
    have he : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro i hi
      have := hpal i hi
      omega)
    simp [he]
  | succ k ih =>
    let p (i : Nat) := decide (c i = k)
    let ys := xs.filter (fun i => !p i)
    have hy : ∀ i ∈ ys, c i < k := by
      intro i hi
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hi
      have h := hpal i hmem
      simp [p] at hne
      omega
    have hsub : ys.Sublist xs := List.filter_sublist
    have hlen := ih hy (fun v => Nat.le_trans
      (hsub.filter (fun i => decide (c i = v))).length_le (hsize v))
    rw [Nat.succ_mul, split_count p xs]
    have htop : (xs.filter p).length ≤ b := hsize k
    unfold ys at hlen
    omega

/-- At n = tL + 1, no interval of 2n integers can contain more than
    2(t-1) occurrences of a color. Counting gives this palette bound. -/
theorem run_bound {L n t k : Nat} (hL : 4 ≤ L) (ht : 3 ≤ t)
    (hn : n = t * L + 1) (hc : Can L n k) : n ≤ k * (t - 1) := by
  obtain ⟨c, hpal, hproper⟩ := hc
  let u := t-1
  have hu : 2 ≤ u := by unfold u; omega
  have heqn : n = u*L + L + 1 := by
    rw [← Nat.succ_mul, show u.succ = t by unfold u; omega]
    exact hn
  let col (i : Nat) := c i
  have hsize (v : Nat) :
      ((List.range (2*n)).filter (fun i => decide (col i = v))).length ≤ 2*u := by
    let xs := (List.range (2*n)).filter (fun i => decide (col i = v))
    change xs.length ≤ 2*u
    apply Classical.byContradiction
    intro hlen
    let f (i : Nat) := if hi : i < xs.length then xs[i] else 0
    have hf (i : Nat) (hi : i < xs.length) : f i = xs[i] := by simp [f, hi]
    have mem (i : Nat) (hi : i ≤ 2*u) : f i < 2*n ∧ c (f i) = v := by
      have hx : f i ∈ xs := by
        rw [hf i (by omega)]
        exact List.getElem_mem _
      obtain ⟨hr, hv⟩ := List.mem_filter.mp hx
      exact ⟨List.mem_range.mp hr, of_decide_eq_true hv⟩
    have hp : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hs : Spaced L n u f := by
      intro i j hij hj
      have hlt : f i < f j := by
        rw [hf i (by omega), hf j (by omega)]
        exact List.pairwise_iff_getElem.mp hp i j _ _ hij
      refine ⟨hlt, fun hb => hproper (f i) (f j - f i) hb ?_⟩
      rw [show (f i : Int) + ((f j - f i : Nat) : Int) = (f j : Int) by omega]
      exact (mem i (by omega)).2.trans (mem j hj).2.symm
    have hlong := span_twice (by omega) hu heqn hs
    have hend := (mem (2*u) (by omega)).1
    omega
  have hlen := palette_count (k := k) col (fun i _ => hpal i) hsize
  rw [List.length_range, Nat.mul_comm 2 u, ← Nat.mul_assoc] at hlen
  change n ≤ k*u
  omega

end Spike
