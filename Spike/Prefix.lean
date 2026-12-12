import Spike.Basic

namespace Spike

private def IndependentRun (L n r : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < j → j < r → f i < f j ∧ ¬Ban L n (f j - f i)

private def PrefixTest (L n P b : Nat) : Prop :=
  ∀ f : Nat → Nat, (∀ i j, i < j → j ≤ 6 → f i < f j ∧ ¬Ban L n (f j - f i)) →
    ∃ j, 0 < j ∧ j ≤ 6 ∧ P*j ≤ b*(f j - f 0)

/- Charge a suitable initial segment and start again at its last vertex.
   At most six vertices are left uncharged. -/
private theorem run_charge {L n P b M : Nat} (test : PrefixTest L n P b)
    (r : Nat) (f : Nat → Nat) (hr : 0 < r) (hf : IndependentRun L n r f)
    (hM : ∀ i, i < r → f i ≤ M) : P*r + b*f 0 ≤ b*M + 6*P := by
  induction r using Nat.strongRecOn generalizing f with
  | ind r ih =>
    by_cases hsmall : r ≤ 6
    · have h₁ := Nat.mul_le_mul_left P hsmall
      have h₂ := Nat.mul_le_mul_left b (hM 0 hr)
      rw [Nat.mul_comm P 6] at h₁
      omega
    obtain ⟨j, hj, hj', hjump⟩ := test f (fun i l hil hl => hf i l hil (by omega))
    have hsub : IndependentRun L n (r-j) (fun i => f (j+i)) := by
      intro i l hil hl
      exact hf (j+i) (j+l) (by omega) (by omega)
    have htail := ih (r-j) (by omega) _ (by omega) hsub
      (fun i hi => hM (j+i) (by omega))
    rw [Nat.add_zero] at htail
    have hpos := (hf 0 j hj (by omega)).1
    have hadd : P*j + P*(r-j) = P*r := by
      rw [← Nat.mul_add, show j+(r-j) = r by omega]
    have hdiff : b*(f j - f 0) + b*f 0 = b*f j := by
      rw [← Nat.mul_add, show f j - f 0 + f 0 = f j by omega]
    omega

private theorem partition_length (p : Nat → Bool) (xs : List Nat) :
    xs.length = (xs.filter p).length + (xs.filter (fun i => !p i)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

private theorem charge_colors {k P B : Nat} {xs : List Nat} (c : Nat → Nat)
    (hpal : ∀ i ∈ xs, c i < k)
    (hsize : ∀ v, P*(xs.filter (fun i => decide (c i = v))).length ≤ B) :
    P*xs.length ≤ k*B := by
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
      (Nat.mul_le_mul_left P (hsub.filter (fun i => decide (c i = v))).length_le)
      (hsize v))
    rw [Nat.succ_mul, partition_length p xs, Nat.mul_add]
    have htop : P * (xs.filter p).length ≤ B := hsize k
    unfold ys at hlen
    omega

/-- A density bound certified by a prefix of at most six gaps in
    every ordered seven-point independent set. -/
theorem prefix_bound {L n k P b : Nat} (hp : 0 < P) (hc : Can L n k)
    (localBound : ∀ f : Nat → Nat,
      (∀ i j, i < j → j ≤ 6 → f i < f j ∧ ¬Ban L n (f j - f i)) →
      ∃ j, 0 < j ∧ j ≤ 6 ∧ P*j ≤ b*(f j - f 0)) : P ≤ k*b := by
  obtain ⟨c, hpal, hproper⟩ := hc
  let M := 6*k*P + P
  let col (i : Nat) := c i
  have hsize (v : Nat) :
      P * ((List.range M).filter (fun i => decide (col i = v))).length ≤ b*M + 6*P := by
    let xs := (List.range M).filter (fun i => decide (col i = v))
    change P*xs.length ≤ b*M + 6*P
    by_cases he : xs.length = 0
    · simp [he]
    let f (i : Nat) := if hi : i < xs.length then xs[i] else 0
    have hf (i : Nat) (hi : i < xs.length) : f i = xs[i] := by simp [f, hi]
    have mem (i : Nat) (hi : i < xs.length) : f i < M ∧ c (f i) = v := by
      have hx : f i ∈ xs := by rw [hf i hi]; exact List.getElem_mem _
      obtain ⟨hr, hv⟩ := List.mem_filter.mp hx
      exact ⟨List.mem_range.mp hr, of_decide_eq_true hv⟩
    have hpair : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hs : IndependentRun L n xs.length f := by
      intro i j hij hj
      have hlt : f i < f j := by
        rw [hf i (by omega), hf j hj]
        exact List.pairwise_iff_getElem.mp hpair i j _ _ hij
      refine ⟨hlt, fun hb => hproper (f i) (f j - f i) hb ?_⟩
      rw [show (f i : Int) + ((f j - f i : Nat) : Int) = (f j : Int) by omega]
      exact (mem i (by omega)).2.trans (mem j hj).2.symm
    have hrun := run_charge (M := M) localBound xs.length f (by omega) hs
      (fun i hi => Nat.le_of_lt (mem i hi).1)
    omega
  have htotal := charge_colors (k := k) col (fun i _ => hpal i) hsize
  rw [List.length_range, Nat.mul_add k, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_comm k 6] at htotal
  apply Classical.byContradiction
  intro hbad
  have hmul := Nat.mul_le_mul_right M (show k*b+1 ≤ P by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hM : 6*k*P < M := Nat.lt_add_of_pos_right hp
  omega

private theorem gap_conditions {L n : Nat} (f : Nat → Nat)
    (hf : ∀ i j, i < j → j ≤ 6 → f i < f j ∧ ¬Ban L n (f j - f i))
    (i j : Nat) (h : i < j) (h' : j ≤ 6) :
    f i + L ≤ f j ∧ (f j + L < f i + n ∨ f i + n ≤ f j) ∧
    f j + L + 1 ≠ f i + 2*n := by
  obtain ⟨hlt, hban⟩ := hf i j h h'
  unfold Ban at hban
  omega

private theorem gap_three {L n : Nat} (hn : n ≤ 4*L) (f : Nat → Nat)
    (hf : ∀ i j, i < j → j ≤ 6 → f i < f j ∧ ¬Ban L n (f j - f i))
    (i : Nat) (hi : i+3 ≤ 6) : f i + n ≤ f (i+3) := by
  have h₁ := (gap_conditions f hf i (i+1) (by omega) (by omega)).1
  have h₂ := (gap_conditions f hf (i+1) (i+2) (by omega) (by omega)).1
  have h₃ := (gap_conditions f hf (i+2) (i+3) (by omega) hi).1
  have h₄ := (gap_conditions f hf i (i+3) (by omega) hi).2.1
  omega

/- In the two tests below s records one-step spacing. For gaps of one or
   two steps, a and b exclude [n-L,n). For three steps c gives a lower
   bound of n. For four or five steps d and e exclude the isolated
   distance 2n-L-1. Only the indicated prefix failures p are needed. -/
theorem three_lower {L k : Nat} (hL : 5 ≤ L) (hc : Can L (3*L+3) k) :
    5*L+6 ≤ k*4 := by
  apply prefix_bound (by omega) hc
  intro f hf
  apply Classical.byContradiction
  intro hbad
  have h (j : Nat) (j₀ : 0 < j) (j₆ : j ≤ 6) :
      4 * f j < (5*L+6) * j + 4 * f 0 := by
    have hn : 4 * (f j - f 0) < (5*L+6) * j :=
      Nat.lt_of_not_ge (fun he => hbad ⟨j, j₀, j₆, he⟩)
    rw [Nat.mul_sub] at hn
    omega
  have s0 := (gap_conditions f hf 0 1 (by decide) (by decide)).1
  have s1 := (gap_conditions f hf 1 2 (by decide) (by decide)).1
  have s2 := (gap_conditions f hf 2 3 (by decide) (by decide)).1
  have s3 := (gap_conditions f hf 3 4 (by decide) (by decide)).1
  have s4 := (gap_conditions f hf 4 5 (by decide) (by decide)).1
  have s5 := (gap_conditions f hf 5 6 (by decide) (by decide)).1
  have a2 := (gap_conditions f hf 2 3 (by decide) (by decide)).2.1
  have a4 := (gap_conditions f hf 4 5 (by decide) (by decide)).2.1
  have b0 := (gap_conditions f hf 0 2 (by decide) (by decide)).2.1
  have b1 := (gap_conditions f hf 1 3 (by decide) (by decide)).2.1
  have b2 := (gap_conditions f hf 2 4 (by decide) (by decide)).2.1
  have b3 := (gap_conditions f hf 3 5 (by decide) (by decide)).2.1
  have b4 := (gap_conditions f hf 4 6 (by decide) (by decide)).2.1
  have c0 : f 0 + (3*L+3) ≤ f 3 := gap_three (by omega) f hf 0 (by decide)
  have c1 : f 1 + (3*L+3) ≤ f 4 := gap_three (by omega) f hf 1 (by decide)
  have c2 : f 2 + (3*L+3) ≤ f 5 := gap_three (by omega) f hf 2 (by decide)
  have c3 : f 3 + (3*L+3) ≤ f 6 := gap_three (by omega) f hf 3 (by decide)
  have d0 := (gap_conditions f hf 0 4 (by decide) (by decide)).2.2
  have d1 := (gap_conditions f hf 1 5 (by decide) (by decide)).2.2
  have d2 := (gap_conditions f hf 2 6 (by decide) (by decide)).2.2
  have e0 := (gap_conditions f hf 0 5 (by decide) (by decide)).2.2
  have p4 := h 4 (by decide) (by decide)
  have p6 := h 6 (by decide) (by decide)
  omega

theorem four_lower {L k : Nat} (hL : 5 ≤ L) (hc : Can L (3*L+4) k) :
    7*L+11 ≤ k*6 := by
  apply prefix_bound (by omega) hc
  intro f hf
  apply Classical.byContradiction
  intro hbad
  have h (j : Nat) (j₀ : 0 < j) (j₆ : j ≤ 6) :
      6 * f j < (7*L+11) * j + 6 * f 0 := by
    have hn : 6 * (f j - f 0) < (7*L+11) * j :=
      Nat.lt_of_not_ge (fun he => hbad ⟨j, j₀, j₆, he⟩)
    rw [Nat.mul_sub] at hn
    omega
  have s0 := (gap_conditions f hf 0 1 (by decide) (by decide)).1
  have s1 := (gap_conditions f hf 1 2 (by decide) (by decide)).1
  have s2 := (gap_conditions f hf 2 3 (by decide) (by decide)).1
  have s3 := (gap_conditions f hf 3 4 (by decide) (by decide)).1
  have s4 := (gap_conditions f hf 4 5 (by decide) (by decide)).1
  have s5 := (gap_conditions f hf 5 6 (by decide) (by decide)).1
  have a5 := (gap_conditions f hf 5 6 (by decide) (by decide)).2.1
  have b0 := (gap_conditions f hf 0 2 (by decide) (by decide)).2.1
  have b1 := (gap_conditions f hf 1 3 (by decide) (by decide)).2.1
  have b2 := (gap_conditions f hf 2 4 (by decide) (by decide)).2.1
  have b3 := (gap_conditions f hf 3 5 (by decide) (by decide)).2.1
  have b4 := (gap_conditions f hf 4 6 (by decide) (by decide)).2.1
  have c0 : f 0 + (3*L+4) ≤ f 3 := gap_three (by omega) f hf 0 (by decide)
  have c1 : f 1 + (3*L+4) ≤ f 4 := gap_three (by omega) f hf 1 (by decide)
  have c2 : f 2 + (3*L+4) ≤ f 5 := gap_three (by omega) f hf 2 (by decide)
  have c3 : f 3 + (3*L+4) ≤ f 6 := gap_three (by omega) f hf 3 (by decide)
  have d1 := (gap_conditions f hf 1 5 (by decide) (by decide)).2.2
  have d2 := (gap_conditions f hf 2 6 (by decide) (by decide)).2.2
  have e0 := (gap_conditions f hf 0 5 (by decide) (by decide)).2.2
  have e1 := (gap_conditions f hf 1 6 (by decide) (by decide)).2.2
  have p3 := h 3 (by decide) (by decide)
  have p4 := h 4 (by decide) (by decide)
  have p5 := h 5 (by decide) (by decide)
  have p6 := h 6 (by decide) (by decide)
  omega

end Spike
