import Spike.Basic

namespace Spike

/- For n = 2L+2 the forbidden differences are 1 through L-1,
   L+2 through 2L+1, and 3L+3. Write P = 4L+5. -/

private theorem different_bins {P : Int} (x b : Int)
    (lo : 3 ≤ b) (hi : b + 3 ≤ P) :
    (x % P).toNat / 3 ≠ ((x+b) % P).toNat / 3 := by
  have hp : 0 < P := by omega
  have h₀ := Int.emod_nonneg x (by omega : P ≠ 0)
  have h₁ := Int.emod_lt_of_pos x hp
  rw [← Int.emod_add_emod x P b]
  by_cases h : x % P + b < P
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · rw [← Int.sub_emod_right (x % P + b) P,
        Int.emod_eq_of_lt (by omega : 0 ≤ x % P + b - P) (by omega)]
    omega

/- Multiplication by -4 takes a step L+1 to 1 modulo P.
   Each forbidden step lands at least three residues from zero. -/
private theorem triple_color {L : Nat} (hL : 5 ≤ L) :
    Can L (2*L+2) ((4*L+7)/3) := by
  let P : Int := 4*(L : Int)+5
  have hp : 0 < P := by unfold P; omega
  refine ⟨fun x => ((-4*x) % P).toNat / 3, ?_, ?_⟩
  · intro x
    dsimp only
    have h := Int.emod_lt_of_pos (-4*x) hp
    unfold P at *
    omega
  · intro x d hd
    dsimp only
    rw [Int.mul_add]
    rcases hd with h | h | h
    · rw [← Int.add_emod_right (-4*x + -4*d) P, Int.add_assoc]
      exact different_bins _ _ (by unfold P; omega) (by unfold P; omega)
    · rw [← Int.add_emod_right (-4*x + -4*d) P,
          ← Int.add_emod_right (-4*x + -4*d + P) P, Int.add_assoc, Int.add_assoc]
      exact different_bins _ _ (by unfold P; omega) (by unfold P; omega)
    · rw [← Int.add_emod_right (-4*x + -4*d) P,
          ← Int.add_emod_right (-4*x + -4*d + P) P,
          ← Int.add_emod_right (-4*x + -4*d + P + P) P,
          Int.add_assoc, Int.add_assoc, Int.add_assoc]
      exact different_bins _ _ (by unfold P; omega) (by unfold P; omega)

/- The potential records short steps of the same color ending at x. -/
private def weight (L : Nat) (c : Int → Nat) (x : Int) : Nat :=
  if c (x - L) = c x then L+5
  else if c (x - L - 1) = c x then
    if c (x - 2*L - 2) = c x then 2*L+4 else L+2
  else 0

private theorem cap {L : Nat} (hL : 5 ≤ L) (c : Int → Nat) (x : Int) :
    weight L c x ≤ 2*L+4 := by
  unfold weight
  split
  · omega
  split
  · split <;> omega
  · omega

private theorem no_pair {L k : Nat} {c : Int → Nat} (hc : Proper L (2*L+2) k c)
    (x y : Int) (d : Nat) (h : x + d = y) (hb : Ban L (2*L+2) d) :
    c x ≠ c y := by
  rw [← h]
  exact hc.2 x d hb

/- Add the potential to three times the position. Every two points of the
   same color now differ by at least P in the resulting coordinate. -/
private theorem weighted_gap {L k : Nat} {c : Int → Nat} (hL : 5 ≤ L)
    (hc : Proper L (2*L+2) k c) (i j : Nat) (hij : i < j) (he : c i = c j) :
    3*i + weight L c i + (4*L+5) ≤ 3*j + weight L c j := by
  have hgap : ¬ Ban L (2*L+2) (j-i) := by
    intro hb
    exact no_pair hc i j (j-i) (by omega) hb he
  unfold Ban at hgap
  by_cases h : j = i+L
  · have h₁ : c ((i : Int) - L) ≠ c i := by
      rw [he]
      exact no_pair hc _ _ (2*L) (by omega) (by unfold Ban; omega)
    have h₂ : c ((i : Int) - L - 1) ≠ c i := by
      rw [he]
      exact no_pair hc _ _ (2*L+1) (by omega) (by unfold Ban; omega)
    have h₃ : c ((j : Int) - L) = c j := by
      rw [show (j : Int) - L = i by omega, he]
    simp only [weight, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃]
    omega
  by_cases h' : j = i+L+1
  · have h₁ : c ((i : Int) - L) ≠ c i := by
      rw [he]
      exact no_pair hc _ _ (2*L+1) (by omega) (by unfold Ban; omega)
    have h₂ : c ((i : Int) - 2*L - 2) ≠ c i := by
      rw [he]
      exact no_pair hc _ _ (3*L+3) (by omega) (by unfold Ban; omega)
    have h₃ : c ((j : Int) - L) ≠ c j := by
      rw [← he]
      exact Ne.symm (no_pair hc _ _ 1 (by omega) (by unfold Ban; omega))
    have h₄ : c ((j : Int) - L - 1) = c j := by
      rw [show (j : Int) - L - 1 = i by omega, he]
    have h₅ : (j : Int) - 2*L - 2 = (i : Int) - L - 1 := by omega
    simp only [weight, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄, h₅]
    rw [← he]
    split <;> omega
  by_cases h'' : j = i+2*L+2
  · have h₁ : c ((i : Int) - L - 1) ≠ c i := by
      rw [he]
      exact no_pair hc _ _ (3*L+3) (by omega) (by unfold Ban; omega)
    have hcap : weight L c i ≤ L+5 := by
      simp only [weight, ite_eq_right h₁]
      split <;> omega
    omega
  have hcap := cap hL c i
  omega

private theorem count_slots {m b : Nat} (f : Nat → Nat) (hb : ∀ i, i < m → f i < b)
    (hd : ∀ i j, i < j → j < m → f i ≠ f j) : m ≤ b := by
  induction b generalizing m f with
  | zero =>
    by_cases h : 0 < m
    · exact False.elim (Nat.not_lt_zero _ (hb 0 h))
    · omega
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      let g := fun i => if f i = b then f m else f i
      apply Nat.succ_le_succ
      apply ih g
      · intro i hi
        have := hd i m hi (by omega)
        have := hb i (by omega)
        have := hb m (by omega)
        unfold g
        split <;> omega
      · intro i j hij hj
        have := hd i j hij (by omega)
        have := hd i m (by omega) (by omega)
        have := hd j m hj (by omega)
        unfold g
        split <;> split <;> omega

/- In P(k+1) consecutive positions the quotient has at most 3(k+1)+1
   possible values. The color and quotient together identify the position. -/
private theorem triple_lower {L k : Nat} (hL : 5 ≤ L)
    (h : Can L (2*L+2) k) : 4*L+5 ≤ 3*k := by
  obtain ⟨c, hc⟩ := h
  let P := 4*L+5
  have hp : 0 < P := by unfold P; omega
  let q (i : Nat) := (3*i + weight L c i) / P
  let f (i : Nat) := k*q i + c i
  have hb (i : Nat) (hi : i < (k+1)*P) : f i < k*(3*(k+1)+1) := by
    have hq : q i < 3*(k+1)+1 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hcap := cap hL c i
      have hP : P = 4*L+5 := rfl
      omega
    have hmul := Nat.mul_le_mul_left k hq
    rw [Nat.mul_succ] at hmul
    have hcol := hc.1 i
    unfold f
    omega
  have hd (i j : Nat) (hij : i < j) (_hj : j < (k+1)*P) : f i ≠ f j := by
    intro he
    have he' := congrArg (fun a => a % k) he
    change (k*q i + c i) % k = (k*q j + c j) % k at he'
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hc.1 i),
        Nat.mod_eq_of_lt (hc.1 j)] at he'
    have hgap := weighted_gap hL hc i j hij he'
    have hq : q i + 1 ≤ q j := by
      unfold q
      rw [← Nat.add_div_right _ hp]
      exact Nat.div_le_div_right hgap
    have hmul := Nat.mul_le_mul_left k hq
    rw [Nat.mul_succ] at hmul
    have hcol := hc.1 i
    unfold f at he
    omega
  have hcount := count_slots f hb hd
  apply Classical.byContradiction
  intro hbad
  have hmul := Nat.mul_le_mul_left (k+1) (show 3*k+1 ≤ P by unfold P; omega)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (k+1) 3,
      Nat.mul_comm (3*(k+1)) k] at hmul
  rw [Nat.mul_add k _ 1, Nat.mul_one] at hcount
  omega

/-- Exact chromatic number when n = 2L+2. -/
theorem triple_exact {L : Nat} (hL : 5 ≤ L) : Exact L (2*L+2) ((4*L+7)/3) := by
  refine ⟨triple_color hL, ?_⟩
  intro k hk
  have := triple_lower hL hk
  omega

end Spike
