import Spike.Basic

namespace Spike

/- On the first exceptional diagonal a = 3m+2, the permitted positive
   differences below P = 6m+5 are L = 2m+1 and the interval [2L+1,3L].
   Thus a window of length P contains at most two points of each color. -/
private theorem no_triple {m k : Nat} {c : Int → Nat}
    (hc : Proper (2*m+1) (4*m+3) k c) {i j l : Nat}
    (hij : i < j) (hjl : j < l) (hl : l < 6*m+5)
    (h : c i = c j) (e : c j = c l) : False := by
  have allowed : ∀ u v : Nat, c u = c v → ¬Ban (2*m+1) (4*m+3) (v-u) := by
    intro u v he hb
    have hne := hc.2 u (v-u) hb
    rw [show (u : Int) + ((v-u : Nat) : Int) = v by unfold Ban at hb; omega] at hne
    exact hne he
  have h₁ := allowed i j h
  have h₂ := allowed j l e
  have h₃ := allowed i l (h.trans e)
  unfold Ban at h₁ h₂ h₃
  omega

private theorem pair_lower {m k : Nat} (hc : Can (2*m+1) (4*m+3) k) :
    3*m+3 ≤ k := by
  classical
  obtain ⟨c, hc⟩ := hc
  let seen (i : Nat) := ∃ u : Nat, u < i ∧ c u = c i
  let slot (i : Nat) := 2 * c i + if seen i then 1 else 0
  have hd : ((List.range (6*m+5)).map slot).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hij he
    have hj' := List.mem_range.mp hj
    have heq : c i = c j := by
      unfold slot at he
      split at he <;> split at he <;> omega
    have hs : seen j := ⟨i, hij, heq⟩
    have hf : ¬seen i := by
      rintro ⟨u, hu, eu⟩
      exact no_triple hc hu hij hj' eu heq
    unfold slot at he
    rw [ite_eq_left hs, ite_eq_right hf] at he
    omega
  have hs : (List.range (6*m+5)).map slot ⊆ List.range (2*k) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    apply List.mem_range.mpr
    have hi := hc.1 i
    unfold slot
    split <;> omega
  have hm := hd.length_le_of_subset hs
  simp only [List.length_map, List.length_range] at hm
  omega

/- The multiplier 3m+1 inverts L modulo P.  In this coordinate the
   consecutive pairs {0,1}, {2,3}, ... and one singleton give a coloring. -/
private theorem inverse_step (m x : Int) :
    ((x*(3*m+1) % (6*m+5))*(2*m+1)) % (6*m+5) = x % (6*m+5) := by
  have e : (x*(3*m+1))*(2*m+1) = x + x*m*(6*m+5) := by grind
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, e, Int.add_mul_emod_self_right]

private theorem pair_upper {m : Nat} (hm : 2 ≤ m) :
    Can (2*m+1) (4*m+3) (3*m+3) := by
  let L : Int := 2*m+1
  let P : Int := 6*m+5
  let r (x : Int) := x*(3*m+1) % P
  have hP : 0 < P := by unfold P; omega
  have lo (x : Int) : 0 ≤ r x := Int.emod_nonneg _ (by omega)
  have hi (x : Int) : r x < P := Int.emod_lt_of_pos _ hP
  have hinv (x : Int) : (r x * L) % P = x % P := inverse_step m x
  refine ⟨fun x => (r x).toNat / 2, ?_, ?_⟩
  · intro x
    have := hi x
    unfold P at this
    dsimp only
    omega
  intro x d hb he
  dsimp only at he
  have hs : r (x+d) = r x ∨ r (x+d) = r x + 1 ∨ r x = r (x+d) + 1 := by
    have := lo x
    have := lo (x+d)
    omega
  have diff : ((d : Int) - (r (x+d) - r x)*L) % P = 0 := by
    have h₁ := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hinv x)
    have h₂ := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hinv (x+d))
    rw [show (d : Int) - (r (x+d) - r x)*L =
      (r x * L - x) - (r (x+d) * L - (x+d)) by grind]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h₁.trans h₂.symm)
  have small : ∀ z : Int, -P < z → z < P + P → z % P = 0 → z = 0 ∨ z = P := by
    intro z hz hz' h
    by_cases hn : z < 0
    · have heq : (z + P) % P = 0 := by rw [Int.add_emod_right, h]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at heq
      omega
    by_cases hp : z < P
    · rw [Int.emod_eq_of_lt (by omega) hp] at h
      omega
    · have heq : (z - P) % P = 0 := by rw [Int.sub_emod_right, h]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at heq
      omega
  unfold Ban at hb
  have hs' : (r (x+d) - r x)*L = 0 ∨ (r (x+d) - r x)*L = L ∨
      (r (x+d) - r x)*L = -L := by
    rcases hs with h | h | h
    · left; rw [h, Int.sub_self, Int.zero_mul]
    · right; left; rw [show r (x+d) - r x = 1 by omega, Int.one_mul]
    · right; right; rw [show r (x+d) - r x = -1 by omega, Int.neg_mul, Int.one_mul]
  have hL : L = 2*m+1 := rfl
  have hp : P = 6*m+5 := rfl
  have := small _ (by omega) (by omega) diff
  omega

/-- The exact value on the full exceptional family a = 3m+2. -/
theorem pair_exact {m : Nat} (hm : 2 ≤ m) : Exact (2*m+1) (4*m+3) (3*m+3) :=
  ⟨pair_upper hm, fun _ h => pair_lower h⟩

end Spike
