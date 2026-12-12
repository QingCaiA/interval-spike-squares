import Spike.Arc
import Spike.Classify

namespace Spike

private theorem case25 : Can 5 25 8 := by
  apply arc_bins (P := 32) (q := 4) 5 (by decide) (by decide) (by decide)
  intro d hd
  unfold Ban at hd
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 44 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, (Int.emod_add_mul_ediv _ _).symm, by decide, by decide⟩

private theorem case26 : Can 5 26 8 := by
  apply arc_bins (P := 45) (q := 6) 19 (by decide) (by decide) (by decide)
  intro d hd
  unfold Ban at hd
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 46 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, (Int.emod_add_mul_ediv _ _).symm, by decide, by decide⟩

private theorem case33 : Can 5 33 8 := by
  apply arc_bins (P := 46) (q := 6) 7 (by decide) (by decide) (by decide)
  intro d hd
  unfold Ban at hd
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 28 ∨ d = 29 ∨ d = 30 ∨ d = 31 ∨ d = 32 ∨ d = 60 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, (Int.emod_add_mul_ediv _ _).symm, by decide, by decide⟩

theorem five_large {n : Nat} (hn : 21 < n) : Exact 5 n (stableValue 5 n) := by
  by_cases hs : Good 5 n ∨ n % 7 ≤ n/7
  · exact stable_exact (by decide) (by omega) hs
  have bad : ¬Good 5 n := fun h => hs (.inl h)
  rw [stableValue, ite_eq_right bad]
  apply next_value (by decide) (by omega) bad
  have cases : n = 25 ∨ n = 26 ∨ n = 33 := by
    unfold Good at hs
    omega
  rcases cases with rfl | rfl | rfl
  · exact case25
  · exact case26
  · exact case33

end Spike
