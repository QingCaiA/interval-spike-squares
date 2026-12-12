import Spike.Graph
import Spike.Windows

namespace Spike

/-- A b-fold assignment on the original square. The b slots of each
    vertex have distinct colors and adjacent vertices use disjoint sets. -/
def SquareMulti (m a b k : Nat) : Prop :=
  ∃ f : Int → Nat → Nat,
    (∀ x i, i < b → f x i < k) ∧
    (∀ x i j, i < b → j < b → f x i = f x j → i = j) ∧
    ∀ (x y : Int) (i j : Nat), SquareAdj m a x y → i < b → j < b → f x i ≠ f y j

theorem fold_bridge {m a b k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareMulti m a b k ↔ Multi (2*m+1) (a+m+1) b k := by
  constructor
  · rintro ⟨f,hf,hi,hp⟩
    refine ⟨f,hf,hi,fun x d i j hd => hp x (x+d) i j ((square_adj_iff hm ha _ _).mpr ?_)⟩
    rwa [show (x-(x+(d : Int))).natAbs = d by omega]
  · rintro ⟨f,hf,hi,hp⟩
    refine ⟨f,hf,hi,?_⟩
    intro x y i j h hi' hj'
    have hban := (square_adj_iff hm ha _ _).mp h
    by_cases hxy : x ≤ y
    · have hne := hp x _ i j hban hi' hj'
      rwa [show x + ((x-y).natAbs : Int) = y by omega] at hne
    · have hne := hp y _ j i hban hj' hi'
      rw [show y + ((x-y).natAbs : Int) = x by omega] at hne
      exact hne.symm

/-- A dichotomy for every multiplicity and palette size. -/
theorem square_dichotomy {m a t : Nat} (hm : 2 ≤ m) (ha : m < a)
    (ht : t = (a+m)/(2*m+1)) :
    (SquareMulti m a t (a+m+1) ↔ t*(2*m+3) ≤ a+m+1) ∧
    (t*(2*m+3) ≤ a+m+1 → ∀ b k, SquareMulti m a b k ↔ (a+m+1)*b ≤ k*t) ∧
    (a+m+1 < t*(2*m+3) → ∀ b k, SquareMulti m a b k →
      (2*(a+m+1)+1)*((a+m+1)*b) + k ≤ k*((2*(a+m+1)+1)*t)) := by
  simp only [fold_bridge hm ha]
  exact ⟨tight_iff (by omega) (by omega) ht,
         fun hs _ _ => multi_iff (by omega) (by omega) ht hs,
         fun hbad _ _ => multi_gap (by omega) (by omega) ht hbad⟩

end Spike
