import Spike.Basic

namespace Spike

/-- Adjacency in the integer distance graph with steps 1 through m and a. -/
def Adj (m a : Nat) (x y : Int) : Prop :=
  (1 ≤ (x - y).natAbs ∧ (x - y).natAbs ≤ m) ∨ (x - y).natAbs = a

/-- Distinct vertices at graph distance at most two. -/
def SquareAdj (m a : Nat) (x y : Int) : Prop :=
  x ≠ y ∧ (Adj m a x y ∨ ∃ z, Adj m a x z ∧ Adj m a z y)

def SquareCan (m a k : Nat) : Prop :=
  ∃ c : Int → Nat, (∀ x, c x < k) ∧ ∀ x y, SquareAdj m a x y → c x ≠ c y

def SquareExact (m a k : Nat) : Prop :=
  SquareCan m a k ∧ ∀ j, SquareCan m a j → k ≤ j

private theorem two_steps {m a : Nat} {x y z : Int} (hne : x ≠ y)
    (hx : Adj m a x z) (hy : Adj m a z y) :
    Ban (2*m+1) (a+m+1) (x-y).natAbs := by
  unfold Adj at hx hy
  unfold Ban
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

private theorem build_path {m a : Nat} {x y : Int} (hm : 2 ≤ m) (ha : m < a)
    (hxy : x ≤ y) (h : Ban (2*m+1) (a+m+1) (x-y).natAbs) :
    SquareAdj m a x y := by
  refine ⟨by unfold Ban at h; omega, ?_⟩
  rcases h with h | h | h
  · by_cases hsmall : (x-y).natAbs ≤ m
    · exact .inl (.inl ⟨by omega, hsmall⟩)
    · exact .inr ⟨x + m, .inl ⟨by omega, by omega⟩, .inl ⟨by omega, by omega⟩⟩
  · by_cases heq : (x-y).natAbs = a
    · exact .inl (.inr heq)
    · exact .inr ⟨x + a, .inr (by omega), .inl ⟨by omega, by omega⟩⟩
  · exact .inr ⟨x + a, .inr (by omega), .inr (by omega)⟩

private theorem adj_symm {m a : Nat} {x y : Int} (h : Adj m a x y) : Adj m a y x := by
  unfold Adj at *
  omega

/-- The three pieces of Ban are exactly the possible nonzero distances
    along a path of one or two edges. -/
theorem square_adj_iff {m a : Nat} (hm : 2 ≤ m) (ha : m < a) (x y : Int) :
    SquareAdj m a x y ↔ Ban (2*m+1) (a+m+1) (x-y).natAbs := by
  constructor
  · rintro ⟨hne, h | ⟨z, hx, hy⟩⟩
    · unfold Adj at h
      unfold Ban
      omega
    · exact two_steps hne hx hy
  · intro h
    by_cases hxy : x ≤ y
    · exact build_path hm ha hxy h
    · rw [show (x-y).natAbs = (y-x).natAbs by omega] at h
      obtain ⟨hne, h' | ⟨z, hy, hx⟩⟩ := build_path hm ha (by omega : y ≤ x) h
      · exact ⟨Ne.symm hne, .inl (adj_symm h')⟩
      · exact ⟨Ne.symm hne, .inr ⟨z, adj_symm hx, adj_symm hy⟩⟩

theorem square_can_iff {m a k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareCan m a k ↔ Can (2*m+1) (a+m+1) k := by
  constructor
  · rintro ⟨c, hc, hs⟩
    refine ⟨c, hc, fun x d hd => hs x (x + d) ((square_adj_iff hm ha _ _).mpr ?_)⟩
    rwa [show (x - (x + (d : Int))).natAbs = d by omega]
  · rintro ⟨c, hc, hs⟩
    refine ⟨c, hc, ?_⟩
    intro x y h
    have hd := (square_adj_iff hm ha x y).mp h
    by_cases hxy : x ≤ y
    · have hne := hs x _ hd
      rwa [show x + ((x-y).natAbs : Int) = y by omega] at hne
    · have hne := hs y _ hd
      rw [show y + ((x-y).natAbs : Int) = x by omega] at hne
      exact Ne.symm hne

theorem square_exact_iff {m a k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareExact m a k ↔ Exact (2*m+1) (a+m+1) k := by
  simp only [SquareExact, Exact, square_can_iff hm ha]

end Spike
