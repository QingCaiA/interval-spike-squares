import Std

namespace Spike

/-- The positive differences in the square, in interval coordinates. -/
def Ban (L n d : Nat) : Prop :=
  (0 < d ∧ d < L) ∨ (n ≤ d + L ∧ d < n) ∨ d + L + 1 = 2 * n

/-- A proper coloring on all integers, with palette 0, ..., k-1. -/
def Proper (L n k : Nat) (c : Int → Nat) : Prop :=
  (∀ x, c x < k) ∧ ∀ (x : Int) (d : Nat), Ban L n d → c x ≠ c (x + d)

def Can (L n k : Nat) : Prop := ∃ c, Proper L n k c

def Exact (L n k : Nat) : Prop := Can L n k ∧ ∀ j, Can L n j → k ≤ j

def Period (p : Nat) (c : Int → Nat) : Prop := ∀ x, c (x + p) = c x

end Spike
