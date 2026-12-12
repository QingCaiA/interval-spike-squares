import Spike.Basic

namespace Spike

/-- Each vertex receives b different entries in the palette of size k.
    All pairs of slots are disjoint across a forbidden difference. -/
def Fold (L n b k : Nat) (f : Int → Nat → Nat) : Prop :=
  (∀ x i, i < b → f x i < k) ∧
  (∀ x i j, i < b → j < b → f x i = f x j → i = j) ∧
  ∀ (x : Int) (d i j : Nat), Ban L n d → i < b → j < b → f x i ≠ f (x + d) j

def Multi (L n b k : Nat) : Prop := ∃ f, Fold L n b k f

end Spike
