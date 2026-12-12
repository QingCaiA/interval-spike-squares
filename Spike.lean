import Spike.Bands
import Spike.Five
import Spike.SquareFold

namespace Spike

/-- Complete specialization for steps 1, 2 and a. -/
def twoValue (a : Nat) : Nat :=
  if a % 7 = 3 ∨ a % 7 = 4 then 7
  else if a = 7 then 10
  else if a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 14 then 9
  else 8

theorem square_two {a : Nat} (ha : 2 < a) : SquareExact 2 a (twoValue a) := by
  rw [square_exact_iff (by decide) ha]
  by_cases h : a+2+1 ≤ 21
  · have e : twoValue a = initial 5 (a+2+1) := by
      unfold twoValue initial
      repeat' first | split | omega
    rw [e]
    exact initial_exact (m := 2) (by decide) (by omega) h
  · have e : twoValue a = stableValue 5 (a+2+1) := by
      unfold twoValue stableValue Good
      repeat' first | split | omega
    rw [e]
    exact five_large (by omega)

/-- Inputs outside the certified regions return none. -/
def answer (m a : Nat) : Option Nat :=
  let L := 2*m+1
  let n := a+m+1
  let t := (n-1)/L
  if m < 2 ∨ a ≤ m then none
  else if m = 2 then some (twoValue a)
  else if n ≤ 4*L+1 then some (initial L n)
  else if Good L n ∨ n % (L+2) ≤ n/(L+2) then some (stableValue L n)
  else if t*(L+2) ≤ n then some (roof n t)
  else if 3 ≤ t ∧ n = t*L+1 ∧ (t-1)*(L+2) ≤ n then some (roof n (t-1))
  else none

theorem answer_sound {m a k : Nat} (h : answer m a = some k) :
    2 ≤ m ∧ m < a ∧ SquareExact m a k := by
  unfold answer at h
  dsimp only at h
  split at h
  · contradiction
  next bad =>
    have hm : 2 ≤ m := by omega
    have ha : m < a := by omega
    refine ⟨hm,ha,?_⟩
    split at h
    next e =>
      subst m
      exact (Option.some.inj h) ▸ square_two ha
    rw [square_exact_iff hm ha]
    split at h
    next hu =>
      rw [← Option.some.inj h]
      exact initial_exact hm (by omega) hu
    split at h
    next hs =>
      rw [← Option.some.inj h]
      exact stable_exact (by omega) (by omega) hs
    split at h
    next hs =>
      rw [← Option.some.inj h]
      exact window_exact (by omega) (by omega) rfl hs
    split at h
    next hs =>
      rw [← Option.some.inj h]
      exact boundary_exact (by omega) hs.1 hs.2.1 hs.2.2
    contradiction

/-- On valid inputs any unanswered instance is in a bounded middle range. -/
theorem missing_region {m a : Nat} (hm : 2 ≤ m) (ha : m < a) (h : answer m a = none) :
    3 ≤ m ∧ 7*m+4 < a ∧ a+m+2 < (2*m+1)*(2*m+3) ∧
    (a+m+1) / (2*m+3) < (a+m+1) % (2*m+3) ∧
    a+m+1 < ((a+m)/(2*m+1))*(2*m+3) := by
  unfold answer at h
  dsimp only at h
  split at h
  · omega
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  next hs =>
    split at h
    · contradiction
    next hw =>
      have hb : ¬ Good (2*m+1) (a+m+1) := fun e => hs (.inl e)
      have hr : (a+m+1) / (2*m+3) < (a+m+1) % (2*m+3) :=
        Nat.lt_of_not_ge (fun e => hs (.inr e))
      have he : (a+m+1) % (2*m+3) ≠ 2*m+2 := fun e => hb (.inr e)
      have hm' := Nat.mod_lt (a+m+1) (show 0 < 2*m+3 by omega)
      have hd := Nat.mod_add_div (a+m+1) (2*m+3)
      have hp := Nat.mul_le_mul_left (2*m+3) (show (a+m+1)/(2*m+3)+1 ≤ 2*m+1 by omega)
      rw [Nat.mul_succ, Nat.mul_comm (2*m+3) (2*m+1)] at hp
      change ¬ ((a+m)/(2*m+1))*(2*m+3) ≤ a+m+1 at hw
      omega

theorem uncovered_example : answer 3 28 = none := by decide

end Spike
