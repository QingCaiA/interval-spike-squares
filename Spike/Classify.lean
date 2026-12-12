import Spike.Cycle
import Spike.Graph
import Spike.Rigid
import Spike.Windows
import Spike.Run

namespace Spike

/-- Ceiling division, used with positive arguments. -/
def roof (n q : Nat) := (n-1)/q + 1

private theorem roof_test {n q k : Nat} (hn : 0 < n) (hq : 0 < q) :
    roof n q ≤ k ↔ n ≤ k*q := by
  change (n-1)/q < k ↔ _
  rw [Nat.div_lt_iff_lt_mul hq]
  omega

theorem period_iff {L n k : Nat} (hL : 4 ≤ L) (hn : L < n) :
    (∃ c, Proper L n k c ∧ Period n c) ↔ n ≤ k*(n/(L+2)) := by
  constructor
  · rintro ⟨c,hc,hp⟩
    exact period_bound hL hn hc hp
  · intro h
    have hq : 0 < n/(L+2) := by
      by_cases e : n/(L+2) = 0
      · rw [e, Nat.mul_zero] at h; omega
      · exact Nat.pos_of_ne_zero e
    obtain ⟨c,hc,hp,_⟩ := cycle_upper hL hq (Nat.div_mul_le_self n (L+2)) h
    exact ⟨c,hc,hp⟩

theorem window_exact {L n t : Nat} (hL : 4 ≤ L) (hn : L < n)
    (ht : t = (n-1)/L) (hs : t*(L+2) ≤ n) :
    Exact L n (roof n t) := by
  have hpos : 0 < t := by rw [ht]; exact Nat.div_pos (by omega) (by omega)
  have h (k : Nat) : Can L n k ↔ roof n t ≤ k := by
    rw [one_iff, multi_iff hL hn ht hs, Nat.mul_one, roof_test (by omega) hpos]
  exact ⟨(h _).mpr (Nat.le_refl _), fun k => (h k).mp⟩

theorem boundary_exact {L n t : Nat} (hL : 4 ≤ L) (ht : 3 ≤ t)
    (he : n = t*L+1) (hs : (t-1)*(L+2) ≤ n) :
    Exact L n (roof n (t-1)) := by
  have hn : 0 < n := by omega
  have hp : 0 < t-1 := by omega
  have ub := (roof_test (k := roof n (t-1)) hn hp).mp (Nat.le_refl _)
  obtain ⟨c,hc,_⟩ := cycle_upper hL hp hs ub
  exact ⟨⟨c,hc⟩,fun j h => (roof_test hn hp).mpr (run_bound hL ht he h)⟩

def Good (L n : Nat) : Prop := n % (L+2) = 0 ∨ n % (L+2) = L+1

instance (L n : Nat) : Decidable (Good L n) := by unfold Good; infer_instance

def stableValue (L n : Nat) := if Good L n then L+2 else L+3

theorem minimum_iff {L n : Nat} (hL : 4 ≤ L) (hn : L < n) :
    Exact L n (L+2) ↔ Good L n :=
  ⟨fun h => necessary hL hn h.1, fun h => ⟨residue_upper hL hn h, fun _ => clique_bound hL hn⟩⟩

theorem next_value {L n : Nat} (hL : 4 ≤ L) (hn : L < n)
    (hbad : ¬ Good L n) (hc : Can L n (L+3)) : Exact L n (L+3) := by
  refine ⟨hc, fun j h => ?_⟩
  have bound := clique_bound hL hn h
  by_cases he : j = L+2
  · subst j
    exact False.elim (hbad (necessary hL hn h))
  · omega

theorem stable_exact {L n : Nat} (hL : 4 ≤ L) (hn : L < n)
    (hs : Good L n ∨ n % (L+2) ≤ n/(L+2)) :
    Exact L n (stableValue L n) := by
  unfold stableValue
  split
  · exact (minimum_iff hL hn).mpr (by assumption)
  next bad =>
    apply next_value hL hn bad
    have hr := hs.resolve_left bad
    have he := Nat.mod_add_div n (L+2)
    have hb : n ≤ (L+3)*(n/(L+2)) := by
      rw [show L+3 = (L+2)+1 by omega, Nat.succ_mul]
      omega
    obtain ⟨c,hc,_⟩ := (period_iff hL hn).mpr hb
    exact ⟨c,hc⟩

/-- For every L the remaining uncertainty lies below this explicit threshold. -/
theorem tail_exact {L n : Nat} (hL : 4 ≤ L) (hn : L < n) (ht : L*(L+2) ≤ n+1) :
    Exact L n (stableValue L n) := by
  apply stable_exact hL hn
  have hm := Nat.mod_lt n (show 0 < L+2 by omega)
  by_cases e : n % (L+2) = L+1
  · exact Or.inl (Or.inr e)
  right
  by_cases h : L ≤ n/(L+2)
  · omega
  have hp := Nat.mul_le_mul_right (L+2) (show n/(L+2)+1 ≤ L by omega)
  rw [Nat.succ_mul, Nat.mul_comm (n/(L+2))] at hp
  have := Nat.mod_add_div n (L+2)
  omega

theorem square_tail {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (ht : (2*m+1)*(2*m+3) ≤ a+m+2) :
    SquareExact m a (stableValue (2*m+1) (a+m+1)) := by
  rw [square_exact_iff hm ha]
  exact tail_exact (by omega) (by omega) ht

theorem square_window {m a t : Nat} (hm : 2 ≤ m) (ha : m < a)
    (ht : t = (a+m)/(2*m+1)) (hs : t*(2*m+3) ≤ a+m+1) :
    SquareExact m a (roof (a+m+1) t) := by
  rw [square_exact_iff hm ha]
  exact window_exact (by omega) (by omega) ht hs

end Spike
