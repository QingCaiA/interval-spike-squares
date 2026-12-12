import Spike.Classify
import Spike.Pair
import Spike.Triple
import Spike.Prefix
import Spike.Arc
import Spike.Double

namespace Spike

/-- The piecewise answer through n = 4L+1. -/
def initial (L n : Nat) : Nat :=
  if n = L+1 then L+2
  else if n ≤ 2*L then n
  else if n = 2*L+1 then (3*L+3)/2
  else if n = 2*L+2 then (4*L+7)/3
  else if n = 2*L+3 then L+2
  else if n ≤ 3*L+2 then (n+1)/2
  else if n = 3*L+3 then (5*L+9)/4
  else if n = 3*L+4 then (7*L+16)/6
  else if n = 3*L+5 then L+2
  else (n+2)/3

private theorem quotient_band {L n t : Nat} (hL : 5 ≤ L) (hn : L < n)
    (hs : t*(L+2) ≤ n) (hl : t*L < n) (hu : n ≤ (t+1)*L) :
    Exact L n (roof n t) := by
  apply window_exact (by omega) hn _ hs
  have lp : 0 < L := by omega
  have lo := (Nat.le_div_iff_mul_le lp).mpr (show t*L ≤ n-1 by omega)
  have up := (Nat.div_lt_iff_lt_mul lp).mpr (show n-1 < (t+1)*L by omega)
  omega

private theorem on_edge {L n j : Nat} (hL : 5 ≤ L) (hn : L < n)
    (he : n = (L+2)*j + (L+1)) : Exact L n (L+2) := by
  apply (minimum_iff (by omega) hn).mpr
  right
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem initial_exact {m n : Nat} (hm : 2 ≤ m) (hn : 2*m+1 < n) (hu : n ≤ 4*(2*m+1)+1) :
    Exact (2*m+1) n (initial (2*m+1) n) := by
  let L := 2*m+1
  have e : L = 2*m+1 := rfl
  have hl : 5 ≤ L := by omega
  change Exact L n (initial L n)
  unfold initial
  split
  · exact on_edge (j := 0) hl hn (by omega)
  split
  · have h := quotient_band (L := L) (n := n) (t := 1) hl hn (by omega) (by omega) (by omega)
    rwa [show roof n 1 = n by unfold roof; omega] at h
  split
  · rw [show n = 4*m+3 by omega, show (3*L+3)/2 = 3*m+3 by omega]
    exact pair_exact hm
  split
  · rw [show n = 2*L+2 by omega]
    exact triple_exact hl
  split
  · exact on_edge (j := 1) hl hn (by omega)
  split
  · by_cases h : n ≤ 3*L
    · have hb := quotient_band (L := L) (n := n) (t := 2) hl hn (by omega) (by omega) (by omega)
      rwa [show roof n 2 = (n+1)/2 by unfold roof; omega] at hb
    by_cases he : n = 3*L+1
    · have hb := boundary_exact (L := L) (n := n) (t := 3) (by omega) (by omega) he (by omega)
      rwa [show roof n (3-1) = (n+1)/2 by unfold roof; omega] at hb
    obtain ⟨c,hc,_⟩ := cycle_upper (L := L) (n := n) (q := 2) (k := (n+1)/2)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨⟨c,hc⟩, fun k hcan => ?_⟩
    rw [show n = 3*L+2 by omega] at hcan
    have := double_lower hl hcan
    omega
  split
  · rw [show n = 3*L+3 by omega]
    exact ⟨three_upper hl (by omega) (by omega), fun k hc => by have := three_lower hl hc; omega⟩
  split
  · rw [show n = 3*L+4 by omega]
    exact ⟨four_upper hl (by omega), fun k hc => by have := four_lower hl hc; omega⟩
  split
  · exact on_edge (j := 2) hl hn (by omega)
  by_cases h : n ≤ 4*L
  · have hb := quotient_band (L := L) (n := n) (t := 3) hl hn (by omega) (by omega) (by omega)
    rwa [show roof n 3 = (n+2)/3 by unfold roof; omega] at hb
  have hb := boundary_exact (L := L) (n := n) (t := 4) (by omega) (by omega) (by omega) (by omega)
  rwa [show roof n (4-1) = (n+2)/3 by unfold roof; omega] at hb

theorem square_initial {m a : Nat} (hm : 2 ≤ m) (ha : m < a) (hu : a ≤ 7*m+4) :
    SquareExact m a (initial (2*m+1) (a+m+1)) := by
  rw [square_exact_iff hm ha]
  exact initial_exact hm (by omega) (by omega)

end Spike
