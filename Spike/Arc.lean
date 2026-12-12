import Spike.Basic

namespace Spike

/- If the residue increment on each edge stays in [q,P-q], grouping the
   residues in successive intervals of size q gives a proper coloring. -/
theorem arc_bins {L n k P q : Nat} (s : Int) (hq : 0 < q) (hp : 0 < P)
    (hk : P ≤ k*q)
    (hstep : ∀ d : Nat, Ban L n d → ∃ e z : Int,
      d*s = e + P*z ∧ (q : Int) ≤ e ∧ e+q ≤ P) :
    Can L n k := by
  have hp' : (0 : Int) < P := by omega
  refine ⟨fun x => (x*s % P).toNat / q, ?_, ?_⟩
  · intro x
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := Int.emod_lt_of_pos (x*s) hp'
    omega
  intro x d hd
  obtain ⟨e, z, he, hlo, hhi⟩ := hstep d hd
  dsimp only
  rw [Int.add_mul, he, ← Int.add_assoc, Int.add_mul_emod_self_left,
      ← Int.emod_add_emod (x*s) P e]
  let r := x*s % P
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < P := Int.emod_lt_of_pos _ hp'
  have hgap : r.toNat + q ≤ ((r+e) % P).toNat ∨
      ((r+e) % P).toNat + q ≤ r.toNat := by
    by_cases h : r + e < P
    · rw [Int.emod_eq_of_lt (by omega) h]
      omega
    · rw [← Int.sub_emod_right (r+e) P,
          Int.emod_eq_of_lt (by omega : 0 ≤ r+e-P) (by omega)]
      omega
  intro eq
  change r.toNat / q = ((r+e) % P).toNat / q at eq
  have h := Nat.mod_add_div r.toNat q
  rw [eq] at h
  have := Nat.mod_add_div ((r+e) % P).toNat q
  have := Nat.mod_lt r.toNat hq
  have := Nat.mod_lt ((r+e) % P).toNat hq
  omega

/- For the half-step multiplier (P-5)/2, choose the multiple of P
   by parity. Twice the resulting increment equals a*P-5*d. -/
private theorem half_step {P s d : Int} (hs : 2*s = P-5) (a : Int)
    (ha : (d-a) % 2 = 0) (lo : 8 ≤ a*P - 5*d) (hi : a*P - 5*d + 8 ≤ 2*P) :
    ∃ e z : Int, d*s = e + P*z ∧ 4 ≤ e ∧ e+4 ≤ P := by
  let z := (d-a)/2
  have hz : 2*z = d-a := by unfold z; omega
  have he : 2*(d*s - P*z) = a*P - 5*d := by
    rw [show 2*(d*s - P*z) = d*(2*s) - P*(2*z) by grind, hs, hz]
    grind
  exact ⟨d*s - P*z, z, by omega, by omega, by omega⟩

/-- For odd L and n = 3L+3 use period 5L+6 and bins of size four. -/
theorem three_upper {L k : Nat} (hL : 5 ≤ L) (hodd : L % 2 = 1)
    (hk : 5*L+6 ≤ k*4) : Can L (3*L+3) k := by
  let P := 5*L+6
  let s := ((P : Int)-5)/2
  have hs : 2*s = (P : Int)-5 := by unfold s P; omega
  apply arc_bins s (by omega) (by omega) hk
  intro d hd
  change ∃ e z : Int, (d : Int)*s = e + P*z ∧ 4 ≤ e ∧ e+4 ≤ P
  have hp : (P : Int) = 5*L+6 := by unfold P; omega
  rcases hd with h | h | h
  · by_cases hh : d % 2 = 0
    · exact half_step hs 2 (by omega) (by omega) (by omega)
    · exact half_step hs 1 (by omega) (by omega) (by omega)
  · by_cases hh : d % 2 = 0
    · exact half_step hs 4 (by omega) (by omega) (by omega)
    · exact half_step hs 3 (by omega) (by omega) (by omega)
  · exact half_step hs 6 (by omega) (by omega) (by omega)

/-- For n = 3L+4 use multiplier seven modulo 7L+11 and bins of size six. -/
theorem four_upper {L k : Nat} (hL : 5 ≤ L) (hk : 7*L+11 ≤ k*6) :
    Can L (3*L+4) k := by
  apply arc_bins 7 (by omega) (by omega) hk
  intro d hd
  rcases hd with h | h | h
  · exact ⟨(d : Int)*7, 0, by omega, by omega, by omega⟩
  · exact ⟨(d : Int)*7-2*(7*L+11), 2, by omega, by omega, by omega⟩
  · exact ⟨(d : Int)*7-4*(7*L+11), 4, by omega, by omega, by omega⟩

end Spike
