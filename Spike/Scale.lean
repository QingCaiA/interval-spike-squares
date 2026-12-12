import Spike.Fold

namespace Spike

/- Modulo n, each forbidden difference has the form ±u with
   1 ≤ u ≤ L+1. Multiplication by t separates both circular directions. -/
private theorem shift_size {L n t : Nat} (hL : 4 ≤ L)
    (hsep : t * (L+2) ≤ n) {d : Nat} (hd : Ban L n d) :
    ∃ e z : Int, (d : Int)*t = e + n*z ∧ (t : Int) ≤ e ∧ e+t ≤ n := by
  have h : ((L : Int)+2)*t ≤ n := by
    rw [Nat.mul_comm] at hsep
    have hh : (((L+2)*t : Nat) : Int) ≤ n := by omega
    simpa only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] using hh
  have bounds (u : Int) (ha : 1 ≤ u) (hb : u ≤ (L : Int)+1) :
      (t : Int) ≤ u*t ∧ u*t+t ≤ n := by
    have h₁ := Int.mul_le_mul_of_nonneg_right ha (show (0 : Int) ≤ t by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_right (show u+1 ≤ (L : Int)+2 by omega)
      (show (0 : Int) ≤ t by omega)
    rw [Int.one_mul] at h₁
    rw [Int.add_mul, Int.one_mul] at h₂
    omega
  rcases hd with hd | hd | hd
  · exact ⟨(d : Int)*t, 0, by grind, bounds d (by omega) (by omega)⟩
  · have h' := bounds ((n : Int)-d) (by omega) (by omega)
    exact ⟨(n : Int) - ((n : Int)-d)*t, (t : Int)-1, by grind, by omega, by omega⟩
  · have h' := bounds (2*(n : Int)-d) (by omega) (by omega)
    exact ⟨(n : Int) - (2*(n : Int)-d)*t, 2*(t : Int)-1, by grind, by omega, by omega⟩

/-- Multiplication by t modulo n gives a circular (n,t)-coloring.
    Both arc lengths between the two residues are at least t. -/
theorem circular_upper {L n t : Nat} (hL : 4 ≤ L) (ht : 0 < t)
    (hsep : t * (L+2) ≤ n) (x : Int) (d : Nat) (hd : Ban L n d) :
    let u := (x*t % n).toNat
    let v := ((x+d)*t % n).toNat
    (u+t ≤ v ∧ v+t ≤ u+n) ∨ (v+t ≤ u ∧ u+t ≤ v+n) := by
  obtain ⟨e, z, h, he, he'⟩ := shift_size hL hsep hd
  have hn : (0 : Int) < n := by omega
  have hlo := Int.emod_nonneg (x*t) (show (n : Int) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos (x*t) hn
  have hv : (x+d)*t % n = (x*t % n + e) % n := by
    rw [Int.add_mul, h, ← Int.add_assoc, Int.add_mul_emod_self_left]
    rw [Int.add_emod (x*t % n), Int.emod_emod, ← Int.add_emod]
  dsimp only
  rw [hv]
  by_cases hw : x*t % n + e < n
  · rw [Int.emod_eq_of_lt (by omega) hw]
    omega
  · rw [← Int.sub_emod_right (x*t % n + e) n,
        Int.emod_eq_of_lt (a := x*t % n + e - n) (by omega) (by omega)]
    omega

/- Rounding a scaled arc preserves the two required inequalities. -/
private theorem scale_arcs {u v n t b k : Nat} (ht : 0 < t) (hsize : n*b ≤ k*t)
    (ha : u+t ≤ v) (hb : v+t ≤ u+n) :
    u*b/t+b ≤ v*b/t ∧ v*b/t+b ≤ u*b/t+k := by
  constructor
  · rw [← Nat.add_mul_div_left (u*b) b ht]
    exact Nat.div_le_div_right (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right b ha)
  · rw [← Nat.add_mul_div_left (v*b) b ht, ← Nat.add_mul_div_right (u*b) k ht]
    apply Nat.div_le_div_right
    have hs := Nat.mul_le_mul_right b hb
    rw [Nat.add_mul, Nat.add_mul] at hs
    omega

private theorem apart_mod {a b k : Nat} (ha : a < b) (hb : b < a+k) :
    a % k ≠ b % k := by
  have hk : 0 < k := by omega
  have hm := Nat.mod_lt a hk
  have e : b % k = (a % k + (b-a)) % k := by
    rw [Nat.mod_add_mod, Nat.add_sub_of_le (by omega)]
  rw [e]
  by_cases h : a % k + (b-a) < k
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (show a % k + (b-a) ≥ k by omega),
        Nat.mod_eq_of_lt (a := a % k + (b-a) - k) (by omega)]
    omega

/-- Scale each circular position and assign b consecutive palette slots.
    This works for every integral palette meeting the density inequality. -/
theorem scale_upper {L n t b k : Nat} (hL : 4 ≤ L) (ht : 0 < t)
    (hsep : t * (L+2) ≤ n) (hsize : n * b ≤ k * t) : Multi L n b k := by
  have htn : t ≤ n := by
    have h := Nat.mul_le_mul_left t (show 1 ≤ L+2 by omega)
    omega
  have hbk : b ≤ k := by
    have h := Nat.mul_le_mul_right b htn
    rw [Nat.mul_comm t b] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hsize) ht
  let g (x : Int) := (x*t % n).toNat * b / t
  refine ⟨fun x i => (g x + i) % k, ?_, ?_, ?_⟩
  · intro x i hi
    exact Nat.mod_lt _ (by omega)
  · intro x i j hi hj he
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact False.elim (apart_mod (a := g x + i) (b := g x + j)
        (by omega) (by omega) he)
    · exact h
    · exact False.elim (apart_mod (a := g x + j) (b := g x + i)
        (by omega) (by omega) he.symm)
  · intro x d i j hd hi hj
    dsimp only
    rcases circular_upper hL ht hsep x d hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h : g x + b ≤ g (x+d) ∧ g (x+d) + b ≤ g x + k :=
        scale_arcs ht hsize h₁ h₂
      exact apart_mod (by omega) (by omega)
    · have h : g (x+d) + b ≤ g x ∧ g x + b ≤ g (x+d) + k :=
        scale_arcs ht hsize h₁ h₂
      exact (apart_mod (by omega) (by omega)).symm

end Spike
