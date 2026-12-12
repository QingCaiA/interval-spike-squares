import Spike.Basic

namespace Spike

/- Moving through the residues by a step between q and n-q
   necessarily changes the quotient after division by q. -/
private theorem quotient_changes {n q : Nat} (hq : 0 < q) {a b : Int}
    (hb : (q : Int) ≤ b) (hb' : b + q ≤ (n : Int)) :
    (a % n).toNat / q ≠ ((a+b) % n).toNat / q := by
  have hn : (0 : Int) < n := by omega
  have ha := Int.emod_lt_of_pos a hn
  have ha' := Int.emod_nonneg a (show (n : Int) ≠ 0 from by omega)
  rw [← Int.emod_add_emod a n b]
  let r := a % n
  change r.toNat / q ≠ ((r+b) % n).toNat / q
  have far : r.toNat + q ≤ ((r+b) % n).toNat ∨
      ((r+b) % n).toNat + q ≤ r.toNat := by
    by_cases h : r+b < n
    · rw [Int.emod_eq_of_lt (by omega) h]
      exact .inl (by omega)
    · have hr : (r+b) % n = r+b-n := by
        calc
          (r+b) % n = (r+b-n+n) % n := by rw [Int.sub_add_cancel]
          _ = (r+b-n) % n := Int.add_emod_right _ _
          _ = r+b-n := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hr]
      exact .inr (by omega)
  intro he
  have hm := Nat.mod_add_div r.toNat q
  rw [he] at hm
  have := Nat.mod_lt r.toNat hq
  have := Nat.mod_add_div ((r+b) % n).toNat q
  have := Nat.mod_lt ((r+b) % n).toNat hq
  omega

/-- A coloring that separates the first L+1 distances modulo n
    is also proper for the two intervals and the isolated distance. -/
private theorem from_cycle {L n k : Nat} {c : Int → Nat} (hb : ∀ x, c x < k)
    (hp : Period n c)
    (hs : ∀ (x : Int) (d : Nat), 1 ≤ d → d ≤ L+1 → c x ≠ c (x+d)) :
    Proper L n k c := by
  refine ⟨hb, ?_⟩
  intro x d hd
  rcases hd with h | h | h
  · exact hs x d (by omega) (by omega)
  · have hx := hs (x+d) (n-d) (by omega) (by omega)
    rw [show x + d + ((n-d : Nat) : Int) = x + n from by omega, hp] at hx
    exact hx.symm
  · have hx := hs (x+d) (L+1) (by omega) (by omega)
    rw [show x + d + ((L+1 : Nat) : Int) = x + n + n from by omega, hp, hp] at hx
    exact hx.symm

/-- Divide the residues of q*x modulo n into bins of size q,
    allowing the final bin to be smaller. -/
theorem cycle_upper {L n q k : Nat} (_hL : 4 ≤ L) (hq : 0 < q)
    (hsep : q * (L + 2) ≤ n) (hsize : n ≤ k * q) :
    ∃ c, Proper L n k c ∧ Period n c ∧
      ∀ (x : Int) (d : Nat), 1 ≤ d → d ≤ L+1 → c x ≠ c (x+d) := by
  let c := fun x : Int => ((x*q) % n).toNat / q
  have hn : (0 : Int) < n := by
    have h := Nat.mul_pos hq (show 0 < L+2 from by omega)
    omega
  have hb (x : Int) : c x < k := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    have h := Int.emod_lt_of_pos (x*q) hn
    omega
  have hp : Period n c := by
    intro x
    unfold c
    rw [Int.add_mul, Int.add_mul_emod_self_left]
  have hs (x : Int) (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ L+1) : c x ≠ c (x+d) := by
    have lo := Nat.mul_le_mul_left q hd
    have hi := Nat.mul_le_mul_left q (show d+1 ≤ L+2 from by omega)
    rw [Nat.mul_one] at lo
    rw [Nat.mul_succ] at hi
    unfold c
    rw [Int.add_mul, Int.mul_comm (d : Int) (q : Int), ← Int.natCast_mul]
    exact quotient_changes hq (by omega) (by omega)
  exact ⟨c, from_cycle hb hp hs, hp, hs⟩

private theorem multiple_period {p : Nat} {c : Int → Nat} (hp : Period p c) (j : Nat) :
    Period (p*j) c := by
  intro x
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, Int.natCast_add, ← Int.add_assoc, hp, ih]

/-- The clique-size palette is sufficient in the two admissible residue classes. -/
theorem residue_upper {L n : Nat} (hL : 4 ≤ L) (_hn : L < n)
    (h : n % (L+2) = 0 ∨ n % (L+2) = L+1) : Can L n (L+2) := by
  obtain ⟨c, hc, hp, hs⟩ := cycle_upper (n := L+2) (k := L+2) (q := 1)
    hL (by omega) (by simp) (by simp)
  have hp' := multiple_period hp (n / (L+2))
  have he := Nat.mod_add_div n (L+2)
  rcases h with h | h
  · rw [show (L+2)*(n/(L+2)) = n from by omega] at hp'
    exact ⟨c, from_cycle hc.1 hp' hs⟩
  · have hp₁ := multiple_period hp (n/(L+2)+1)
    rw [Nat.mul_succ, show (L+2)*(n/(L+2))+(L+2) = n+1 from by omega] at hp₁
    refine ⟨c, hc.1, ?_⟩
    intro x d hd
    rcases hd with hd | hd | hd
    · exact hs x d (by omega) (by omega)
    · have hx := hs (x+d) (n+1-d) (by omega) (by omega)
      rw [show x+d+((n+1-d : Nat) : Int) = x+((n+1 : Nat) : Int) from by omega, hp₁] at hx
      exact hx.symm
    · have hx := hs (x+d) 1 (by omega) (by omega)
      have hz : c (x+d+((1 : Nat) : Int)) = c x := by
        rw [← hp (x+d+((1 : Nat) : Int)),
          show x+d+((1 : Nat) : Int)+((L+2 : Nat) : Int) =
            x+((n+1 : Nat) : Int)+((n+1 : Nat) : Int) from by omega, hp₁, hp₁]
      rw [hz] at hx
      exact hx.symm

end Spike
