import Spike.Basic

namespace Spike

/- Counting and saturation for a finite list of vertices. -/
private theorem count_bound {m k : Nat} (f : Nat → Nat) (hb : ∀ i, i < m → f i < k)
    (hd : ∀ i j, i < j → j < m → f i ≠ f j) : m ≤ k := by
  induction k generalizing m f with
  | zero =>
    by_cases h : 0 < m
    · exact False.elim (Nat.not_lt_zero _ (hb 0 h))
    · omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      let g := fun i => if f i = k then f m else f i
      apply Nat.succ_le_succ
      apply ih g
      · intro i hi
        have := hd i m hi (by omega)
        have := hb i (by omega)
        have := hb m (by omega)
        unfold g
        split <;> omega
      · intro i j hij hj
        have := hd i j hij (by omega)
        have := hd i m (by omega) (by omega)
        have := hd j m hj (by omega)
        unfold g
        split <;> split <;> omega

private theorem full_range {m : Nat} (f : Nat → Nat) (hb : ∀ i, i < m → f i < m)
    (hd : ∀ i j, i < j → j < m → f i ≠ f j) {a : Nat} (ha : a < m) :
    ∃ i, i < m ∧ f i = a := by
  apply Classical.byContradiction
  intro h
  have hne : ∀ i, i < m → f i ≠ a := fun i hi he => h ⟨i, hi, he⟩
  have bad : m + 1 ≤ m := by
    apply count_bound (fun i => if i < m then f i else a)
    · intro i _
      split
      · exact hb i (by omega)
      · exact ha
    · intro i j hij hj
      rw [ite_eq_left (show i < m from by omega)]
      split
      · exact hd i j hij (by omega)
      · exact hne i (by omega)
  omega

private theorem separate {L n k : Nat} {c : Int → Nat} (hc : Proper L n k c)
    {x y : Int} (h : (0 < y - x ∧ y - x < L) ∨
      (n ≤ y - x + L ∧ y - x < n) ∨ y - x + L + 1 = 2 * n) (hn : L < n) :
    c x ≠ c y := by
  have hne := hc.2 x (y - x).toNat (by unfold Ban; omega)
  rw [show x + ((y - x).toNat : Int) = y from by omega] at hne
  exact hne

/-- The first L positions are consecutive. Two more lie outside, one on each side. -/
private def vertex (L n : Nat) (x : Int) (i : Nat) : Int :=
  if i < L then x + i else if i = L then x + L - n else x + n - 1

private theorem distinct {L n k : Nat} {c : Int → Nat} (hn : L < n)
    (hc : Proper L n k c) (x : Int) :
    ∀ i j, i < j → j < L+2 → c (vertex L n x i) ≠ c (vertex L n x j) := by
  intro i j h hj
  unfold vertex
  by_cases hi : i < L
  · rw [ite_eq_left hi]
    split
    · exact separate hc (by omega) hn
    · split
      · exact (separate hc (by omega) hn).symm
      · exact separate hc (by omega) hn
  · rw [ite_eq_right hi, ite_eq_left (show i = L from by omega),
        ite_eq_right (show ¬ j < L from by omega), ite_eq_right (show ¬ j = L from by omega)]
    exact separate hc (by omega) hn

/-- The interval and its two outside vertices form a clique. -/
theorem clique_bound {L n k : Nat} (_hL : 4 ≤ L) (hn : L < n) (hc : Can L n k) :
    L + 2 ≤ k := by
  obtain ⟨c, hc⟩ := hc
  exact count_bound (fun i => c (vertex L n 0 i)) (fun _ _ => hc.1 _) (distinct hn hc 0)

private theorem window {L n : Nat} {c : Int → Nat} (hn : L < n)
    (hc : Proper L n (L+2) c) (x y : Int) :
    (∃ z, x ≤ z ∧ z < x + L ∧ c y = c z) ∨ c y = c (x + L - n) ∨ c y = c (x + n - 1) := by
  obtain ⟨i, _, he⟩ := full_range (fun i => c (vertex L n x i)) (fun _ _ => hc.1 _)
    (distinct hn hc x) (hc.1 y)
  unfold vertex at he
  split at he
  · exact .inl ⟨x + i, by omega, by omega, he.symm⟩
  · split at he
    · exact .inr (.inl he.symm)
    · exact .inr (.inr he.symm)

/- If x repeats early then every outside vertex two windows later
   must have the color of x+1. Use the intermediate window to
   exclude both old outside colors. The argument works on either side. -/
private theorem forced {L n : Nat} {c : Int → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Proper L n (L+2) c) (x u v : Int)
    (hs : (u = (L : Int) - n ∧ v = (n : Int) - 1) ∨
          (v = (L : Int) - n ∧ u = (n : Int) - 1))
    (hr : c x = c (x + L) ∨ c x = c (x + L + 1)) :
    c (x + 2 + u) = c (x + 1) := by
  have avail (t : Int) :
      (∃ z, t ≤ z ∧ z < t + L ∧ c (x + 2 + u) = c z) ∨
      c (x + 2 + u) = c (t + u) ∨ c (x + 2 + u) = c (t + v) := by
    rcases window hn hc t (x + 2 + u) with h | h | h
    · exact .inl h
    · rcases hs with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact .inr (.inl (by rw [show t + u = t + L - n from by omega]; exact h))
      · exact .inr (.inr (by rw [show t + v = t + L - n from by omega]; exact h))
    · rcases hs with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact .inr (.inr (by rw [show t + v = t + n - 1 from by omega]; exact h))
      · exact .inr (.inl (by rw [show t + u = t + n - 1 from by omega]; exact h))
  have avoid (z : Int) (hz : x+2 ≤ z) (hz' : z < x+2+L) : c (x+2+u) ≠ c z := by
    rcases hs with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact separate hc (by omega) hn
    · exact (separate hc (by omega) hn).symm
  rcases avail (x+1) with ⟨z,hz,hz',he⟩ | he | he
  · by_cases h : z = x+1
    · exact h ▸ he
    · exact False.elim (avoid z (by omega) (by omega) he)
  · exact False.elim ((separate hc (x := x+1+u) (y := x+2+u) (by omega) hn) he.symm)
  · rcases avail x with ⟨z,hz,hz',he'⟩ | he' | he'
    · by_cases h : z = x
      · subst z
        rcases hr with hr | hr
        · exact False.elim (avoid (x+L) (by omega) (by omega) (he'.trans hr))
        · exact False.elim (avoid (x+L+1) (by omega) (by omega) (he'.trans hr))
      · by_cases h' : z = x+1
        · exact h' ▸ he'
        · exact False.elim (avoid z (by omega) (by omega) he')
    · exact False.elim ((separate hc (x := x+u) (y := x+2+u) (by omega) hn) he'.symm)
    · exact False.elim ((separate hc (x := x+v) (y := x+1+v) (by omega) hn)
        (he'.symm.trans he))

private theorem spread {L n : Nat} {c : Int → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Proper L n (L+2) c) {x y : Int} (hxy : x < y) (hgap : y < x + (L+2 : Nat)) :
    c x ≠ c y := by
  by_cases h : y < x + L
  · exact separate hc (by omega) hn
  intro he
  have hr : c x = c (x + L) ∨ c x = c (x + L + 1) := by
    by_cases h' : y = x + L
    · exact .inl (h' ▸ he)
    · have hh : y = x + L + 1 := by omega
      exact .inr (hh ▸ he)
  have left := forced hL hn hc x ((L : Int) - n) ((n : Int) - 1) (.inl ⟨rfl,rfl⟩) hr
  have right := forced hL hn hc x ((n : Int) - 1) ((L : Int) - n) (.inr ⟨rfl,rfl⟩) hr
  exact separate hc (x := x + 2 + ((L : Int) - n)) (y := x + 2 + ((n : Int) - 1))
    (by omega) hn (left.trans right.symm)

/-- Any coloring at the clique bound repeats after L+2 positions. -/
theorem rigid {L n : Nat} {c : Int → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Proper L n (L+2) c) : Period (L+2) c := by
  intro x
  obtain ⟨i, hi, he⟩ := full_range (m := L+2) (fun i => c (x+i)) (fun _ _ => hc.1 _)
    (fun _ _ hij hj => spread hL hn hc (by omega) (by omega)) (hc.1 (x + (L+2 : Nat)))
  by_cases h : i = 0
  · simpa [h] using he.symm
  · exact False.elim (spread hL hn hc (x := x+i) (y := x+(L+2 : Nat))
      (by omega) (by omega) he)

/-- The middle forbidden interval excludes every other residue of n. -/
theorem necessary {L n : Nat} (hL : 4 ≤ L) (hn : L < n) (hc : Can L n (L+2)) :
    n % (L+2) = 0 ∨ n % (L+2) = L+1 := by
  obtain ⟨c, hc⟩ := hc
  have per := rigid hL hn hc
  have mult (j : Nat) : c (0 + ((L+2)*j : Nat)) = c 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Int.natCast_add, ← Int.add_assoc, per, ih]
  by_cases h : n % (L+2) = 0
  · exact .inl h
  by_cases h' : n % (L+2) = L+1
  · exact .inr h'
  have hm := Nat.mod_lt n (show 0 < L+2 from by omega)
  have hd := Nat.mod_add_div n (L+2)
  exact False.elim (hc.2 0 ((L+2)*(n/(L+2))) (.inr (.inl (by omega)))
    (mult (n/(L+2))).symm)

end Spike
