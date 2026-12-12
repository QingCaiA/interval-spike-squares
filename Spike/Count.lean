import Spike.Fold

namespace Spike

/-- Sum over the first n natural numbers. -/
noncomputable def total (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun i a => a + f i) n

theorem total_zero (f : Nat → Nat) : total 0 f = 0 := rfl
theorem total_step (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := rfl

theorem tot_eq {n a : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = a) :
    total n f = n*a := by
  induction n with
  | zero => simp [total_zero]
  | succ n ih =>
    rw [total_step, ih (fun i hi => h i (by omega)), h n (by omega), Nat.succ_mul]

theorem tot_bound {n a : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i ≤ a) :
    total n f ≤ n*a ∧ (total n f = n*a → ∀ i, i < n → f i = a) := by
  induction n with
  | zero => simp [total_zero]
  | succ n ih =>
    obtain ⟨hle, heq⟩ := ih fun i hi => h i (by omega)
    have hn := h n (by omega)
    rw [total_step, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro he i hi
    by_cases h' : i = n
    · subst i
      omega
    · exact heq (by omega) i (by omega)

private theorem tot_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total_step, ih]
    omega

theorem tot_swap (m n : Nat) (f : Nat → Nat → Nat) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [total_zero]
    exact (show total n (fun _ => 0) = 0 by
      simpa using tot_eq (n := n) (a := 0) (f := fun _ => 0) (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [total_step, ih]
    exact (tot_add n (fun j => total m (fun i => f i j)) (f m)).symm

/-- Incidence of one color on the nonnegative vertices. -/
def Col (L n : Nat) (w : Nat → Nat) : Prop :=
  (∀ i, w i ≤ 1) ∧ ∀ i j, i < j → 0 < w i → 0 < w j → ¬ Ban L n (j-i)

noncomputable def column (b : Nat) (f : Int → Nat → Nat) (a i : Nat) : Nat :=
  total b (fun j => if f i j = a then 1 else 0)

private theorem no_hits {m : Nat} {p : Nat → Prop} [DecidablePred p]
    (hn : ∀ i, i < m → ¬ p i) : total m (fun i => if p i then 1 else 0) = 0 := by
  have h := tot_eq (n := m) (a := 0) (f := fun i => if p i then 1 else 0)
    (fun i hi => ite_eq_right (hn i hi))
  simpa using h

private theorem one_hit {m : Nat} {p : Nat → Prop} [DecidablePred p]
    (hs : ∃ i, i < m ∧ p i) (hu : ∀ i j, i < m → j < m → p i → p j → i = j) :
    total m (fun i => if p i then 1 else 0) = 1 := by
  induction m with
  | zero => obtain ⟨i,hi,_⟩ := hs; omega
  | succ m ih =>
    rw [total_step]
    by_cases h : p m
    · have hn : ∀ i, i < m → ¬ p i := by
        intro i hi hp
        have := hu i m (by omega) (by omega) hp h
        omega
      rw [no_hits hn, ite_eq_left h]
    · obtain ⟨i,hi,hp⟩ := hs
      have hne : i ≠ m := fun e => h (e ▸ hp)
      rw [ih ⟨i, by omega, hp⟩ (fun a b ha hb => hu a b (by omega) (by omega)),
          ite_eq_right h]

private theorem hit_of_positive {m : Nat} {p : Nat → Prop} [DecidablePred p]
    (hp : 0 < total m (fun i => if p i then 1 else 0)) : ∃ i, i < m ∧ p i := by
  apply Classical.byContradiction
  intro h
  have hn : ∀ i, i < m → ¬ p i := fun i hi he => h ⟨i, hi, he⟩
  rw [no_hits hn] at hp
  omega

theorem cl_ok {L n b k : Nat} {f : Int → Nat → Nat} (hf : Fold L n b k f) (a : Nat) :
    Col L n (column b f a) := by
  constructor
  · intro i
    by_cases h : 0 < column b f a i
    · have hs := hit_of_positive (m := b) (p := fun j => f i j = a) h
      exact Nat.le_of_eq (one_hit hs
        (fun j l hj hl hj' hl' => hf.2.1 i j l hj hl (hj'.trans hl'.symm)))
    · omega
  · intro i j hij hi hj hb
    obtain ⟨u,hu,he⟩ := hit_of_positive (m := b) (p := fun u => f i u = a) hi
    obtain ⟨v,hv,he'⟩ := hit_of_positive (m := b) (p := fun v => f j v = a) hj
    have hne := hf.2.2 i (j-i) u v hb hu hv
    rw [show (i : Int) + ((j-i : Nat) : Int) = j from by omega] at hne
    exact hne (he.trans he'.symm)

theorem cl_sum {L n b k : Nat} {f : Int → Nat → Nat} (hf : Fold L n b k f) (i : Nat) :
    total k (fun a => column b f a i) = b := by
  unfold column
  rw [tot_swap k b (fun a j => if f i j = a then 1 else 0)]
  have h (j : Nat) (hj : j < b) : total k (fun a => if f i j = a then 1 else 0) = 1 :=
    one_hit (p := fun a => f i j = a) ⟨f i j, hf.1 i j hj, rfl⟩
      (fun _ _ _ _ h₁ h₂ => h₁.symm.trans h₂)
  simpa using tot_eq h

end Spike
