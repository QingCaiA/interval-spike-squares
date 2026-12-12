import Spike.Count
import Spike.Scale

namespace Spike

private noncomputable def win (w : Nat → Nat) (s m : Nat) := total m (fun i => w (s+i))

private theorem shift (w : Nat → Nat) (s m : Nat) :
    win w s m + w (s+m) = w s + win w (s+1) m := by
  induction m with
  | zero => simp [win, total_zero]
  | succ m ih =>
    unfold win at *
    simp only [total_step, show s+m.succ = s+1+m by omega]
    omega

private theorem extent {w : Nat → Nat} {s n D : Nat} (one : ∀ i, w i ≤ 1)
    (sep : ∀ i j, i < j → j < n → 0 < w (s+i) → 0 < w (s+j) → D ≤ j-i)
    (hp : 0 < win w s n) :
    ∃ i j, i ≤ j ∧ j < n ∧ 0 < w (s+i) ∧ 0 < w (s+j) ∧ win w s n * D ≤ j-i + D := by
  induction n with
  | zero => simp [win, total_zero] at hp
  | succ n ih =>
    have step : win w s (n+1) = win w s n + w (s+n) := rfl
    have ho := one (s+n)
    by_cases h : 0 < win w s n
    · obtain ⟨i,j,hij,hj,hi',hj',hb⟩ := ih (fun i j h₁ h₂ => sep i j h₁ (by omega)) h
      by_cases e : 0 < w (s+n)
      · have he := sep j n hj (by omega) hj' e
        refine ⟨i,n,by omega,by omega,hi',e,?_⟩
        rw [step, show w (s+n) = 1 by omega, Nat.succ_mul]
        omega
      · exact ⟨i,j,hij,by omega,hi',hj',by rwa [show win w s (n+1) = win w s n by omega]⟩
    · refine ⟨n,n,by omega,by omega,by omega,by omega,?_⟩
      rw [show win w s (n+1) = 1 by omega, Nat.one_mul]
      omega

private theorem window_bound {L n : Nat} {w : Nat → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Col L n w) (s : Nat) : win w s n ≤ (n-1)/L := by
  apply Nat.le_of_not_gt
  intro hbad
  have hor := (Nat.div_lt_iff_lt_mul (show 0 < L by omega)).mp hbad
  by_cases h : 0 < win w s n
  · have pair (i j : Nat) (hij : i < j) (hj : j < n)
        (hi' : 0 < w (s+i)) (hj' : 0 < w (s+j)) : L ≤ j-i ∧ j-i+L < n := by
      have hb := hc.2 (s+i) (s+j) (by omega) hi' hj'
      unfold Ban at hb
      omega
    obtain ⟨i,j,hij,hj,hi',hj',hb⟩ := extent hc.1
      (fun i j a b c d => (pair i j a b c d).1) h
    by_cases e : i = j
    · omega
    · have := (pair i j (by omega) hj hi' hj').2
      omega
  · rw [show win w s n = 0 by omega, Nat.zero_mul] at hor; omega

/- The same incidence three times in succession induces the two new
   cyclic exclusions, at L and L+1. -/
private theorem cyclic_bound {L n : Nat} {w : Nat → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Col L n w) (rep : ∀ i, i < 2*n → w (i+n) = w i) :
    win w 0 n * (L+2) ≤ n := by
  by_cases h : 0 < win w 0 n
  · have pair (i j : Nat) (hij : i ≤ j) (hj : j < n)
        (hi' : 0 < w (0+i)) (hj' : 0 < w (0+j)) :
        (i < j → L+2 ≤ j-i) ∧ j-i+(L+2) ≤ n := by
      simp only [Nat.zero_add] at hi' hj'
      have hai : 0 < w (i+n) := by rwa [rep i (by omega)]
      have haj : 0 < w (j+n) := by rwa [rep j (by omega)]
      have hai' : 0 < w (i+n+n) := by rwa [rep (i+n) (by omega)]
      have h₁ := hc.2 j (i+n) (by omega) hj' hai
      have h₂ := hc.2 j (i+n+n) (by omega) hj' hai'
      have h₃ := hc.2 i (j+n) (by omega) hi' haj
      by_cases e : i = j
      · unfold Ban at h₃
        omega
      · have h₄ := hc.2 i j (by omega) hi' hj'
        unfold Ban at h₁ h₂ h₃ h₄
        omega
    obtain ⟨i,j,hij,hj,hi',hj',hb⟩ := extent hc.1
      (fun i j a b c d => (pair i j (by omega) b c d).1 a) h
    have := (pair i j hij hj hi' hj').2
    omega
  · rw [show win w 0 n = 0 by omega, Nat.zero_mul]; omega

private theorem row_total {L n b k : Nat} {f : Int → Nat → Nat} (hf : Fold L n b k f) (s : Nat) :
    total k (fun a => win (column b f a) s n) = n*b := by
  unfold win
  rw [tot_swap k n (fun a i => column b f a (s+i))]
  exact tot_eq (fun i _ => cl_sum hf (s+i))

/-- The ordinary n-window obstruction, without any periodicity hypothesis. -/
theorem multi_lower {L n b k : Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Multi L n b k) : n*b ≤ k*((n-1)/L) := by
  obtain ⟨f,hf⟩ := hc
  rw [← row_total hf 0]
  exact (tot_bound (fun i _ => window_bound hL hn (cl_ok hf i) 0)).1

private theorem deficit {L n t : Nat} {w : Nat → Nat} (hL : 4 ≤ L) (hn : L < n)
    (ht : t = (n-1)/L) (hbad : n < t*(L+2)) (hc : Col L n w) :
    total (2*n+1) (fun s => win w s n) < (2*n+1)*t := by
  have lim (s : Nat) (_ : s < 2*n+1) : win w s n ≤ t := by
    rw [ht]; exact window_bound hL hn hc s
  obtain ⟨le,he⟩ := tot_bound lim
  apply Nat.lt_of_le_of_ne le
  intro e
  have rep (i : Nat) (hi : i < 2*n) : w (i+n) = w i := by
    have := shift w i n
    rw [he e i (by omega), he e (i+1) (by omega)] at this
    omega
  have h := cyclic_bound hL hn hc rep
  rw [he e 0 (by omega)] at h
  omega

/-- A uniform positive gap in the complementary regime. -/
theorem multi_gap {L n t b k : Nat} (hL : 4 ≤ L) (hn : L < n)
    (ht : t = (n-1)/L) (hbad : n < t*(L+2)) (hc : Multi L n b k) :
    (2*n+1)*(n*b) + k ≤ k*((2*n+1)*t) := by
  obtain ⟨f,hf⟩ := hc
  let B := 2*n+1
  have pos : 1 ≤ B*t := Nat.mul_pos (by unfold B; omega) (by
    by_cases e : t = 0
    · rw [e, Nat.zero_mul] at hbad; omega
    · omega)
  have bound (a : Nat) (_ : a < k) :
      total B (fun s => win (column b f a) s n) ≤ B*t - 1 := by
    have h := deficit hL hn ht hbad (cl_ok hf a)
    unfold B
    omega
  have le := (tot_bound bound).1
  rw [tot_swap k B (fun a s => win (column b f a) s n),
    tot_eq (a := n*b) (fun s _ => row_total hf s)] at le
  have eq : k*(B*t-1)+k = k*(B*t) := by
    rw [← Nat.mul_succ, show (B*t-1).succ = B*t by omega]
  change B*(n*b) + k ≤ k*(B*t)
  omega

/-- Exact feasibility for every fold multiplicity in the sharp region. -/
theorem multi_iff {L n t b k : Nat} (hL : 4 ≤ L) (hn : L < n)
    (ht : t = (n-1)/L) (hs : t*(L+2) ≤ n) :
    Multi L n b k ↔ n*b ≤ k*t := by
  have hpos : 0 < t := by
    rw [ht]
    exact Nat.div_pos (by omega) (by omega)
  exact ⟨fun h => ht.symm ▸ multi_lower hL hn h, scale_upper hL hpos hs⟩

/-- The window ratio is attainable exactly on the indicated domain. -/
theorem tight_iff {L n t : Nat} (hL : 4 ≤ L) (hn : L < n)
    (ht : t = (n-1)/L) : Multi L n t n ↔ t*(L+2) ≤ n := by
  refine ⟨fun h => ?_, fun hs => (multi_iff hL hn ht hs).mpr (by omega)⟩
  apply Classical.byContradiction
  intro bad
  have hgap := multi_gap hL hn ht (by omega) h
  rw [Nat.mul_left_comm n] at hgap
  omega

/-- At equality every palette entry repeats as an incidence, even if
    a vertex's list of slots is reordered. -/
theorem equality_rigid {L n b k : Nat} {f : Int → Nat → Nat}
    (hL : 4 ≤ L) (hn : L < n) (hf : Fold L n b k f) (he : n*b = k*((n-1)/L))
    (x : Int) (a : Nat) (ha : a < k) :
    total b (fun j => if f (x+n) j = a then 1 else 0) =
    total b (fun j => if f x j = a then 1 else 0) := by
  let g (y : Int) := f (x+y)
  have hg : Fold L n b k g := by
    refine ⟨fun _ => hf.1 _, fun _ => hf.2.1 _, ?_⟩
    intro y d i j hd hi hj
    unfold g
    rw [← Int.add_assoc]
    exact hf.2.2 _ d i j hd hi hj
  have whole (s : Nat) : win (column b g a) s n = (n-1)/L :=
    (tot_bound (n := k) (f := fun u => win (column b g u) s n)
      (fun u _ => window_bound hL hn (cl_ok hg u) s)).2 ((row_total hg s).trans he) a ha
  have hw := shift (column b g a) 0 n
  rw [whole, whole, Nat.zero_add] at hw
  have hit : column b g a n = column b g a 0 := by omega
  simpa only [column, g, Int.natCast_zero, Int.add_zero] using hit

theorem one_iff {L n k : Nat} : Can L n k ↔ Multi L n 1 k := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun x _ => c x, fun x _ _ => hc.1 x, fun _ _ _ _ _ _ => by omega,
      fun x d _ _ hd _ _ => hc.2 x d hd⟩
  · rintro ⟨f,hf⟩
    exact ⟨fun x => f x 0, fun x => hf.1 x 0 (by omega),
      fun x d hd => hf.2.2 x d 0 0 hd (by omega) (by omega)⟩

/-- Lower bound when the shift n is required to be a period. -/
theorem period_bound {L n k : Nat} {c : Int → Nat} (hL : 4 ≤ L) (hn : L < n)
    (hc : Proper L n k c) (hp : Period n c) : n ≤ k*(n/(L+2)) := by
  let f (x : Int) (_ : Nat) := c x
  have hf : Fold L n 1 k f :=
    ⟨fun x _ _ => hc.1 x, fun _ _ _ _ _ _ => by omega, fun x d _ _ hd _ _ => hc.2 x d hd⟩
  have hb (a : Nat) (_ : a < k) : win (column 1 f a) 0 n ≤ n/(L+2) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    apply cyclic_bound hL hn (cl_ok hf a)
    intro i _
    simp only [column, f, Int.natCast_add, hp i]
  have := (tot_bound hb).1
  rwa [row_total hf, Nat.mul_one] at this

end Spike
