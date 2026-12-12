import Spike.Basic

namespace Spike

/- A monochromatic chain at n = 3L+2. Each difference must avoid the
   middle interval and the isolated distance 5L+3. -/
private def Spaced (L : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < j → f i = f j →
    i+L ≤ j ∧ (j ≤ i+2*L+1 ∨ i+3*L+2 ≤ j) ∧ j ≠ i+5*L+3

/-- Mark the start of a step L or a chain of steps L+1, L, L+1. -/
private def marked (L : Nat) (f : Nat → Nat) (x : Nat) : Prop :=
  f (x+L) = f x ∨
    (f (x+L+1) = f x ∧ f (x+2*L+1) = f x ∧ f (x+3*L+2) = f x)

private instance markDec (L : Nat) (f : Nat → Nat) (x : Nat) : Decidable (marked L f x) := by
  unfold marked
  infer_instance

private def credit (L : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if marked L f x then 0 else L+2

private theorem credit_cap (L : Nat) (f : Nat → Nat) (x : Nat) : credit L f x ≤ L+2 := by
  unfold credit
  split <;> omega

private theorem entry {L : Nat} {f : Nat → Nat} (hL : 5 ≤ L) (hf : Spaced L f)
    {i j : Nat} (hij : i < j) (he : f i = f j) (hm : marked L f j) :
    j ≤ i+L+1 ∨ i+3*L+2 ≤ j := by
  have h := hf i j hij he
  rcases hm with h₁ | ⟨h₁,h₂,h₃⟩
  · have := hf i (j+L) (by omega) (he.trans h₁.symm)
    omega
  · have := hf i (j+L+1) (by omega) (he.trans h₁.symm)
    have := hf i (j+2*L+1) (by omega) (he.trans h₂.symm)
    have := hf i (j+3*L+2) (by omega) (he.trans h₃.symm)
    omega

private theorem after_L {L : Nat} {f : Nat → Nat} (hL : 5 ≤ L) (hf : Spaced L f)
    {x y z : Nat} (hy : y = x+L) (hz : z = y+L+1)
    (hxy : f x = f y) (hxz : f x = f z) : credit L f y = L+2 := by
  have hm : ¬ marked L f y := by
    rintro (h | ⟨_, h, _⟩)
    · have := hf (y+L) z (by omega) ((h.trans hxy.symm).trans hxz)
      omega
    · have := hf x (y+2*L+1) (by omega) (hxy.trans h.symm)
      omega
  exact ite_eq_right hm

/- Among any four successive steps some nonempty prefix pays for itself.
   The credit handles short initial pairs with total length at most 2L+1. -/
private theorem paid {L : Nat} {f : Nat → Nat} (hL : 5 ≤ L) (hf : Spaced L f)
    {x y z u v : Nat} (hxy : x < y) (hyz : y < z) (hzu : z < u) (huv : u < v)
    (ey : f x = f y) (ez : f x = f z) (eu : f x = f u) (ev : f x = f v) :
    2*x + credit L f x + (3*L+2) ≤ 2*y + credit L f y ∨
    2*x + credit L f x + 2*(3*L+2) ≤ 2*z + credit L f z ∨
    2*x + credit L f x + 3*(3*L+2) ≤ 2*u + credit L f u ∨
    2*x + credit L f x + 4*(3*L+2) ≤ 2*v + credit L f v := by
  have h₀ := credit_cap L f x
  have h₁ := hf x y hxy ey
  have h₂ := hf y z hyz (ey.symm.trans ez)
  have h₃ := hf x z (by omega) ez
  by_cases hz : x+3*L+2 ≤ z
  · by_cases hm : marked L f z
    · have ent := entry hL hf hyz (ey.symm.trans ez) hm
      by_cases hy : marked L f y
      · have := entry hL hf hxy ey hy
        omega
      · have hcy : credit L f y = L+2 := ite_eq_right hy
        omega
    · have hcz : credit L f z = L+2 := ite_eq_right hm
      omega
  have h₄ := hf z u hzu (ez.symm.trans eu)
  have h₅ := hf y u (by omega) (ey.symm.trans eu)
  have h₆ := hf x u (by omega) eu
  by_cases hy : y = x+L
  · have hx : credit L f x = 0 := ite_eq_left (show marked L f x from
      .inl (by rw [← hy, ey]))
    by_cases hz' : z = y+L+1
    · have := after_L hL hf hy hz' ey ez
      omega
    · omega
  have hu : u = x+3*L+2 ∨ x+5*L+4 ≤ u := by omega
  rcases hu with hu | hu
  · have hx : credit L f x = 0 := by
      have hm : marked L f x := .inr
        ⟨by rw [show x+L+1 = y from by omega, ey],
         by rw [show x+2*L+1 = z from by omega, ez],
         by rw [← hu, eu]⟩
      exact ite_eq_left hm
    have := hf u v huv (eu.symm.trans ev)
    have := hf z v (by omega) (ez.symm.trans ev)
    have := hf y v (by omega) (ey.symm.trans ev)
    have := hf x v (by omega) ev
    omega
  · omega

private theorem paid_index {L m : Nat} {f s : Nat → Nat}
    (hL : 5 ≤ L) (hf : Spaced L f) (hm : 4 ≤ m)
    (ho : ∀ i j, i < j → j ≤ m → s i < s j) (he : ∀ i, i ≤ m → f (s i) = f (s m)) :
    ∃ r, 0 < r ∧ r ≤ m ∧
      2*s 0 + credit L f (s 0) + r*(3*L+2) ≤ 2*s r + credit L f (s r) := by
  have hw (i : Nat) (hi : i ≤ m) : f (s 0) = f (s i) :=
    (he 0 (by omega)).trans (he i hi).symm
  rcases paid hL hf (ho 0 1 (by omega) (by omega)) (ho 1 2 (by omega) (by omega))
    (ho 2 3 (by omega) (by omega)) (ho 3 4 (by omega) (by omega))
    (hw 1 (by omega)) (hw 2 (by omega)) (hw 3 (by omega)) (hw 4 (by omega))
    with h | h | h | h
  · exact ⟨1, by omega, by omega, by simpa using h⟩
  · exact ⟨2, by omega, by omega, h⟩
  · exact ⟨3, by omega, by omega, h⟩
  · exact ⟨4, by omega, by omega, h⟩

private theorem chain_bound {L m : Nat} {f s : Nat → Nat}
    (hL : 5 ≤ L) (hf : Spaced L f)
    (ho : ∀ i j, i < j → j ≤ m → s i < s j) (he : ∀ i, i ≤ m → f (s i) = f (s m)) :
    2*s 0 + credit L f (s 0) + m*(3*L+2) ≤ 2*s m + 4*(3*L+2) := by
  induction m using Nat.strongRecOn generalizing s with
  | ind m ih =>
    by_cases hm : 4 ≤ m
    · obtain ⟨r,hp,hr,hb⟩ := paid_index hL hf hm ho he
      have ht := ih (m-r) (by omega) (s := fun i => s (r+i))
        (fun i j hij hj => ho (r+i) (r+j) (by omega) (by omega))
        (fun i hi => by
          change f (s (r+i)) = f (s (r+(m-r)))
          rw [Nat.add_sub_of_le hr]
          exact he _ (by omega))
      rw [Nat.add_zero, Nat.add_sub_of_le hr] at ht
      have ha : r*(3*L+2)+(m-r)*(3*L+2) = m*(3*L+2) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hr]
      omega
    · have h₀ : s 0 ≤ s m := by
        by_cases h : m = 0
        · rw [h]
          exact Nat.le_refl _
        · exact Nat.le_of_lt (ho 0 m (by omega) (by omega))
      have := credit_cap L f (s 0)
      have := Nat.mul_le_mul_right (3*L+2) (show m ≤ 3 from by omega)
      omega

private def reaches (f : Nat → Nat) (i m : Nat) : Prop :=
  ∃ s : Nat → Nat, s m = i ∧ (∀ a b, a < b → b ≤ m → s a < s b) ∧
    ∀ a, a ≤ m → f (s a) = f (s m)

private theorem extend_chain {f : Nat → Nat} {i j m : Nat}
    (h : reaches f i m) (hij : i < j) (he : f i = f j) : reaches f j (m+1) := by
  obtain ⟨s,hs,ho,hf⟩ := h
  let t := fun a => if a ≤ m then s a else j
  have ht : t (m+1) = j := ite_eq_right (by omega)
  refine ⟨t, ht, ?_, ?_⟩
  · intro a b hab hb
    unfold t
    rw [ite_eq_left (show a ≤ m from by omega)]
    split
    · exact ho a b hab (by omega)
    · by_cases ha : a = m
      · rwa [ha, hs]
      · have := ho a m (by omega) (by omega)
        omega
  · intro a ha
    rw [ht]
    unfold t
    split
    · rw [hf a (by omega), hs, he]
    · rfl

private theorem maximum_index {p : Nat → Prop} (hp : p 0) (n : Nat) :
    ∃ r, p r ∧ ∀ j, j ≤ n → p j → j ≤ r := by
  induction n with
  | zero => exact ⟨0, hp, fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : p (n+1)
    · exact ⟨n+1, h, fun _ h' _ => h'⟩
    · obtain ⟨r,hr,hs⟩ := ih
      refine ⟨r, hr, ?_⟩
      intro j hj hj'
      have hne : j ≠ n+1 := fun e => h (e ▸ hj')
      exact hs j (by omega) hj'

private theorem slots {m b : Nat} (f : Nat → Nat) (hb : ∀ i, i < m → f i < b)
    (hd : ∀ i j, i < j → j < m → f i ≠ f j) : m ≤ b := by
  have h : ((List.range m).map f).Nodup :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem
      (fun {_ _} _ hj hij => hd _ _ hij (List.mem_range.mp hj)))
  have hsub : (List.range m).map f ⊆ List.range b := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hb i (List.mem_range.mp hi))
  simpa using h.length_le_of_subset hsub

/- A longest monochromatic chain ending at i has a rank bounded by
   the chain inequality. The rank strictly increases within a color. -/
private theorem rank_count {L k : Nat} {f : Nat → Nat} (hL : 5 ≤ L)
    (hb : ∀ i, f i < k) (hf : Spaced L f) :
    (4*k+1)*(3*L+2) ≤ k*(2*(4*k+1)+4) := by
  let M := (4*k+1)*(3*L+2)
  let R := 2*(4*k+1)+4
  have hchain (i : Nat) := maximum_index (p := reaches f i)
    ⟨fun _ => i, rfl, fun a b hab hb => by omega, fun _ _ => rfl⟩ R
  let r := fun i => Classical.choose (hchain i)
  have spec (i : Nat) : reaches f i (r i) ∧ ∀ j, j ≤ R → reaches f i j → j ≤ r i :=
    Classical.choose_spec (hchain i)
  have hr (i : Nat) (hi : i < M) : r i < R := by
    obtain ⟨s, hs, ho, he⟩ := (spec i).1
    have hbound := chain_bound hL hf ho he
    rw [hs] at hbound
    have ha : R*(3*L+2) = 2*M + 4*(3*L+2) := by
      unfold R M
      rw [Nat.add_mul, Nat.mul_assoc]
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_right (3*L+2) (show R ≤ r i by omega)
    omega
  let g := fun i => k*r i + f i
  have hg (i : Nat) (hi : i < M) : g i < k*R := by
    have hm := Nat.mul_le_mul_left k (hr i hi)
    rw [Nat.mul_succ] at hm
    have := hb i
    unfold g
    omega
  have hd (i j : Nat) (hij : i < j) (hj : j < M) : g i ≠ g j := by
    intro he
    have he' := congrArg (fun a => a % k) he
    change (k*r i + f i) % k = (k*r j + f j) % k at he'
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hb i),
        Nat.mod_eq_of_lt (hb j)] at he'
    have hnext := extend_chain (spec i).1 hij he'
    have hh := (spec j).2 _ (hr i (by omega)) hnext
    have hm := Nat.mul_le_mul_left k hh
    rw [Nat.mul_succ] at hm
    have := hb i
    unfold g at he
    omega
  exact slots g hg hd

/-- A palette for n = 3L+2 has at least half as many colors as n. -/
theorem double_lower {L k : Nat} (hL : 5 ≤ L) (hc : Can L (3*L+2) k) :
    3*L+2 ≤ k*2 := by
  obtain ⟨c, hc⟩ := hc
  have hf : Spaced L (fun i => c i) := by
    intro i j hij he
    have h : ¬ Ban L (3*L+2) (j-i) := by
      intro hban
      have hne := hc.2 i (j-i) hban
      rw [show (i : Int) + ((j-i : Nat) : Int) = j by omega] at hne
      exact hne he
    unfold Ban at h
    omega
  have hcount := rank_count hL (fun i => hc.1 i) hf
  apply Classical.byContradiction
  intro hbad
  have hmul := Nat.mul_le_mul_left (4*k+1) (show k*2+1 ≤ 3*L+2 by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (4*k+1) (k*2), Nat.mul_assoc k 2] at hmul
  rw [Nat.mul_add k _ 4, Nat.mul_comm k 4] at hcount
  omega

end Spike
