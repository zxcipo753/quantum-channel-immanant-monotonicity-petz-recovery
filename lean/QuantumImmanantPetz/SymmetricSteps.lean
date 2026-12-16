module

public import QuantumImmanantPetz.DirectedShift

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! For abelian groups of order a power of two, symmetric decrease
forces cancellation of every step class outside the involutions. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

theorem half_turn {n : ℕ} (he : g ^ (2^n : ℕ) = 1) (hg : g ≠ 1) :
    ∃ m : H, basicMatch m ∧ m.val.support ⊆ g.val.support := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,pow_one] at he
    exact (hg he).elim
  | succ n ih =>
    by_cases h : g*g = 1
    · obtain ⟨m,hm,hr⟩ := basic_restriction h hg
      exact ⟨m,hm,hr.subset⟩
    rw [pow_succ',pow_mul,pow_two] at he
    obtain ⟨m,hm,hs⟩ := ih he h
    exact ⟨m,hm,hs.trans ((Perm.support_mul_le g.val g.val).trans
      (union_subset (Finset.Subset.refl _) (Finset.Subset.refl _)))⟩

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

theorem two_power_weights (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    {n : ℕ} (hn : Fintype.card H = 2^n) :
    ∀ k : H, k*k ≠ 1 → classWeight U k = 0 := by
  intro x hx
  by_contra h
  let S := univ.filter fun g : H => g*g ≠ 1 ∧ classWeight U g ≠ 0
  have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx,h⟩⟩
  obtain ⟨u,hu',hmin⟩ := exists_min_image S (fun v => v.val.support.card) hs
  obtain ⟨hne,hz⟩ := (mem_filter.mp hu').2
  have hl (g : H) (hg : g*g ≠ 1) (hs' : g.val.support ⊆ u.val.support) :
      classWeight U g ≤ 0 := by
    obtain ⟨i,hi⟩ := long_vertex hg
    apply minimal_weight hc ha hd hi
    intro k hk hlt
    by_contra hk'
    have hmem : k ∈ S := mem_filter.mpr ⟨mem_univ _,active_noninvolution hc hi hk,hk'⟩
    exact hlt.not_ge ((card_le_card hs').trans (hmin k hmem))
  have hp : u ^ (2^n : ℕ) = 1 := by rw [← hn]; exact pow_card_eq_one
  have hne' : u ≠ 1 := by intro he; rw [he,one_mul] at hne; contradiction
  obtain ⟨m,hm,hm'⟩ := half_turn hp hne'
  have hm'' : (m*u).val.support ⊆ u.val.support :=
    (Perm.support_mul_le m.val u.val).trans (union_subset hm' (Finset.Subset.refl _))
  have ht := hl (m*u) (by rw [shift_square hc hm.1]; exact hne) hm''
  rw [shift_weight hu hc hm.1 (basic_negative hu hc ha hd hm)] at ht
  exact hz (le_antisymm (hl u hne (Finset.Subset.refl _)) (neg_nonpos.mp ht))

omit [Nonempty D] in
theorem symmetric_reduction (hc : ∀ x y : H, x*y = y*x)
    (hz : ∀ k : H, k*k ≠ 1 → classWeight U k = 0)
    (A : Matrix I I ℝ) (ha : ∀ i j, A i j = A j i) :
    polynomial (charReal U) A = ∑ g ∈ matchSet H univ, charReal U g * term A g.val := by
  let S := univ \ matchSet H univ
  have he (g : H) : g ∈ S ↔ g*g ≠ 1 := by simp [S,matchSet]
  have hs (g : H) (hg : g ∈ S) (k : H) (hk : sameStep g k) : k ∈ S := by
    obtain ⟨i,hi⟩ := long_vertex ((he g).mp hg)
    exact (he k).mpr (active_noninvolution hc hi
      (class_active hi (mem_filter.mpr ⟨mem_univ _,hk⟩)))
  have h := cancel_classes hc S hs (fun g hg => hz _ ((he g).mp hg)) ha
  rw [polynomial,← sum_sdiff (subset_univ (matchSet H univ)),h,zero_add]

theorem symmetric_abelian (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    {n : ℕ} (hn : Fintype.card H = 2^n) :
    let good := independentMatches U ∧ ∀ g : H, g*g ≠ 1 → classWeight U g = 0
    (characterDecrease (1/2) U ↔ good) ∧
      (classicalDecreasing (1/2) (charReal U) ↔ good) ∧
      (fidelityDecreasing (charReal U) ↔ good) := by
  have ha : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  let good := independentMatches U ∧ ∀ g : H, g*g ≠ 1 → classWeight U g = 0
  have he (hd : classicalDecreasing (1/2) (charReal U)) : good :=
    ⟨match_necessity hu hc ha hd,two_power_weights hu hc ha hd hn⟩
  have ht (h : good) : characterDecrease (1/2) U :=
    match_quantum hu hc h.1 ha (fun e => (e rfl).elim)
      (fun A hs => symmetric_reduction hc h.2 A (hs rfl))
  exact ⟨⟨fun h => he (classical_of_character h),ht⟩,⟨he,fun h => classical_of_character (ht h)⟩,
    ⟨fun h => he (classical_of_fidelity h),fun h => match_fidelity hu hc h.1
      (symmetric_reduction hc h.2)⟩⟩

end QuantumImmanantPetz
