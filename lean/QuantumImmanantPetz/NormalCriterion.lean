module

public import QuantumImmanantPetz.NormalAverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

theorem sign_degree_criterion (hir : irreducible U) (hn : ¬∀ g, U g = 1) :
    (∀ g, g ≠ 1 → charReal U g ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧
      (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
        (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2) := by
  constructor
  · intro hs
    obtain ⟨N,hN,hmem⟩ := support_subgroup hir hs
    obtain ⟨m,hm,hq,hval⟩ := flat_support hir hn hs
    have he (g : G) : charReal U g = (if g = 1 then 1-m else 0) + m * indicatorN N g := by
      by_cases h : g = 1
      · subst g
        rw [charReal_one,ite_eq_left rfl,indicatorN,ite_eq_left N.one_mem]
        ring
      rw [ite_eq_right h,zero_add,indicatorN]
      by_cases hg : g ∈ N
      · rw [ite_eq_left hg,mul_one]
        exact (hval g h).resolve_left ((hmem g).mp hg)
      · rw [ite_eq_right hg,mul_zero]
        exact not_ne_iff.mp (mt (hmem g).mpr hg)
    have hsum := charReal_sum hir hn
    simp_rw [he] at hsum
    rw [sum_add_distrib,← mul_sum,indicatorN_sum,sum_ite_eq',ite_eq_left (mem_univ _)] at hsum
    refine ⟨N,hN,?_,?_⟩
    · by_contra h
      push Not at h
      have eq : (∑ g, charReal U g) = charReal U 1 := by
        apply sum_eq_single_of_mem 1 (mem_univ _)
        intro g _ hg
        by_contra hne
        have hu := h g ((hmem g).mpr hne)
        have e : charReal U g = charReal U 1 := by rw [charReal,charReal,character,character,hu,map_one]
        rw [charReal_one] at e
        exact one_pos.not_ge (e ▸ hs g hg)
      rw [charReal_sum hir hn,charReal_one] at eq
      exact zero_ne_one eq
    · have e := degree_identity hir
      rw [hq] at e
      rw [← e, mul_right_comm]
      exact congrArg (· * (realMultiplicity U * (Fintype.card D : ℝ)^2))
        (by linarith only [hsum])
  · rintro ⟨N,hN,hu,hd⟩ g hg
    have e := normal_vector_of_degree hir hN hu hd g
    apply le_of_mul_le_mul_left _ (normal_card_pos hu)
    rw [e,mul_zero,normalVector,ite_eq_right hg,indicatorN]
    split <;> norm_num

theorem normal_character_value (hir : irreducible U) {N : Subgroup G} (hN : N.Normal)
    (hu : ∃ g ∈ N, U g ≠ 1) (hd : (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2)) (g : G) :
    charReal U g = if g = 1 then 1 else if g ∈ N then -1 / ((Fintype.card N : ℝ)-1) else 0 := by
  by_cases e : g = 1
  · rw [e,ite_eq_left rfl,charReal_one]
  have he := normal_vector_of_degree hir hN hu hd g
  rw [normalVector,ite_eq_right e,indicatorN] at he
  rw [ite_eq_right e]
  by_cases hg : g ∈ N
  · rw [ite_eq_left hg,zero_sub] at he
    rw [ite_eq_left hg,eq_div_iff (normal_card_pos hu).ne',mul_comm]
    exact he
  · rw [ite_eq_right hg,sub_zero] at he
    rw [ite_eq_right hg]
    exact (mul_eq_zero.mp he).resolve_left (normal_card_pos hu).ne'

end QuantumImmanantPetz
