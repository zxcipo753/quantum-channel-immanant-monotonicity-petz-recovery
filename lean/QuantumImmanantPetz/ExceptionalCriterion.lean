module

public import QuantumImmanantPetz.RegularCharacters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

def exceptionalOnly (U : G →* unitary (Matrix D D ℂ)) (N : Subgroup G) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    irreducible V → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, character V g = character U g) ∨ (∀ g, character V g = star (character U g)))

theorem normal_vector_kernel {N : Subgroup G} (hu : ¬∃ g ∈ N, U g ≠ 1) :
    ∑ g, charReal U g * normalVector N g = 0 := by
  have he (g : G) : charReal U g * indicatorN N g = indicatorN N g := by
    by_cases h : g ∈ N
    · rw [character_at_kernel (not_ne_iff.mp (fun h' => hu ⟨g,h,h'⟩) : U g = 1),one_mul]
    · rw [indicatorN,ite_eq_right h,mul_zero]
  simp only [normalVector,mul_sub,sum_sub_distrib,he,indicatorN_sum,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),charReal_one,one_mul,sub_self]

theorem exceptional_criterion (hu : irreducible U) (hn : ¬∀ g, U g = 1) :
    (∀ g, g ≠ 1 → charReal U g ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧ exceptionalOnly U N := by
  constructor
  · intro hs
    obtain ⟨N,hN,hm,hd⟩ := (sign_degree_criterion hu hn).mp hs
    refine ⟨N,hN,?_,fun _ _ _ _ _ hv => exceptional_characters hu hv hN hm hd⟩
    obtain ⟨g,hg,hg'⟩ := hm
    exact ⟨g,hg,fun e => hg' (by rw [e,map_one])⟩
  rintro ⟨N,hN,_,he⟩
  let q := ∑ k, charReal U k * charReal U k
  let n := (Fintype.card N : ℝ)
  let f := fun g => q * normalVector N g - n * charReal U g
  have hc (g k : G) : f (g*k) = f (k*g) := by
    have h : g*k = 1 ↔ k*g = 1 := by
      rw [mul_eq_one_iff_eq_inv,mul_eq_one_iff_eq_inv']
    unfold f normalVector indicatorN charReal
    rw [h,hN.mem_comm_iff,character_cycle U g k]
  have hi (g : G) : f g⁻¹ = f g := by
    unfold f normalVector indicatorN
    rw [inv_eq_one,N.inv_mem_iff,charReal_inv]
  have hf : ∀ g, f g = 0 := by
    apply central_separation f hc hi
    intro J _ _ _ V hv
    have hh : (∑ g, f g * charReal V g) =
        q * (∑ g, charReal V g * normalVector N g) -
          n * (∑ g, charReal U g * charReal V g) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun g _ => by unfold f; ring
    rw [hh]
    by_cases h : ∃ g ∈ N, V g ≠ 1
    · have e : charReal V = charReal U := by
        funext g
        unfold charReal
        rcases (he J V hv).mp h with h'|h'
        · rw [h']
        · rw [h',Complex.star_def,Complex.conj_re]
      rw [normal_vector_inner hv hN h,e]
      exact sub_eq_zero.mpr (mul_comm q n)
    · have e : (∑ g, charReal U g * charReal V g) = 0 := by
        by_contra h'
        exact h ((he J V hv).mpr (character_alternatives hu hv h'))
      rw [normal_vector_kernel h,e,mul_zero,mul_zero,sub_self]
  intro g hg
  have hq : 0 ≤ q := sum_nonneg fun _ _ => mul_self_nonneg _
  have hs : normalVector N g ≤ 0 := by
    rw [normalVector,ite_eq_right hg,indicatorN]
    split <;> norm_num
  apply le_of_mul_le_mul_left _ (by unfold n; positivity : 0 < n)
  rw [mul_zero,← sub_eq_zero.mp (hf g)]
  exact mul_nonpos_of_nonneg_of_nonpos hq hs

end QuantumImmanantPetz
