module

public import QuantumImmanantPetz.NormalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Mixed central averages distinguish a normalized irreducible
character from all characters other than its complex conjugate. -/

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

theorem character_translate (hu : irreducible U) (f : G → ℂ)
    (hf : ∀ g k, f (g*k) = f (k*g)) (k : G) :
    ∑ g, f g * character U (g*k) = (∑ g, f g * character U g) * character U k := by
  obtain ⟨z,hz⟩ := scalar_commutant hu (central_commutes U f hf)
  have he (a : G) : ∑ g, f g * character U (g*a) = z * character U a := by
    have e := congrArg (fun M : Matrix D D ℂ => (M * (U a).val).trace / (Fintype.card D : ℂ)) hz
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, sum_mul] at e
    unfold character
    simp only [map_mul, Submonoid.coe_mul, div_eq_mul_inv]
    simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_assoc] using e
  have h₁ : (∑ g, f g * character U g) = z := by
    simpa only [mul_one,character_one] using he 1
  rw [h₁,he]

omit [Fintype G] in
theorem character_at_kernel {g : G} (hg : U g = 1) : charReal U g = 1 := by
  rw [← charReal_one U]
  unfold charReal character
  rw [hg,map_one]

theorem least_normal (hu : irreducible U) (hn : ¬∀ g, U g = 1)
    (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) :
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ charReal U g ≠ 0) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K := by
  obtain ⟨N,hN,hm⟩ := support_subgroup hu hs
  have he : ∃ g ∈ N, g ≠ 1 := by
    by_contra h
    have e : ∑ g, charReal U g = charReal U 1 := by
      refine sum_eq_single_of_mem 1 (mem_univ _) fun g _ hg => ?_
      by_contra hz
      exact h ⟨g,(hm g).mpr hz,hg⟩
    rw [charReal_sum hu hn,charReal_one] at e
    exact zero_ne_one e
  refine ⟨N,hN,he,hm,?_⟩
  rintro K hK ⟨k,hk,hk'⟩
  have hk₀ : U k ≠ 1 := fun h => one_pos.not_ge ((character_at_kernel h).symm.trans_le (hs k hk'))
  have hl (g : G) : charReal U g ≤ charReal U g * indicatorN K g := by
    unfold indicatorN
    by_cases h : g ∈ K
    · rw [ite_eq_left h,mul_one]
    · rw [ite_eq_right h,mul_zero]
      exact hs g (fun e => h (e.symm ▸ K.one_mem))
  have e := (sum_eq_sum_iff_of_le (fun g _ => hl g)).mp
    ((charReal_sum hu hn).trans (normal_mean_zero hu hK ⟨k,hk,hk₀⟩).symm)
  intro g hg
  by_contra h
  have eq := e g (mem_univ g)
  rw [indicatorN,ite_eq_right h,mul_zero] at eq
  exact (hm g).mp hg eq

variable {D' : Type} [Fintype D'] [DecidableEq D'] [Nonempty D']
    {V : G →* unitary (Matrix D' D' ℂ)}

theorem character_pair (hu : irreducible U) (hv : irreducible V)
    (he : (∑ g, character U g * character V g) ≠ 0) :
    ∀ k, character V k = star (character U k) := by
  intro k
  rw [← character_inv]
  apply mul_left_cancel₀ he
  rw [← character_translate hv _ (character_cycle U) k]
  calc
    _ = ∑ g, character V g * character U (g*k⁻¹) := by
      rw [← (Group.mulRight_bijective k).sum_comp (fun g => character V g * character U (g*k⁻¹))]
      exact sum_congr rfl fun g _ => by rw [mul_inv_cancel_right,mul_comm]
    _ = _ := by
      rw [character_translate hu _ (character_cycle V)]
      exact congrArg (· * character U k⁻¹) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem character_dual_pair (hu : irreducible U) (hv : irreducible V)
    (he : (∑ g, character U g⁻¹ * character V g) ≠ 0) :
    ∀ k, character V k = character U k := by
  have hc (g k : G) : character U (g*k)⁻¹ = character U (k*g)⁻¹ := by
    rw [character_inv,character_inv,character_cycle U]
  have hc' (g k : G) : character V (g*k)⁻¹ = character V (k*g)⁻¹ := by
    rw [character_inv,character_inv,character_cycle V]
  have h (k : G) : ∑ g, character U g⁻¹ * character V (g*k) =
      ∑ g, character V g⁻¹ * character U (g*k) := by
    rw [← Equiv.sum_comp (Equiv.inv G) (fun g => character V g⁻¹ * character U (g*k))]
    rw [← (Group.mulRight_bijective k).sum_comp (fun g =>
      character V ((Equiv.inv G) g)⁻¹ * character U ((Equiv.inv G) g*k))]
    refine sum_congr rfl fun g _ => ?_
    simp only [Equiv.inv_apply,inv_inv,mul_inv_rev]
    rw [character_cycle U (k⁻¹*g⁻¹),mul_inv_cancel_left,mul_comm]
  intro k
  have h₀ : ∑ g, character U g⁻¹ * character V g = ∑ g, character V g⁻¹ * character U g := by
    simpa only [mul_one] using h 1
  have e := h k
  rw [character_translate hv (fun g => character U g⁻¹) hc,
    character_translate hu (fun g => character V g⁻¹) hc',← h₀] at e
  exact mul_left_cancel₀ he e

theorem character_alternatives (hu : irreducible U) (hv : irreducible V)
    (he : (∑ g, charReal U g * charReal V g) ≠ 0) :
    (∀ g, character V g = character U g) ∨ (∀ g, character V g = star (character U g)) := by
  by_cases h : (∑ g, character U g * character V g) = 0
  · left
    apply character_dual_pair hu hv
    intro h'
    have e : 2 * (∑ g, charReal U g * charReal V g) = 0 := by
      have t := congrArg Complex.re (congrArg₂ (· + ·) h h')
      rw [Complex.add_re,Complex.re_sum,Complex.re_sum, ← sum_add_distrib,add_zero,Complex.zero_re] at t
      rw [mul_sum, ← t]
      refine sum_congr rfl fun g _ => ?_
      rw [character_inv, Complex.star_def, Complex.mul_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      unfold charReal
      ring
    exact he ((mul_eq_zero.mp e).resolve_left (by norm_num))
  · exact Or.inr (character_pair hu hv h)

theorem exceptional_characters (hu : irreducible U) (hv : irreducible V)
    {N : Subgroup G} (hN : N.Normal) (hn : ∃ g ∈ N, U g ≠ 1)
    (hd : (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2)) :
    (∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, character V g = character U g) ∨ (∀ g, character V g = star (character U g)) := by
  constructor
  · intro h
    apply character_alternatives hu hv
    intro he
    have e : (∑ g, charReal V g * normalVector N g) = 0 := by
      rw [← mul_zero ((Fintype.card N : ℝ) - 1), ← he, mul_sum]
      exact sum_congr rfl fun g _ => by rw [← normal_vector_of_degree hu hN hn hd]; ring
    rw [normal_vector_inner hv hN h] at e
    have ht := normal_card_pos hn
    linarith
  · intro h
    obtain ⟨g,hg,hg'⟩ := hn
    refine ⟨g,hg,fun e => hg' (character_maximal U g ?_)⟩
    have he := character_at_kernel e
    unfold charReal at he
    rcases h with h|h
    · rw [h] at he
      exact he.ge
    · rw [h,Complex.star_def,Complex.conj_re] at he
      exact he.ge

end QuantumImmanantPetz
