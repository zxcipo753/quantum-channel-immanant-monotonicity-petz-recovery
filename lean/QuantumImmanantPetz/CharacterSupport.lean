module

public import QuantumImmanantPetz.CentralAverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

theorem char_support_closed (hir : irreducible U) (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0)
    {x y : G} (hx : charReal U x ≠ 0) (hy : charReal U y ≠ 0) : charReal U (x*y) ≠ 0 := by
  intro h
  have e := charReal_autocorrelation hir (x*y)
  rw [h, mul_zero] at e
  have hp (g : G) : 0 ≤ charReal U g * charReal U (g*(x*y)) := by
    by_cases h₁ : g = 1
    · rw [h₁,one_mul,h,mul_zero]
    by_cases h₂ : g*(x*y) = 1
    · have hg : g = (x*y)⁻¹ := eq_inv_of_mul_eq_one_left h₂
      rw [hg,charReal_inv,h,zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (hs g h₁) (hs _ h₂)
  have hz := (sum_eq_zero_iff_of_nonneg (fun g _ => hp g)).mp e x⁻¹ (mem_univ _)
  rw [charReal_inv, inv_mul_cancel_left] at hz
  exact mul_ne_zero hx hy hz

theorem support_subgroup (hir : irreducible U) (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ g, g ∈ N ↔ charReal U g ≠ 0 := by
  let N : Subgroup G :=
    { carrier := {g | charReal U g ≠ 0}
      one_mem' := by rw [Set.mem_ofPred_eq,charReal_one]; exact one_ne_zero
      mul_mem' := fun hx hy => char_support_closed hir hs hx hy
      inv_mem' := fun {x} hx => by
        change charReal U x⁻¹ ≠ 0
        rw [charReal_inv]
        exact hx }
  refine ⟨N, ⟨?_⟩, fun _ => Iff.rfl⟩
  intro x hx g
  change charReal U (g*x*g⁻¹) ≠ 0
  rw [charReal, character_cycle U (g*x), inv_mul_cancel_left]
  exact hx

theorem flat_support (hir : irreducible U) (hn : ¬∀ g, U g = 1)
    (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) :
    ∃ m : ℝ, m < 0 ∧ (∑ g, charReal U g ^ 2) = 1 - m ∧
      ∀ g, g ≠ 1 → charReal U g = 0 ∨ charReal U g = m := by
  let f := charReal U
  let S := univ.filter fun g => g ≠ 1 ∧ f g ≠ 0
  have he : f 1 = 1 := charReal_one U
  have hf : ∑ g, f g = 0 := charReal_sum hir hn
  have hne : S.Nonempty := by
    by_contra h
    have e : ∑ g, f g = f 1 := by
      apply sum_eq_single_of_mem 1 (mem_univ _)
      intro g _ hg
      by_contra hz
      exact h ⟨g, mem_filter.mpr ⟨mem_univ _,hg,hz⟩⟩
    exact zero_ne_one (hf.symm.trans (e.trans he))
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image f hne
  obtain ⟨hz₁,hz₂⟩ := (mem_filter.mp hz).2
  let m := f z
  have hm : m < 0 := (hs z hz₁).lt_of_ne hz₂
  have hle (g : G) (hg : g ≠ 1) (hf' : f g ≠ 0) : f g ≤ m :=
    hmax g (mem_filter.mpr ⟨mem_univ _,hg,hf'⟩)
  let u := fun g : G => m*f g + if g = 1 then 1-m else 0
  have hu (g : G) : u g ≤ f g ^ 2 := by
    unfold u
    by_cases e : g = 1
    · rw [e,he,ite_eq_left rfl]
      linarith
    rw [ite_eq_right e,add_zero,pow_two]
    by_cases k : f g = 0
    · rw [k,mul_zero,mul_zero]
    exact mul_le_mul_of_nonpos_right (hle g e k) (hs g e)
  have hu' : ∑ g, u g = 1-m := by
    unfold u
    rw [sum_add_distrib, ← mul_sum, hf, mul_zero, zero_add]
    simp
  let v := fun g : G => m*f g + if g = z⁻¹ then m-m^2 else 0
  have hv (g : G) : v g ≤ f g * f (g*z) := by
    unfold v
    by_cases e : g = z⁻¹
    · rw [ite_eq_left e,e,inv_mul_cancel,he,show f z⁻¹ = m from charReal_inv U z]
      linarith
    rw [ite_eq_right e,add_zero]
    by_cases hg : f g = 0
    · rw [hg,zero_mul,mul_zero]
    by_cases h₁ : g = 1
    · rw [h₁,one_mul,he,mul_one,one_mul]
    have hgz := hle (g*z) (fun e' => e (eq_inv_of_mul_eq_one_left e'))
      (char_support_closed hir hs hg hz₂)
    rw [mul_comm m]
    exact mul_le_mul_of_nonpos_left hgz (hs g h₁)
  have hv' : ∑ g, v g = m-m^2 := by
    unfold v
    rw [sum_add_distrib, ← mul_sum, hf, mul_zero, zero_add]
    simp
  have hh : (∑ g, f g ^ 2) = 1-m := by
    refine le_antisymm ?_ (hu'.symm.le.trans (sum_le_sum fun g _ => hu g))
    have e : m-m^2 ≤ (∑ g, f g ^ 2)*m :=
      hv'.symm.le.trans ((sum_le_sum fun g _ => hv g).trans_eq (charReal_autocorrelation hir z))
    by_contra! h
    linarith only [e,mul_lt_mul_of_neg_right h hm]
  refine ⟨m,hm,hh,fun g hg => ?_⟩
  have e := (sum_eq_sum_iff_of_le (fun k _ => hu k)).mp (hu'.trans hh.symm) g (mem_univ _)
  unfold u at e
  rw [ite_eq_right hg,add_zero,pow_two] at e
  by_cases hz' : f g = 0
  · exact Or.inl hz'
  · exact Or.inr (mul_right_cancel₀ hz' e).symm

end QuantumImmanantPetz
