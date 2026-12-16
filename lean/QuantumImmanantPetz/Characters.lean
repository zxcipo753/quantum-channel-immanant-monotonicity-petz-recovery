module

public import QuantumImmanantPetz.Petz

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The normalized character is the trace of a unitary representation
divided by its degree. The increase obstruction does not need irreducibility. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable {H : Subgroup (Perm I)} {G : Type} [Group G]

def character (U : G →* unitary (Matrix D D ℂ)) (g : G) : ℂ :=
  (U g).val.trace / (Fintype.card D : ℂ)

def statistic (c : H → ℂ) (A : Matrix I I ℝ) : ℂ :=
  ∑ g : H, c g * ((term A g.val : ℝ) : ℂ)

theorem statistic_re (c : H → ℂ) (A : Matrix I I ℝ) :
    (statistic c A).re = ∑ g : H, (c g).re * term A g.val := by
  simp only [statistic, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem statistic_im (c : H → ℂ) (A : Matrix I I ℝ) :
    (statistic c A).im = ∑ g : H, (c g).im * term A g.val := by
  simp only [statistic, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add]

theorem character_one [Nonempty D] (U : G →* unitary (Matrix D D ℂ)) : character U 1 = 1 := by
  have h : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [character, map_one]
  change (1 : Matrix D D ℂ).trace / _ = _
  rw [Matrix.trace_one, div_self h]

theorem character_inv (U : G →* unitary (Matrix D D ℂ)) (g : G) :
    character U g⁻¹ = star (character U g) := by
  rw [character, character, map_inv]
  change (U g).valᴴ.trace / _ = _
  rw [Matrix.trace_conjTranspose, star_div₀, star_natCast]

omit [DecidableEq I] in
theorem inverse_term {A : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) (g : Perm I) :
    term A g⁻¹ = term A g := by
  rw [term, term, ← Equiv.prod_comp g (fun i => A i (g⁻¹ i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Perm.inv_def, symm_apply_apply, ha]

theorem symmetric_reality (U : H →* unitary (Matrix D D ℂ))
    {A : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) : (statistic (character U) A).im = 0 := by
  rw [statistic_im]
  let f := fun g : H => (character U g).im * term A g.val
  have e : ∑ g : H, f g = -(∑ g : H, f g) := by
    calc
      _ = ∑ g : H, f g⁻¹ := (Equiv.sum_comp (Equiv.inv H) f).symm
      _ = _ := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun g _ => ?_
        change (character U g⁻¹).im * term A (g.val)⁻¹ = -((character U g).im * term A g.val)
        rw [character_inv, Complex.star_def, Complex.conj_im, inverse_term ha, neg_mul]
  change ∑ g, f g = 0
  linarith only [e]

theorem trace_defect (U : unitary (Matrix D D ℂ)) :
    ((U.val-1)ᴴ * (U.val-1)).trace.re =
      2*((Fintype.card D : ℝ) - U.val.trace.re) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, show U.valᴴ * U.val = 1 from U.property.1, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_one]
  simp only [Complex.sub_re, Complex.natCast_re, Complex.star_def, Complex.conj_re]
  ring

theorem trace_defect_nonneg (U : unitary (Matrix D D ℂ)) :
    0 ≤ ((U.val-1)ᴴ * (U.val-1)).trace.re := by
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (U.val-1)).trace_nonneg).1

theorem trace_maximal (U : unitary (Matrix D D ℂ)) (h : (Fintype.card D : ℝ) ≤ U.val.trace.re) :
    U = 1 := by
  have hz : ((U.val-1)ᴴ * (U.val-1)).trace.re = 0 := by
    linarith only [trace_defect U, trace_defect_nonneg U, h]
  apply Subtype.ext
  change U.val = 1
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact hz
  · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
        (U.val-1)).trace_nonneg).2.symm

theorem character_re [Nonempty D] (U : G →* unitary (Matrix D D ℂ)) (g : G) :
    (character U g).re = (U g).val.trace.re / Fintype.card D := by
  rw [character, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

theorem character_le_one [Nonempty D] (U : G →* unitary (Matrix D D ℂ)) (g : G) :
    (character U g).re ≤ 1 := by
  rw [character_re, div_le_one (by positivity : (0:ℝ) < Fintype.card D)]
  linarith only [trace_defect (U g), trace_defect_nonneg (U g)]

theorem character_maximal [Nonempty D] (U : G →* unitary (Matrix D D ℂ)) (g : G)
    (h : 1 ≤ (character U g).re) : U g = 1 := by
  rw [character_re, le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card D), one_mul] at h
  exact trace_maximal _ h

def irreducible (U : G →* unitary (Matrix D D ℂ)) : Prop :=
  ∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

def fixedSpace (U : G →* unitary (Matrix D D ℂ)) : Submodule ℂ (D → ℂ) where
  carrier := {v | ∀ g, (U g).val *ᵥ v = v}
  add_mem' := by
    intro v w hv hw g
    rw [Matrix.mulVec_add, hv g, hw g]
  zero_mem' := fun _ => Matrix.mulVec_zero _
  smul_mem' := by
    intro r v hv g
    rw [Matrix.mulVec_smul, hv g]

theorem character_sum_zero [Fintype G] (U : G →* unitary (Matrix D D ℂ))
    (hir : irreducible U) (hn : ¬∀ g, U g = 1) : ∑ g : G, character U g = 0 := by
  have hb : fixedSpace U = ⊥ := by
    refine (hir (fixedSpace U) ?_).resolve_right ?_
    · intro g v hv
      have h : (U g).val *ᵥ v = v := hv g
      rw [h]
      exact hv
    · intro he
      apply hn
      intro g
      apply Subtype.ext
      change (U g).val = 1
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      have h : v ∈ fixedSpace U := by rw [he]; exact Submodule.mem_top
      rw [Matrix.one_mulVec]
      exact h g
  let S := ∑ g : G, (U g).val
  have hs (u : G) : (U u).val * S = S := by
    unfold S
    rw [Matrix.mul_sum]
    calc
      _ = ∑ g : G, (U (u*g)).val := sum_congr rfl fun g _ => by rw [map_mul]; rfl
      _ = _ := (Group.mulLeft_bijective u).sum_comp (fun g => (U g).val)
  have hz : S = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have h : S *ᵥ v ∈ fixedSpace U := by
      intro g
      rw [Matrix.mulVec_mulVec, hs]
    rw [hb, Submodule.mem_bot] at h
    rw [h, Matrix.zero_mulVec]
  unfold character
  rw [← sum_div, ← Matrix.trace_sum]
  change S.trace / (Fintype.card D : ℂ) = 0
  rw [hz, Matrix.trace_zero, zero_div]

theorem statistic_atom [Nonempty D] (U : H →* unitary (Matrix D D ℂ)) :
    statistic (character U) (Matrix.of atom) = 1 := by
  rw [statistic, sum_eq_single_of_mem 1 (mem_univ _)]
  · have h : ∀ i : I, (Matrix.of atom) i i = 1 := fun i => ite_eq_left rfl
    change character U 1 * ((term (Matrix.of atom) 1 : ℝ) : ℂ) = 1
    rw [term_id h, character_one, Complex.ofReal_one, one_mul]
  intro g _ h
  have ne : ∃ i, i ≠ g.val i := by
    by_contra! e
    exact h (Subtype.ext (Equiv.ext fun i => (e i).symm))
  obtain ⟨i, hi⟩ := ne
  have he : term (Matrix.of atom) g.val = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [he, Complex.ofReal_zero, mul_zero]

theorem statistic_ones (U : H →* unitary (Matrix D D ℂ)) (hir : irreducible U)
    (hn : ¬∀ g, U g = 1) : statistic (character U) (Matrix.of fun _ _ => 1) = 0 := by
  simp only [statistic, term, Matrix.of_apply, prod_const_one, Complex.ofReal_one, mul_one]
  exact character_sum_zero U hir hn

theorem coefficient_decrease (c : H → ℂ) (hc : ∀ g : H, g ≠ 1 → (c g).re ≤ 0)
    {A B : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j) (hm : ∀ i j, A i j ≤ B i j)
    (hd : ∀ i, A i i = B i i) :
    (statistic c B).re ≤ (statistic c A).re := by
  rw [statistic_re, statistic_re]
  refine sum_le_sum fun g _ => ?_
  by_cases e : g = 1
  · subst g
    exact le_of_eq (congrArg ((c 1).re * ·) (prod_congr rfl fun i _ => (hd i).symm))
  exact mul_le_mul_of_nonpos_left (term_mono ha hm g.val) (hc g e)

theorem trivial_statistic [Nonempty D] {U : H →* unitary (Matrix D D ℂ)}
    (hu : ∀ g, U g = 1) (A : Matrix I I ℝ) :
    statistic (character U) A = (subper H A : ℂ) := by
  have he (g : H) : character U g = 1 := by
    calc
      _ = character U 1 := by rw [character, character, hu g, hu 1]
      _ = _ := character_one U
  rw [statistic, subper, Complex.ofReal_sum]
  exact sum_congr rfl fun g _ => by rw [he, one_mul]

end QuantumImmanantPetz
