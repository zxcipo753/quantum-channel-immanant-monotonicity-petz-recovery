module

public import QuantumImmanantPetz.Reciprocal

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! The strict positive-vector certificate and the usual complex spectral
radius describe exactly the same interior, also for reducible matrices.
In one direction change the norm by diagonal similarity. In the other,
truncate the geometric series once the maximum row sum drops below one. -/

open scoped Matrix.Norms.Operator NNReal ENNReal
open Filter

variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℝ}

theorem radius_of_vector (hb : ∀ i j, 0 ≤ B i j) {v : I → ℝ} (hv : inside B v) :
    spectralRadius ℂ (B.map Complex.ofRealHom) < 1 := by
  let M := B.map Complex.ofRealHom
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  let E := Matrix.diagonal (fun i => ((v i : ℂ))⁻¹)
  have hid : D*E = 1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : I) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.1 i).ne'
    simp only [mul_inv_cancel₀ (h _),Matrix.diagonal_one]
  have he : spectralRadius ℂ M = spectralRadius ℂ (E*(M*D)) := by
    unfold spectralRadius
    rw [quasispectrum.mul_comm E (M*D),Matrix.mul_assoc,hid,Matrix.mul_one]
  change spectralRadius ℂ M < 1
  rw [he]
  refine (spectralRadius_le_nnnorm (𝕜 := ℂ) _).trans_lt (ENNReal.coe_lt_one_iff.mpr ?_)
  rw [Matrix.linfty_opNNNorm_def]
  apply (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
  intro i _
  have hr (j : I) : ‖(E*(M*D)) i j‖ = (v i)⁻¹ * (B i j * v j) := by
    unfold E M D
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply]
    change ‖(v i : ℂ)⁻¹ * ((B i j : ℂ) * (v j : ℂ))‖ = _
    rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (hv.1 i).le,Real.norm_of_nonneg (hb i j),Real.norm_of_nonneg (hv.1 j).le]
  change ((∑ j, ‖(E*(M*D)) i j‖₊ : ℝ≥0) : ℝ) < 1
  simp only [NNReal.coe_sum,coe_nnnorm,hr,← mul_sum]
  exact (inv_mul_lt_iff₀ (hv.1 i)).mpr (by rw [mul_one]; exact hv.2 i)

theorem small_row_power (hb : ∀ i j, 0 ≤ B i j)
    (h : spectralRadius ℂ (B.map Complex.ofRealHom) < 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∑ j, (B^n) i j < 1 := by
  let M := B.map Complex.ofRealHom
  obtain ⟨n,hn,hp⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M).eventually
      (gt_mem_nhds h))).exists
  have hl : ‖M^n‖ < 1 := by
    by_contra! hh
    exact (ENNReal.ofReal_lt_one.mp hp).not_ge (Real.one_le_rpow hh (by positivity))
  have he : M^n = (B^n).map Complex.ofRealHom := (Matrix.map_pow _ _ _).symm
  refine ⟨n,hn,fun i => ?_⟩
  have hi : (∑ j, ‖(M^n) i j‖₊) ≤ ‖M^n‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun k => ∑ j, ‖(M^n) k j‖₊) (mem_univ i)
  have e (j : I) : ‖(M^n) i j‖ = (B^n) i j := by
    rw [he,Matrix.map_apply]
    change ‖((B^n) i j : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (Matrix.pow_apply_nonneg hb n i j)]
  have ht : ((∑ j, ‖(M^n) i j‖₊ : ℝ≥0) : ℝ) ≤ ‖M^n‖ := hi
  simp only [NNReal.coe_sum,coe_nnnorm,e] at ht
  exact ht.trans_lt hl

theorem vector_of_radius (hb : ∀ i j, 0 ≤ B i j)
    (h : spectralRadius ℂ (B.map Complex.ofRealHom) < 1) : ∃ v, inside B v := by
  obtain ⟨n,hn,hs⟩ := small_row_power hb h
  let S := ∑ k ∈ range n, B^k
  let v := S *ᵥ (fun _ => (1:ℝ))
  have he (i : I) : v i - (∑ j, B i j * v j) = 1 - ∑ j, (B^n) i j := by
    have hm : (1-B) *ᵥ v = (1-B^n) *ᵥ (fun _ => (1:ℝ)) := by
      unfold v S
      rw [Matrix.mulVec_mulVec,mul_neg_geom_sum]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec] at hm
    have ht := congrFun hm i
    simpa only [Pi.sub_apply,Matrix.mulVec,dotProduct,mul_one] using ht
  have hv (i : I) : ∑ j, B i j * v j < v i := by
    rw [← sub_pos,he]
    exact sub_pos.mpr (hs i)
  refine ⟨v,fun i => ?_,hv⟩
  have hh (j : I) : 0 ≤ S i j := by
    unfold S
    rw [Matrix.sum_apply]
    exact sum_nonneg fun k _ => Matrix.pow_apply_nonneg hb k i j
  have hd : 1 ≤ S i i := by
    unfold S
    rw [Matrix.sum_apply]
    have he' := single_le_sum (f := fun k : ℕ => (B^k) i i)
      (fun k _ => Matrix.pow_apply_nonneg hb k i i) (mem_range.mpr hn)
    rwa [pow_zero,Matrix.one_apply_eq] at he'
  change 0 < ∑ j, S i j * 1
  simp only [mul_one]
  exact zero_lt_one.trans_le (hd.trans (single_le_sum (fun j _ => hh j) (mem_univ i)))

theorem radius_criterion (hb : ∀ i j, 0 ≤ B i j) :
    spectralRadius ℂ (B.map Complex.ofRealHom) < 1 ↔ ∃ v, inside B v :=
  ⟨vector_of_radius hb,fun ⟨_,hv⟩ => radius_of_vector hb hv⟩

end QuantumImmanantPetz
