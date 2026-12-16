module

public import QuantumImmanantPetz.GaussianDensity

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The transform on the common interior. Moving the diagonal
weights through a rectangular factor is justified at the level of
both positivity and determinant. -/

open MeasureTheory
open scoped Real

variable {I : Type} [Fintype I] [DecidableEq I]
    {u : Matrix I I ℂ} {A : Matrix I I ℝ} {b : ℝ} {z : I → ℝ}

def intensity (H : Matrix I I ℂ) (x : I → ℂ) (i : I) := ‖(root H *ᵥ x) i‖^2

def intensityTransform (b : ℝ) (z : I → ℝ) (H : Matrix I I ℂ) :=
  ∫ x : I → ℂ, complexGaussian x * Real.exp (b * ∑ i, z i * intensity H x i)

theorem reverse_precision (T : Matrix I I ℂ) (hb : b = 1 ∨ b = -1)
    (hp : (1-(b:ℂ) • (T*Tᴴ)).PosDef) :
    (1-(b:ℂ) • (Tᴴ*T)).PosDef ∧
      (1-(b:ℂ) • (Tᴴ*T)).det = (1-(b:ℂ) • (T*Tᴴ)).det := by
  have e : (1-(b:ℂ) • (Tᴴ*T)).det = (1-(b:ℂ) • (T*Tᴴ)).det := by
    rw [← Matrix.smul_mul,Matrix.det_one_sub_mul_comm,Matrix.mul_smul]
  refine ⟨?_,e⟩
  have h : (1-(b:ℂ) • (Tᴴ*T)).PosSemidef := by
    rcases hb with rfl|rfl
    · rw [Complex.ofReal_one,one_smul] at hp ⊢
      have h₁ := Matrix.posSemidef_conjTranspose_mul_self (1-Tᴴ*T)
      rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at h₁
      have he : 1-Tᴴ*T = (1-Tᴴ*T)*(1-Tᴴ*T) + Tᴴ*(1-T*Tᴴ)*T := by
        noncomm_ring
      rw [he]
      exact h₁.add (hp.posSemidef.conjTranspose_mul_mul_same T)
    · rw [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,sub_neg_eq_add]
      exact Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self T)
  apply h.posDef_iff_det_ne_zero.mpr
  rw [e]
  intro hz
  have h₁ := precision_positive hp
  rw [hz,Complex.zero_re] at h₁
  exact lt_irrefl _ h₁

theorem intensity_exponent {H : Matrix I I ℂ} (hz : ∀ i, 0 ≤ z i) (x : I → ℂ) (b : ℝ) :
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ));
    let T := D * root H;
    -(star x ⬝ᵥ ((1-(b:ℂ) • (Tᴴ*T)) *ᵥ x)).re =
      -radialMass x + b * ∑ i, z i * intensity H x i := by
  intro D T
  have he : (star x ⬝ᵥ ((Tᴴ*T) *ᵥ x)).re = radialMass (T *ᵥ x) := by
    rw [← radial_dot,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  have hv : radialMass (T *ᵥ x) = ∑ i, z i * intensity H x i := by
    unfold T D radialMass
    rw [← Matrix.mulVec_mulVec]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg
      (Real.sqrt_nonneg _),Real.sq_sqrt (hz i)]
    rfl
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,radial_dot,he,hv]
  ring

theorem gaussian_expectation (hc : (covariance u A).PosSemidef) (hz : ∀ i, 0 ≤ z i)
    (hb : b = 1 ∨ b = -1) (hp : (gaussianTest b z u A).PosDef) :
    intensityTransform b z (covariance u A) = (gaussianTest b z u A).det.re⁻¹ := by
  let H := covariance u A
  let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
  let T := D * root H
  let P := 1-(b:ℂ) • (Tᴴ*T)
  have hd : Dᴴ = D := by
    have e : star (fun i => (Real.sqrt (z i) : ℂ)) = fun i => (Real.sqrt (z i) : ℂ) := by
      funext i
      simp
    unfold D
    rw [Matrix.diagonal_conjTranspose,e]
  have h : H.PosSemidef := hc
  have he : 1-(b:ℂ) • (T*Tᴴ) = gaussianTest b z u A := by
    unfold T
    rw [Matrix.conjTranspose_mul,hd,root_star h,← Matrix.mul_assoc,
      Matrix.mul_assoc D (root H),root_sq h]
    rfl
  obtain ⟨h₁,h₂⟩ := reverse_precision T hb (he.symm ▸ hp)
  rw [he] at h₂
  have e (x : I → ℂ) :
      complexGaussian x * Real.exp (b * ∑ i, z i * intensity H x i) =
      Real.exp (-(star x ⬝ᵥ (P *ᵥ x)).re) / π ^ Fintype.card I := by
    have hx := intensity_exponent (H := H) hz x b
    change -(star x ⬝ᵥ (P *ᵥ x)).re = _ at hx
    rw [hx,Real.exp_add,complexGaussian,div_mul_eq_mul_div]
  change (∫ x, complexGaussian x * Real.exp (b * ∑ i, z i * intensity H x i)) = _
  simp_rw [e]
  rw [integral_div,precision_integral h₁,h₂,mul_div_cancel_right₀ _ (by positivity)]

end QuantumImmanantPetz
