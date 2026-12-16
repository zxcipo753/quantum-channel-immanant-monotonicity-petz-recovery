module

public import QuantumImmanantPetz.InverseCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The standard complex Gaussian density is taken with respect to
product Lebesgue measure on the complex coordinates. The real
Jacobian of the positive square root is the determinant of the
Hermitian precision matrix. -/

open MeasureTheory
open scoped Real

variable {I : Type} [Fintype I] [DecidableEq I]

def radialMass (x : I → ℂ) := ∑ i, ‖x i‖^2

def complexGaussian (x : I → ℂ) := Real.exp (-radialMass x) / π ^ Fintype.card I

omit [DecidableEq I] in
theorem radial_continuous : Continuous (radialMass (I := I)) := by
  unfold radialMass
  fun_prop

omit [DecidableEq I] in
theorem complexGaussian_continuous : Continuous (complexGaussian (I := I)) :=
  (Real.continuous_exp.comp radial_continuous.neg).div_const _

omit [DecidableEq I] in
theorem radial_integral :
    (∫ x : I → ℂ, Real.exp (-radialMass x)) = π ^ Fintype.card I := by
  have e : (∫ z : ℂ, Real.exp (-‖z‖^2)) = π := by
    simpa [Complex.finrank_real_complex] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1) one_pos
  simp_rw [radialMass,← sum_neg_distrib,Real.exp_sum]
  exact (integral_fintype_prod_volume_eq_pow (ι := I)
    (fun z : ℂ => Real.exp (-‖z‖^2))).trans (congrArg (· ^ Fintype.card I) e)

omit [DecidableEq I] in
theorem complexGaussian_mass : (∫ x : I → ℂ, complexGaussian x) = 1 := by
  unfold complexGaussian
  rw [integral_div,radial_integral,div_self (by positivity)]

omit [DecidableEq I] in
theorem radial_dot (x : I → ℂ) : (star x ⬝ᵥ x).re = radialMass x := by
  rw [dotProduct,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem precision_positive {P : Matrix I I ℂ} (hp : P.PosDef) : 0 < P.det.re := by
  have h := principal_pos hp univ
  rwa [(principal_full _).2] at h

theorem complex_jacobian {P : Matrix I I ℂ} (hp : P.PosSemidef) :
    ((Matrix.toLin' (root P)).restrictScalars ℝ).det = P.det.re := by
  have h : (root P)ᴴ * root P = P := by rw [root_star hp,root_sq hp]
  have e := congrArg (fun A : Matrix I I ℂ => A.det.re) h
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at e
  rwa [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,LinearMap.det_toLin']

theorem precision_integral {P : Matrix I I ℂ} (hp : P.PosDef) :
    (∫ x : I → ℂ, Real.exp (-(star x ⬝ᵥ (P *ᵥ x)).re)) =
      P.det.re⁻¹ * π ^ Fintype.card I := by
  let L := (Matrix.toLin' (root P)).restrictScalars ℝ
  have hl : L.det = P.det.re := complex_jacobian hp.posSemidef
  have hd : 0 < L.det := hl.symm ▸ precision_positive hp
  have he (x : I → ℂ) : (star x ⬝ᵥ (P *ᵥ x)).re = radialMass (L x) := by
    rw [← radial_dot]
    change _ = (star (root P *ᵥ x) ⬝ᵥ (root P *ᵥ x)).re
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
      root_star hp.posSemidef,root_sq hp.posSemidef]
  have hμ := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (f := L) (volume : Measure (I → ℂ)) hd.ne'
  have e := integral_map (μ := (volume : Measure (I → ℂ)))
    L.continuous_of_finiteDimensional.aemeasurable
    (f := fun x => Real.exp (-radialMass x)) (Real.continuous_exp.comp radial_continuous.neg).aestronglyMeasurable
  simp_rw [he]
  rw [← e,hμ,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hd),smul_eq_mul,hl,radial_integral]

end QuantumImmanantPetz
