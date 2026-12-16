module

public import QuantumImmanantPetz.Pinning

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! At a state with two equal nonzero eigenvalues, the overlap
can be bounded by the first moment and the mass on the other support. -/

variable {X : Type} [Fintype X] [DecidableEq X] {A B C : Matrix X X ℂ}

theorem half_eigenvalue (h : A.PosSemidef) (he : A*A = (1/2:ℂ) • A) (i : X) :
    levels h i = 0 ∨ levels h i = 1/2 := by
  have e := spectrum_mul_same h (levels h) (levels h)
  rw [diagonalize, he] at e
  have h' := congrArg (fun M : Matrix X X ℂ => (basis h)ᴴ * M * basis h) e
  have ad : (basis h)ᴴ * A * basis h = Matrix.diagonal (fun i => (levels h i : ℂ)) := by
    rw [Matrix.mul_assoc,levels_right,← Matrix.mul_assoc,basis_left,Matrix.one_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, ad,spectrumMatrix,frame_entry] at h'
  have hm := congrFun (congrFun h' i) i
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at hm
  have hv : (1/2:ℝ)*levels h i = levels h i * levels h i := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul] using hm
  by_cases hi : levels h i = 0
  · exact Or.inl hi
  · exact Or.inr (mul_right_cancel₀ hi hv).symm

theorem half_projection_power (h : A.PosSemidef) (he : A*A = (1/2:ℂ) • A)
    {a : ℝ} (ha : 0 < a) :
    cfc (fun x : ℝ => x^a) A = (((2:ℝ)^(1-a) : ℝ) : ℂ) • A := by
  have e (i : X) : levels h i ^ a = 2^(1-a) * levels h i := by
    rcases half_eigenvalue h he i with hi|hi
    · rw [hi,Real.zero_rpow ha.ne',mul_zero]
    · rw [hi,one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_sub
        (by norm_num : (0:ℝ) < 2), Real.rpow_one]
      ring
  rw [← spectral_power h]
  apply coordinates_injective h h
  have hd : (basis h)ᴴ * A * basis h = Matrix.diagonal (fun i => (levels h i : ℂ)) := by
    rw [Matrix.mul_assoc,levels_right,← Matrix.mul_assoc,basis_left,Matrix.one_mul]
  rw [spectrumMatrix,frame_entry,Matrix.mul_smul,Matrix.smul_mul,hd,← Matrix.diagonal_smul]
  exact congrArg Matrix.diagonal (funext fun i => by rw [e,Complex.ofReal_mul]; rfl)

theorem half_overlap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ea : A*A = (1/2:ℂ) • A) (eb : B*B = (1/2:ℂ) • B)
    {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) : qOverlap a A B = 2*(A*B).trace.re := by
  rw [qOverlap,half_projection_power ha ea h.1,half_projection_power hb eb (sub_pos.mpr h.2),
    sub_sub_cancel,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), sub_add_cancel, Real.rpow_one,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem weighted_tangent (h : A.PosSemidef) (hc : C.PosSemidef)
    (he : A*C = A) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ((↑(2*a) : ℂ) • A + (↑(1-a) : ℂ) • C -
      (((2:ℝ)^a : ℝ) : ℂ) • cfc (fun x : ℝ => x^a) A).PosSemidef := by
  let p := fun i => if levels h i = 0 then (0:ℝ) else 1
  let P := spectrumMatrix (basis h) p
  have hs : Pᴴ = P := spectrum_star _ _
  have hd : P * P = P := by
    unfold P
    rw [spectrum_mul_same h]
    refine congrArg (spectrumMatrix (basis h)) (funext fun i => ?_)
    unfold p
    split <;> norm_num
  have hm : P * C = P := by
    let J := spectrumMatrix (basis h) (fun i => (levels h i)⁻¹)
    have hj : J*A = P := by
      have h' := spectrum_mul_same h (fun i => (levels h i)⁻¹) (levels h)
      rw [diagonalize] at h'
      refine h'.trans (congrArg (spectrumMatrix (basis h)) (funext fun i => ?_))
      unfold p
      split
      next h0 => rw [h0, mul_zero]
      next h0 => exact inv_mul_cancel₀ h0
    rw [← hj,Matrix.mul_assoc,he]
  have hp : (C-P).PosSemidef := by
    have hm' := congrArg Matrix.conjTranspose hm
    rw [Matrix.conjTranspose_mul,hc.isHermitian.eq,hs] at hm'
    have e := hc.conjTranspose_mul_mul_same (1-P)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,hm,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hm',hd,sub_self,sub_zero] at e
    exact e
  let f := fun i => (2*a)*levels h i + (1-a)*p i - 2^a * levels h i ^ a
  have hf (i : X) : 0 ≤ f i := by
    unfold f p
    split
    next h0 => rw [h0,Real.zero_rpow ha.1.ne']; norm_num
    next _ =>
      have hy := Real.geom_mean_le_arith_mean2_weighted ha.1.le (sub_nonneg.mpr ha.2.le)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (level_nonneg h i)) zero_le_one
        (by ring)
      rw [Real.one_rpow,mul_one,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (level_nonneg h i)] at hy
      linarith only [hy]
  have e : spectrumMatrix (basis h) f =
      (↑(2*a) : ℂ) • A + (↑(1-a) : ℂ) • P -
      (((2:ℝ)^a : ℝ) : ℂ) • cfc (fun x : ℝ => x^a) A := by
    have hs' (b : ℝ) (w : X → ℝ) : spectrumMatrix (basis h) (fun i => b*w i) =
        (b:ℂ) • spectrumMatrix (basis h) w := by
      unfold spectrumMatrix
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
    have hl : spectrumMatrix (basis h) f =
        spectrumMatrix (basis h) (fun i => 2*a*levels h i) +
        spectrumMatrix (basis h) (fun i => (1-a)*p i) -
        spectrumMatrix (basis h) (fun i => 2^a*levels h i^a) := by
      unfold spectrumMatrix
      rw [← Matrix.add_mul,← Matrix.sub_mul,← Matrix.mul_add,← Matrix.mul_sub,
        Matrix.diagonal_add,Matrix.diagonal_sub]
      simp only [f,Complex.ofReal_sub,Complex.ofReal_add]
    rw [hl,hs' _ (levels h),hs' _ p,hs' _ (fun i => levels h i^a),diagonalize,spectral_power]
  have ht := (spectrum_pos (basis h) f hf).add
    (hp.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ha.2.le)))
  rw [e,smul_sub] at ht
  convert ht using 1
  abel

theorem half_upper (ha : A.PosSemidef) (hb : B.PosSemidef) (eb : B*B = (1/2:ℂ) • B)
    (hc : C.PosSemidef) (he : A*C = A) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    qOverlap a A B ≤ 2*a*(A*B).trace.re + (1-a)*(C*B).trace.re := by
  have e := trace_positive_pair (weighted_tangent ha hc he h) hb
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul] at e
  simp only [smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] at e
  rw [qOverlap,half_projection_power hb eb (sub_pos.mpr h.2),sub_sub_cancel,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact sub_nonneg.mp e

end QuantumImmanantPetz
