module

public import QuantumImmanantPetz.SpectralWindow

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]
    {A B F Z : Matrix J J ℂ} {η : ℝ}

theorem inverse_pair (hz : Z.PosSemidef) (hf : F.PosSemidef) (hb : B.PosSemidef)
    (hη : 0 ≤ η) (h₁ : (Z-F).PosSemidef) (h₂ : (Z-(η:ℂ) • B).PosSemidef) :
    η * (invRoot Z*invRoot Z*F*B).trace.re^2 ≤ F.trace.re*B.trace.re := by
  let W := invRoot Z
  have hw : Wᴴ = W := invRoot_star hz
  have h₃ : (1 - (η:ℂ) • ((root B*W)ᴴ*(root B*W))).PosSemidef := by
    rw [Matrix.conjTranspose_mul,hw,root_star hb,← Matrix.mul_assoc,Matrix.mul_assoc W,root_sq hb]
    exact score_bound hz h₂
  have h₄ : hs (W*F) ≤ F.trace.re := by
    have e := weighted_square hz hf zero_le_one (by rw [Complex.ofReal_one,one_smul]; exact h₁)
    rw [one_mul] at e
    rw [hs,Matrix.conjTranspose_mul,hw,hf.isHermitian.eq,Matrix.mul_assoc,Matrix.trace_mul_comm F,
      ← Matrix.mul_assoc W W,Matrix.mul_assoc]
    simpa only [W,Matrix.mul_assoc] using e
  have he := hs_pair (root B) (root B*W*(W*F))
  have ht : (root B)ᴴ*(root B*W*(W*F)) = B*(W*W*F) := by
    rw [root_star hb]
    simp only [← Matrix.mul_assoc]
    rw [root_sq hb]
  have hk : hs (root B) = B.trace.re := by rw [hs,root_star hb,root_sq hb]
  rw [ht,hk,Matrix.trace_mul_comm B] at he
  refine (mul_le_mul_of_nonneg_left he hη).trans ?_
  rw [mul_left_comm,mul_comm F.trace.re]
  exact mul_le_mul_of_nonneg_left ((hs_weighted _ _ h₃).trans h₄) (psd_trace_re hb)

theorem real_cross_trace (hz : Z.PosSemidef) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (invRoot Z*invRoot Z*B*A).trace.re = (invRoot Z*invRoot Z*A*B).trace.re := by
  have h := Matrix.trace_conjTranspose (invRoot Z*invRoot Z*A*B)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    hb.isHermitian.eq,ha.isHermitian.eq,invRoot_star hz,← Matrix.mul_assoc,
    Matrix.trace_mul_comm,← Matrix.mul_assoc] at h
  rw [h,Complex.star_def,Complex.conj_re]

theorem inverse_lower (ha : A.PosSemidef) (hb : B.PosSemidef) (hf : F.PosSemidef)
    (hη : 0 < η) (h₁ : (A-(η:ℂ) • B).PosSemidef) :
    let W := invRoot (A+F)
    η*(A.trace.re + B.trace.re) ≤
      η*(W*W*quadExcess A B).trace.re + (1+η)*F.trace.re := by
  intro W
  have hz := ha.add hf
  have h₂ : (A+F-(η:ℂ) • B).PosSemidef := by
    rw [add_sub_right_comm]
    exact h₁.add hf
  have h₃ : (A+F-F).PosSemidef := by rw [add_sub_cancel_right]; exact ha
  have h₄ := inverse_pair hz hf hb hη.le h₃ h₂
  have hh : 2*η*(W*W*F*B).trace.re ≤ F.trace.re+η*B.trace.re := by
    rcases (psd_trace_re hb).eq_or_lt with e|h
    · rw [← e,mul_zero] at h₄
      have he : (W*W*F*B).trace.re = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h₄ hη) (sq_nonneg _))
      rw [he,mul_zero,← e,mul_zero,add_zero]
      exact psd_trace_re hf
    · apply le_of_mul_le_mul_right _ h
      change η*(W*W*F*B).trace.re^2 ≤ _ at h₄
      linarith only [h₄,mul_nonneg hη.le (sq_nonneg ((W*W*F*B).trace.re-B.trace.re))]
  have hu (M : Matrix J J ℂ) (hm : M.PosSemidef) {c : ℝ} (hc : 0 < c)
      (he : (A+F-(c:ℂ) • M).PosSemidef) :
      (W*W*A*M).trace.re + (W*W*F*M).trace.re = M.trace.re := by
    rw [← Complex.add_re,← Matrix.trace_add,← Matrix.add_mul,← Matrix.mul_add]
    exact weighted_trace hz hm hc he
  have hh₁ := hu A ha zero_lt_one (by rw [Complex.ofReal_one,one_smul,add_sub_cancel_left]; exact hf)
  have hh₂ := hu B hb hη h₂
  have hh₃ := hu F hf zero_lt_one (by rw [Complex.ofReal_one,one_smul]; exact h₃)
  have h₅ : 0 ≤ (W*W*F*F).trace.re := by
    have he : (W*W).PosSemidef := by
      simpa only [W,invRoot_star hz] using Matrix.posSemidef_conjTranspose_mul_self (invRoot (A+F))
    have hk : (F*F).PosSemidef := by
      simpa only [hf.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self F
    rw [Matrix.mul_assoc]
    exact trace_positive_pair he hk
  have h₆ : (W*W*F*A).trace.re = (W*W*A*F).trace.re := real_cross_trace hz ha hf
  have h₇ : (W*W*B*A).trace.re = (W*W*A*B).trace.re := real_cross_trace hz ha hb
  rw [quadExcess,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc (W*W) A A,
    ← Matrix.mul_assoc (W*W) A B,← Matrix.mul_assoc (W*W) B A,
    Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re,h₇]
  have low : A.trace.re ≤ (W*W*A*A).trace.re+F.trace.re := by
    linarith only [hh₁,hh₃,h₅,h₆]
  linarith only [mul_le_mul_of_nonneg_left low hη.le,hh,congrArg (η * ·) hh₂]

end QuantumImmanantPetz
