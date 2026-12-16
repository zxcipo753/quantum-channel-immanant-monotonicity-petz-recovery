module

public import QuantumImmanantPetz.ReferenceSignal
public import QuantumImmanantPetz.AveragedPetz

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Trace-norm estimate for the prescribed rotation. -/

open MeasureTheory
open scoped Real

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    {V : E → Matrix Y X ℂ} {S A : Matrix X X ℂ}

theorem rotate_trace (h : S.PosSemidef) (t : ℝ) (A : Matrix X X ℂ) :
    (rotateState S t A).trace = A.trace := by
  rw [rotateState,Matrix.trace_mul_cycle,modular_left h,Matrix.one_mul]

theorem frame_to_trace (x : X) (hV : TP V) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (ht : A.trace = 1) (t : ℝ)
    (hf : root (push V S) * invRoot (push V S) * root (push V A) = root (push V A)) :
    traceSize (push (rotatedChannel x V S t) (push V A) - A) ≤
      2 * Real.sqrt (hs (frameError x V A S t)) := by
  let M := referenceFrame (push V A) (push V S) t
  let P := liftRows (fun e => M * (returnBlock x V S e)ᴴ)
  let Q := liftRows (fun e => V e * referenceFrame A S t)
  let R := reverseChannel x V S
  let B := push R (rotateState (push V S) t (push V A))
  have hp : Pᴴ*P = B := by
    have e := return_product x V hS (reference_support (push_psd V ha) (push_psd V hS) hf t)
    rw [reference_product (push_psd V ha)] at e
    exact e
  have hq : Qᴴ*Q = rotateState S t A := by
    rw [lift_tp hV,reference_product ha]
  have hp' : hs Pᴴ = 1 := by
    rw [hs_adjoint,hs,hp]
    unfold B
    rw [push_trace (reverse_tp x V hS),rotate_trace (push_psd V hS),push_trace hV,ht,Complex.one_re]
  have hq' : hs Qᴴ = 1 := by
    rw [hs_adjoint,hs,hq,rotate_trace hS,ht,Complex.one_re]
  have z := rotate_size hS (-t) (B - rotateState S t A)
  have e : rotateState S (-t) (B - rotateState S t A) = rotateState S (-t) B - A := by
    rw [rotateState,Matrix.mul_sub,Matrix.sub_mul]
    exact congrArg (rotateState S (-t) B - ·) (rotate_inverse hS t A)
  rw [e] at z
  rw [rotated_apply]
  apply z.trans
  apply traceSize_le
  intro U hu
  have h := purification_test hu Pᴴ Qᴴ hp' hq'
  rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,hp,hq,
    ← Matrix.conjTranspose_sub,hs_adjoint,mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (hs_nonneg _),show (2:ℝ)^2 = 4 by norm_num]
  exact h

theorem frame_cubic (x : X) (hV : TP V) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (ht : A.trace = 1) {p : ℝ} (hp : 0 < p)
    (he : root S * invRoot S * root A = root A)
    (hf : root (push V S) * invRoot (push V S) * root (push V A) = root (push V A))
    (hd : (1 - (p:ℂ) • scoreMatrix S A).PosSemidef)
    (hd' : (1 - (p:ℂ) • scoreMatrix (push V S) (push V A)).PosSemidef) (t : ℝ) :
    (rotationCoeff t * Real.sqrt (hs (frameError x V A S t)) / 2)^3 ≤
      8 * (gain (1/2) V A S * π) / Real.sqrt p := by
  let D := frameError x V A S t
  let F := frameSignal x V ha hS t
  let f := fun v => (Dᴴ * F v).trace.re
  have hf' := ((frame_integral x V ha hS t he hf).left Dᴴ).realTrace
  have hi : (∫ v in Set.Ioi (0:ℝ), f v) = rotationCoeff t * hs D := by
    refine hf'.2.trans ?_
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    rfl
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have h₁ := integrand_integrable h (push_psd V ha) (push_psd V hS)
  have h₂ := integrand_integrable h ha hS
  have z := reference_split (f := f) (g := referenceGap V ha hS)
    (Real.sqrt_pos.mpr hp) (coeff_pos t) (hs_nonneg D) hf'.1 (h₁.sub h₂)
    (reference_gap_pos hV ha hS) hi
    (fun v hv => (hs_pair D (F v)).trans (mul_le_mul_of_nonneg_left
      (signal_low x hV ha hS t hv) (hs_nonneg D)))
    (fun v hv => (hs_pair D (F v)).trans (mul_le_mul_of_nonneg_left
      (signal_high x hV ha hS ht hp he hf hd hd' t hv) (hs_nonneg D)))
  unfold referenceGap at z
  rw [integral_sub h₁ h₂,integral_overlap h,integral_overlap h,← sub_mul,mellin_half] at z
  exact z

def referenceBound (p k : ℝ) := 4 * (8*k/(π^2*Real.sqrt p)) ^ (1/3:ℝ)

theorem cubic_to_reference {d k p t : ℝ} (hd : 0 ≤ d) (hp : 0 < p)
    (h : (rotationCoeff t * d / 2)^3 ≤ 8 * (k * π) / Real.sqrt p) :
    2*d ≤ Real.cosh (π*t) * referenceBound p k := by
  let b := 8*k/(π^2*Real.sqrt p)
  have ht := Real.cosh_pos (π*t)
  have he : (d / (2*Real.cosh (π*t)))^3 ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < π^3 by positivity)
    calc
      _ = (rotationCoeff t * d / 2)^3 := by unfold rotationCoeff; ring
      _ ≤ _ := h
      _ = π^3 * b := by unfold b; field_simp
  have hz := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num,
    Real.rpow_one,div_le_iff₀ (by positivity)] at hz
  change 2*d ≤ Real.cosh (π*t) * (4 * b ^ (1/3:ℝ))
  linarith only [hz]

end QuantumImmanantPetz
