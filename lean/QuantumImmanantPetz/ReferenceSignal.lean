module

public import QuantumImmanantPetz.ReferenceBlocks

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The norm of the integrated difference is estimated by testing
against that same difference, using a single scalar integral. -/

open MeasureTheory
open scoped Real

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    {V : E → Matrix Y X ℂ} {S A : Matrix X X ℂ}

def frameError (x : X) (V : E → Matrix Y X ℂ) (A S : Matrix X X ℂ) (t : ℝ) :=
  liftRows (fun e => referenceFrame (push V A) (push V S) t * (returnBlock x V S e)ᴴ) -
    liftRows (fun e => V e * referenceFrame A S t)

def frameSignal (x : X) (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (t v : ℝ) :=
  liftRows (fun e => referenceWave (push_psd V ha) (push_psd V hS) t v *
    (returnBlock x V S e)ᴴ) - liftRows (fun e => V e * referenceWave ha hS t v)

theorem frame_integral (x : X) (V : E → Matrix Y X ℂ) (ha : A.PosSemidef)
    (hS : S.PosSemidef) (t : ℝ)
    (he : root S * invRoot S * root A = root A)
    (hf : root (push V S) * invRoot (push V S) * root (push V A) = root (push V A)) :
    integrates (frameSignal x V ha hS t) ((rotationCoeff t : ℂ) • frameError x V A S t) := by
  have hi := reference_integral ha hS he t
  have ho := reference_integral (push_psd V ha) (push_psd V hS) hf t
  have k := (integrates.lift (fun e => ho.right (returnBlock x V S e)ᴴ)).sub
    (integrates.lift (fun e => hi.left (V e)))
  simp only [Matrix.smul_mul,Matrix.mul_smul] at k
  rw [frameError,smul_sub]
  exact k

theorem signal_energy (x : X) (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (t : ℝ) {v : ℝ} (hv : 0 < v) :
    hs (frameSignal x V ha hS t v) =
      penalty S V (solution (push_psd V ha) (push_psd V hS) v) (solution ha hS v) / v := by
  let Z := solution (push_psd V ha) (push_psd V hS) v
  let U := solution ha hS v
  have e : frameSignal x V ha hS t v = waveScalar t v •
      liftRows (fun e => (Z * V e - V e * U) * root S) := by
    dsimp only [frameSignal,Z,U]
    simp_rw [reference_wave_eq _ _ t hv,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,return_intertwine x V hS,Matrix.sub_mul,
      Matrix.mul_assoc]
    ext ⟨i,j⟩ k
    exact (mul_sub _ _ _).symm
  have h : ‖waveScalar t v‖^2 = v⁻¹ := by
    rw [waveScalar,norm_mul,phaseFactor_norm,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),← Real.rpow_mul_natCast hv.le,
      show (-(1/2):ℝ) * (2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
  rw [e,hs_scaled,h,lift_penalty V hS,div_eq_mul_inv,mul_comm]

def referenceGap (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hS : S.PosSemidef) (v : ℝ) :=
  integrand (push_psd V ha) (push_psd V hS) (1/2) v - integrand ha hS (1/2) v

theorem reference_gap_pos (hV : TP V) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (v : ℝ) (hv : 0 < v) : 0 ≤ referenceGap V ha hS v := by
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  rw [referenceGap,integrand_eq h _ _ hv,integrand_eq h _ _ hv,← mul_sub]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg hv.le _) hv.le)
    (sub_nonneg.mpr (test_dpi hV ha hS hv))

theorem signal_low (x : X) (hV : TP V) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (t : ℝ) {v : ℝ} (hv : 0 < v) :
    hs (frameSignal x V ha hS t v) ≤ referenceGap V ha hS v * v ^ (-(1/2):ℝ) := by
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  rw [signal_energy x V ha hS t hv,referenceGap,integrand_eq h _ _ hv,integrand_eq h _ _ hv,
    ← mul_sub,density,show (1:ℝ)/2-1 = -(1/2) by norm_num,Real.rpow_neg hv.le,
    ← Real.sqrt_eq_rpow]
  have k := (penalty_bounds hV ha hS hv).2
  have hv' := Real.sqrt_pos.mpr hv
  field_simp
  simp only [Real.sq_sqrt hv.le]
  linarith only [k]

theorem signal_high (x : X) (hV : TP V) (ha : A.PosSemidef) (hS : S.PosSemidef)
    (ht : A.trace = 1) {p : ℝ} (hp : 0 < p)
    (he : root S * invRoot S * root A = root A)
    (hf : root (push V S) * invRoot (push V S) * root (push V A) = root (push V A))
    (hd : (1 - (p:ℂ) • scoreMatrix S A).PosSemidef)
    (hd' : (1 - (p:ℂ) • scoreMatrix (push V S) (push V A)).PosSemidef)
    (t : ℝ) {v : ℝ} (hv : 0 < v) :
    hs (frameSignal x V ha hS t v) ≤ ((2/Real.sqrt p) * v ^ (-(3/2):ℝ))^2 := by
  let U := solution ha hS v
  let Z := solution (push_psd V ha) (push_psd V hS) v
  have hi := solution_tail ha hS ht he hp hd hv
  have ho := solution_tail (push_psd V ha) (push_psd V hS) (by rw [push_trace hV,ht]) hf hp hd' hv
  have e : (v ^ (-(3/2):ℝ))^2 = (v^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hv.le,show (-(3/2):ℝ) * ↑(2:ℕ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg hv.le,Real.rpow_natCast]
  rw [signal_energy x V ha hS t hv,mul_pow,e,div_pow,Real.sq_sqrt hp.le]
  apply (div_le_div_of_nonneg_right (penalty_upper hV hS Z U) hv.le).trans
  field_simp
  linarith only [hi,ho]

end QuantumImmanantPetz
