module

public import QuantumImmanantPetz.MellinRotation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The phase at eigenvalue zero is one. This makes the extension
unitary on the whole space and does not change the sandwiched state. -/

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}

def spectralComplex (h : A.PosSemidef) (p : X → ℂ) :=
  basis h * Matrix.diagonal p * (basis h)ᴴ

def modular (A : Matrix X X ℂ) (t : ℝ) : Matrix X X ℂ :=
  if h : A.PosSemidef then spectralComplex h (fun i => phaseFactor t (levels h i)) else 1

def rotateState (A : Matrix X X ℂ) (t : ℝ) (B : Matrix X X ℂ) :=
  modular A t * B * (modular A t)ᴴ

def pairing (A : Matrix X X ℂ) (t : ℝ) (U Z : Matrix X X ℂ) :=
  (rotateState A t (sandwich A U) * Zᴴ).trace

theorem spectralComplex_mul (h : A.PosSemidef) (p q : X → ℂ) :
    spectralComplex h p * spectralComplex h q = spectralComplex h (fun i => p i * q i) := by
  unfold spectralComplex
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basis h)ᴴ,basis_left,Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _),Matrix.diagonal_mul_diagonal]

theorem modular_psd (h : A.PosSemidef) (t : ℝ) :
    modular A t = spectralComplex h (fun i => phaseFactor t (levels h i)) := by
  rw [modular,dite_eq_left h]

theorem modular_star (h : A.PosSemidef) (t : ℝ) : (modular A t)ᴴ = modular A (-t) := by
  have e : star (fun i => phaseFactor t (levels h i)) =
      fun i => phaseFactor (-t) (levels h i) := funext fun _ => phaseFactor_star _ _
  rw [modular_psd h,modular_psd h,spectralComplex,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.diagonal_conjTranspose,
    e,← Matrix.mul_assoc]
  rfl

theorem modular_right (h : A.PosSemidef) (t : ℝ) :
    modular A t * (modular A t)ᴴ = 1 := by
  rw [modular_star h,modular_psd h,modular_psd h,spectralComplex_mul]
  simp only [spectralComplex,phaseFactor_inv,Matrix.diagonal_one,Matrix.mul_one,basis_right]

theorem modular_left (h : A.PosSemidef) (t : ℝ) :
    (modular A t)ᴴ * modular A t = 1 := by
  have e := modular_right h (-t)
  rw [modular_star h,neg_neg] at e
  rw [modular_star h,e]

theorem modular_short (h : A.PosSemidef) (t : ℝ) : contractive (modular A t) := by
  rw [contractive,modular_right h,modular_left h,sub_self]
  exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩

theorem rotate_inverse (h : A.PosSemidef) (t : ℝ) (B : Matrix X X ℂ) :
    rotateState A (-t) (rotateState A t B) = B := by
  rw [rotateState,rotateState,← modular_star h t,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,modular_left h,Matrix.one_mul,
    Matrix.mul_assoc,modular_left h,Matrix.mul_one]

theorem rotate_size (h : A.PosSemidef) (t : ℝ) (B : Matrix X X ℂ) :
    traceSize (rotateState A t B) ≤ traceSize B := by
  apply traceSize_le
  intro U hu
  have e := traceSize_test B (contractive_mul
    (contractive_mul (modular_short h t).adjoint hu) (modular_short h t))
  unfold rotateState
  simp only [Matrix.mul_assoc] at e ⊢
  rw [Matrix.trace_mul_comm (modular A t)]
  simpa only [Matrix.mul_assoc] using e

theorem modular_zero (h : A.PosSemidef) : modular A 0 = 1 := by
  rw [modular_psd h]
  simp only [spectralComplex,phaseFactor,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
    Matrix.diagonal_one,Matrix.mul_one,basis_right]

theorem pairing_zero (h : A.PosSemidef) (U : Matrix X X ℂ) :
    (pairing A 0 U U).re = balance A U := by
  rw [pairing,rotateState,modular_zero h,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem pairing_spectral (h : A.PosSemidef) (t : ℝ) (U : Matrix X X ℂ) :
    pairing A t U U = ∑ i, ∑ j, twistedRoot t (levels h i) * twistedRoot (-t) (levels h j) *
      ↑(Complex.normSq (((basis h)ᴴ * U * basis h) i j)) := by
  let R := fun i => (↑(Real.sqrt (levels h i)) : ℂ)
  let p := fun i => twistedRoot t (levels h i)
  let q := fun i => twistedRoot (-t) (levels h i)
  let W := (basis h)ᴴ * U * basis h
  have hr : root A = spectralComplex h R := spectral_root h
  have e₁ : modular A t * root A = spectralComplex h p := by
    rw [hr,modular_psd h,spectralComplex_mul]
    rfl
  have e₂ : root A * (modular A t)ᴴ = spectralComplex h q := by
    rw [modular_star h,hr,modular_psd h,spectralComplex_mul]
    exact congrArg (spectralComplex h) (funext fun _ => mul_comm _ _)
  have e₃ : pairing A t U U = (Matrix.diagonal p * W * Matrix.diagonal q * Wᴴ).trace := by
    rw [pairing,rotateState,sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,e₁,
      Matrix.mul_assoc _ (root A),e₂]
    unfold spectralComplex W
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (basis h)]
    simp only [Matrix.mul_assoc]
  rw [e₃,Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,Complex.star_def,
    mul_right_comm (p i) (W i j) (q j),mul_assoc,Complex.mul_conj]

end QuantumImmanantPetz
