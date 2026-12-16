module

public import QuantumImmanantPetz.QuantumCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The dual trace norm agrees with the sum of singular values, also
for singular matrices. This supplies additivity on orthogonal sums. -/

variable {X Y : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

theorem mul_defect (ha : (1-Aᴴ*A).PosSemidef) (hb : (1-Bᴴ*B).PosSemidef) :
    (1-(A*B)ᴴ*(A*B)).PosSemidef := by
  have h := hb.add (ha.conjTranspose_mul_mul_same B)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul, sub_add_sub_cancel] at h
  rw [Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

theorem contractive_mul (ha : contractive A) (hb : contractive B) : contractive (A*B) := by
  have h := mul_defect hb.adjoint.1 ha.adjoint.1
  rw [← Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
  exact ⟨mul_defect ha.1 hb.1,h⟩

theorem polar_test (A : Matrix X X ℂ) :
    let P := root (Aᴴ*A)
    ∃ D : Matrix X X ℂ, contractive D ∧ D*P = A ∧ Dᴴ*A = P := by
  intro P
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  have e : Aᴴ*A = Pᴴ*P := by unfold P; rw [root_star hp,root_sq hp]
  obtain ⟨D,h₁,h₂,h₃⟩ := align_gram P A e
  have he : D * (Dᴴ*D) = D := by
    have z : Dᴴ * D * (Dᴴ*D - 1) = 0 := by
      rw [Matrix.mul_sub,h₃, Matrix.mul_one, sub_self]
    have z' := (Matrix.conjTranspose_mul_self_mul_eq_zero D _).mp z
    rwa [Matrix.mul_sub, Matrix.mul_one,sub_eq_zero] at z'
  have h₄ : D * Dᴴ * (D * Dᴴ) = D * Dᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc D Dᴴ D,he]
  rw [Matrix.mul_assoc,h₁] at h₂
  refine ⟨D,⟨?_,?_⟩,h₁,h₂⟩
  · exact projection_defect (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) h₃
  · exact projection_defect (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) h₄

theorem trace_formula (A : Matrix X X ℂ) : traceSize A = (root (Aᴴ*A)).trace.re := by
  let P := root (Aᴴ*A)
  have hp : P.PosSemidef := root_psd (Matrix.posSemidef_conjTranspose_mul_self A)
  obtain ⟨D,hD,he,hf⟩ := polar_test A
  refine le_antisymm (traceSize_le fun U hu => ?_) ?_
  · have h := traceSize_test P (contractive_mul hu hD)
    rw [traceSize_positive hp,← Matrix.mul_assoc, Matrix.trace_mul_comm,← Matrix.mul_assoc,he] at h
    exact h
  · have h := traceSize_test A hD.adjoint
    rw [Matrix.trace_mul_comm, hf] at h
    exact (le_abs_self _).trans h

theorem root_scalar (ha : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    root ((s:ℂ) • A) = (Real.sqrt s : ℂ) • root A := by
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  rw [root,root,e,power_scalar ha hs]

theorem traceSize_scale (A : Matrix X X ℂ) {s : ℝ} (hs : 0 ≤ s) :
    traceSize ((s:ℂ) • A) = s * traceSize A := by
  rw [trace_formula,trace_formula,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    root_scalar (Matrix.posSemidef_conjTranspose_mul_self A) (mul_nonneg hs hs),
    Real.sqrt_mul_self hs, Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem fidelity_scale (ha : A.PosSemidef) (hb : B.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    fidelity ((s:ℂ) • A) ((s:ℂ) • B) = s * fidelity A B := by
  rw [fidelity,root_scalar ha hs,root_scalar hb hs,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hs,traceSize_scale _ hs]
  rfl

variable [Fintype Y] [DecidableEq Y]

theorem root_direct {C : Matrix Y Y ℂ} (ha : A.PosSemidef) (hc : C.PosSemidef) :
    root (direct A C) = direct (root A) (root C) := by
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  rw [root,root,root,e,direct_power ha hc]

theorem traceSize_direct (A : Matrix X X ℂ) (C : Matrix Y Y ℂ) :
    traceSize (direct A C) = traceSize A + traceSize C := by
  rw [trace_formula,trace_formula,trace_formula,direct_star,direct_mul,
    root_direct (Matrix.posSemidef_conjTranspose_mul_self A)
      (Matrix.posSemidef_conjTranspose_mul_self C),direct_trace,Complex.add_re]

theorem fidelity_joined_array {I : Type} {ρ : I → Matrix X X ℂ} {σ : I → Matrix Y Y ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (hs : ∀ i, (σ i).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    fidelityArray (fun i => joined (ρ i) (σ i) t) =
      segmentArray (fidelityArray ρ) (fidelityArray σ) t := by
  have h₀ := sub_nonneg.mpr ht.2
  have h₁ := Complex.zero_le_real.mpr h₀
  have h₂ := Complex.zero_le_real.mpr ht.1
  ext i j
  simp only [fidelityArray,Matrix.of_apply,joined,segmentArray]
  rw [fidelity,root_direct ((hr i).smul h₁) ((hs i).smul h₂),
    root_direct ((hr j).smul h₁) ((hs j).smul h₂),direct_mul,traceSize_direct]
  exact congrArg₂ (· + ·) (fidelity_scale (hr i) (hr j) h₀) (fidelity_scale (hs i) (hs j) ht.1)

end QuantumImmanantPetz
