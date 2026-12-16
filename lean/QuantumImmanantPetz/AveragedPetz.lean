module

public import QuantumImmanantPetz.RotationEntries

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory
open scoped Real

variable {X Y E : Type}

def rotationAverage (F : ℝ → Matrix X Y ℂ) : Matrix X Y ℂ :=
  Matrix.of fun i j => ∫ t : ℝ, (rotationDensity t : ℂ) * F t i j

theorem rotationAverage_sub {F : ℝ → Matrix X Y ℂ} (hf : boundedMatrix F)
    (A : Matrix X Y ℂ) :
    rotationAverage (fun t => F t - A) = rotationAverage F - A := by
  ext i j
  simp only [rotationAverage,Matrix.of_apply,Matrix.sub_apply,mul_sub]
  rw [integral_sub (hf i j).weight (entry_const (A i j)).weight,integral_mul_const,
    integral_complex_ofReal,rotation_mass,Complex.ofReal_one,one_mul]

theorem boundedMatrix.sub_const {F : ℝ → Matrix X Y ℂ} (hf : boundedMatrix F)
    (A : Matrix X Y ℂ) : boundedMatrix (fun t => F t - A) := by
  intro i j
  obtain ⟨h,c,hc⟩ := hf i j
  exact ⟨h.sub continuous_const,c + ‖A i j‖,fun t =>
    (norm_sub_le _ _).trans (add_le_add (hc t) le_rfl)⟩

variable [Fintype X]

theorem average_product {F : ℝ → Matrix X X ℂ} (hf : boundedMatrix F)
    (Z : Matrix X X ℂ) :
    rotationAverage (fun t => F t * Z) = rotationAverage F * Z := by
  ext i j
  simp only [rotationAverage,Matrix.of_apply,Matrix.mul_apply,mul_sum,← mul_assoc]
  rw [integral_finsetSum univ (f := fun k t => (rotationDensity t : ℂ) * F t i k * Z k j)
    (fun k _ => (hf i k).weight.mul_const _)]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

theorem average_trace {F : ℝ → Matrix X X ℂ} (hf : boundedMatrix F) :
    (rotationAverage F).trace.re = ∫ t, rotationDensity t * (F t).trace.re := by
  have h (i : X) := (hf i i).weight
  have hi : Integrable (fun t => (rotationDensity t : ℂ) * (F t).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,mul_sum]
    exact integrable_finsetSum _ fun i _ => h i
  have he : (rotationAverage F).trace = ∫ t, (rotationDensity t : ℂ) * (F t).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,rotationAverage,Matrix.of_apply,mul_sum]
    exact (integral_finsetSum univ (f := fun i t => (rotationDensity t : ℂ) * F t i i)
      (fun i _ => h i)).symm
  rw [he]
  have hr : (∫ t : ℝ, ((rotationDensity t : ℂ) * (F t).trace).re) =
      (∫ t : ℝ, (rotationDensity t : ℂ) * (F t).trace).re := integral_re hi
  simp only [Complex.re_ofReal_mul] at hr
  exact hr.symm

variable [DecidableEq X]

theorem average_error {F : ℝ → Matrix X X ℂ} (hf : boundedMatrix F)
    (A : Matrix X X ℂ) {c : ℝ} (he : ∀ t, traceSize (F t - A) ≤ Real.cosh (π*t) * c) :
    traceSize (rotationAverage F - A) ≤ π / 2 * c := by
  apply traceSize_le
  intro Z hz
  rw [← rotationAverage_sub hf,← average_product (hf.sub_const A),
    average_trace ((hf.sub_const A).mul (bounded_constant Z))]
  let f := fun t => rotationDensity t * ((F t - A)*Z).trace.re
  have h : ‖∫ t, f t‖ ≤ ∫ t, rotationDensity t * Real.cosh (π*t) * c := by
    apply norm_integral_le_of_norm_le (rotation_moment_integrable.mul_const c)
    apply Filter.Eventually.of_forall
    intro t
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rotationDensity_pos _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((traceSize_test _ hz).trans (he t)) (rotationDensity_pos t).le
  rw [Real.norm_eq_abs,integral_mul_const,rotation_moment] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype E]
    {ρ : I → Matrix X X ℂ} {p : I → ℝ} {a : ℝ} {V : E → Matrix Y X ℂ}

theorem average_petz_rate (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (i : I) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
      ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := rotatedChannel x V (mix p ρ)
    let A := rotationAverage (fun t => push (R t) (push V (ρ i)))
    p i * traceSize (A - ρ i) ≤ π * (max 1 K * D ^ (1/24:ℝ)) := by
  intro D K R A
  let c := max 1 K * D ^ (1/24:ℝ)
  have hh (t : ℝ) : traceSize (push (R t) (push V (ρ i)) - ρ i) ≤
      Real.cosh (π*t) * (2*c / p i) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (hp i)).mpr
    rw [mul_comm]
    exact ((rotated_rate x j hr ht hv h hp hw t).2 i).2.trans_eq (by
      change 2 * Real.cosh (π*t) * c = _
      ring)
  have z := average_error (bounded_rotated x V (mix_psd hp hr) (push V (ρ i))) (ρ i) hh
  exact (mul_le_mul_of_nonneg_left z (hp i).le).trans_eq (by
    change p i * (π / 2 * (2*c / p i)) = π * c
    have hi := hp i
    field_simp)

end QuantumImmanantPetz
