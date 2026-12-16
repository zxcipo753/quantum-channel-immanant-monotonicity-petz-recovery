module

public import QuantumImmanantPetz.Kraus
public import QuantumImmanantPetz.ClassicalOverlap

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Evaluate both the overlap and the testing functional in two independent
eigenbases. In particular the relative basis change need not be diagonal. -/

variable {X : Type} [Fintype X] [DecidableEq X]

def qOverlap (a : ℝ) (A B : Matrix X X ℂ) : ℝ :=
  (cfc (fun x : ℝ => x ^ a) A * cfc (fun y : ℝ => y ^ (1-a)) B).trace.re

def spectrumMatrix (U : Matrix X X ℂ) (p : X → ℝ) : Matrix X X ℂ :=
  U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ

variable {A B : Matrix X X ℂ}

def basis (h : A.PosSemidef) : Matrix X X ℂ := h.isHermitian.eigenvectorUnitary.val

def levels (h : A.PosSemidef) : X → ℝ := h.isHermitian.eigenvalues

theorem level_nonneg (h : A.PosSemidef) (i : X) : 0 ≤ levels h i := h.eigenvalues_nonneg i

theorem basis_right (h : A.PosSemidef) : basis h * (basis h)ᴴ = 1 :=
  Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary

theorem basis_left (h : A.PosSemidef) : (basis h)ᴴ * basis h = 1 :=
  Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary

theorem diagonalize (h : A.PosSemidef) : spectrumMatrix (basis h) (levels h) = A :=
  h.isHermitian.spectral_theorem.symm

theorem spectral_power (h : A.PosSemidef) (a : ℝ) :
    spectrumMatrix (basis h) (fun i => levels h i ^ a) = cfc (fun x : ℝ => x ^ a) A := by
  rw [h.isHermitian.cfc_eq (fun x : ℝ => x ^ a)]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, spectrumMatrix, basis, levels,
    Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]

theorem diagonalize_one (h : A.PosSemidef) : spectrumMatrix (basis h) (fun _ => 1) = 1 := by
  unfold spectrumMatrix
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, basis_right]

theorem trace_weighted (p q : X → ℝ) (W : Matrix X X ℂ) :
    (Matrix.diagonal (fun i => (p i : ℂ)) * W *
      Matrix.diagonal (fun j => (q j : ℂ)) * Wᴴ).trace.re =
      ∑ i, ∑ j, p i * q j * Complex.normSq (W i j) := by
  rw [Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
    Complex.star_def, mul_right_comm (p i : ℂ) (W i j) (q j : ℂ), mul_assoc,
    Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem trace_two_bases (U V Z : Matrix X X ℂ) (p q : X → ℝ) :
    (spectrumMatrix U p * Z * spectrumMatrix V q * Zᴴ).trace.re =
      ∑ i, ∑ j, p i * q j * Complex.normSq ((Uᴴ * Z * V) i j) := by
  rw [← trace_weighted]
  unfold spectrumMatrix
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem qOverlap_spectral (ha : A.PosSemidef) (hb : B.PosSemidef) (a : ℝ) :
    qOverlap a A B =
      ∑ i, ∑ j, ker a (levels ha i) (levels hb j) * Complex.normSq (((basis ha)ᴴ * basis hb) i j) := by
  have h := trace_two_bases (basis ha) (basis hb) 1
    (fun i => levels ha i ^ a) (fun j => levels hb j ^ (1-a))
  rw [spectral_power, spectral_power, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.mul_one] at h
  exact h

theorem qOverlap_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) (a : ℝ) :
    0 ≤ qOverlap a A B := by
  rw [qOverlap_spectral ha hb]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
    (ker_nonneg a (level_nonneg ha i) (level_nonneg hb j)) (Complex.normSq_nonneg _)

theorem trace_levels (ha : A.PosSemidef) : ∑ i, levels ha i = A.trace.re := by
  have h := congrArg (fun M : Matrix X X ℂ => M.trace.re) (diagonalize ha)
  change (spectrumMatrix (basis ha) (levels ha)).trace.re = A.trace.re at h
  rw [spectrumMatrix, Matrix.trace_mul_cycle, basis_left, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum] at h
  simpa only [Complex.ofReal_re] using h

theorem qOverlap_self (ha : A.PosSemidef) (a : ℝ) : qOverlap a A A = A.trace.re := by
  rw [qOverlap_spectral ha ha, basis_left, ← trace_levels ha]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i), Matrix.one_apply_eq, map_one, mul_one,
    ker_diag a (level_nonneg ha i)]
  intro j _ h
  rw [Matrix.one_apply_ne h.symm, Complex.normSq_zero, mul_zero]

def testValue (x y t : ℝ) (u z : ℂ) : ℝ :=
  x * Complex.normSq (u-z) + t * (y * Complex.normSq z)

theorem quad_spectral (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) (Z : Matrix X X ℂ) :
    quad A B t Z =
      ∑ i, ∑ j, testValue (levels ha i) (levels hb j) t
        (((basis ha)ᴴ * basis hb) i j) (((basis ha)ᴴ * Z * basis hb) i j) := by
  have l := trace_two_bases (basis ha) (basis hb) (1-Z) (levels ha) (fun _ => 1)
  rw [diagonalize, diagonalize_one, Matrix.mul_one, Matrix.mul_sub (basis ha)ᴴ, Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_assoc A] at l
  have r := trace_two_bases (basis ha) (basis hb) Z (fun _ => 1) (levels hb)
  rw [diagonalize_one, diagonalize, Matrix.one_mul, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm] at r
  rw [quad, charge, charge, Matrix.conjTranspose_conjTranspose, l, r]
  simp only [Matrix.sub_apply, mul_one, one_mul, mul_sum, ← sum_add_distrib, testValue]

def harmonic (x y t : ℝ) : ℝ := x * (t*y) / (x+t*y)

def solveEntry (x y t : ℝ) (u : ℂ) : ℂ := ((x / (x+t*y) : ℝ) : ℂ) * u

theorem test_excess {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (u z : ℂ) :
    testValue x y t u z = harmonic x y t * Complex.normSq u +
      (x+t*y) * Complex.normSq (z - solveEntry x y t u) := by
  by_cases h : x+t*y = 0
  · have ex : x = 0 := by linarith only [h, hx, mul_nonneg ht.le hy]
    have ey : y = 0 := (mul_eq_zero.mp (by linarith only [h, ex] : t*y = 0)).resolve_left ht.ne'
    simp [ex, ey, testValue, harmonic]
  · simp only [testValue, harmonic, solveEntry, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
    ring

def minimumTest (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, harmonic (levels ha i) (levels hb j) t *
    Complex.normSq (((basis ha)ᴴ * basis hb) i j)

def solution (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) : Matrix X X ℂ :=
  basis ha * Matrix.of (fun i j => solveEntry (levels ha i) (levels hb j) t
    (((basis ha)ᴴ * basis hb) i j)) * (basis hb)ᴴ

theorem test_minimum (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t)
    (Z : Matrix X X ℂ) : minimumTest ha hb t ≤ quad A B t Z := by
  rw [quad_spectral ha hb]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [test_excess (level_nonneg ha i) (level_nonneg hb j) ht]
  exact le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (level_nonneg ha i) (mul_nonneg ht.le (level_nonneg hb j)))
    (Complex.normSq_nonneg _))

theorem test_attains (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    quad A B t (solution ha hb t) = minimumTest ha hb t := by
  rw [quad_spectral ha hb, solution, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_left,
    Matrix.one_mul, Matrix.mul_assoc, basis_left, Matrix.mul_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, test_excess (level_nonneg ha i) (level_nonneg hb j) ht,
    sub_self, Complex.normSq_zero, mul_zero, add_zero]

theorem test_dpi {Y E : Type} [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    minimumTest ha hb t ≤ minimumTest (push_psd V ha) (push_psd V hb) t :=
  (test_minimum ha hb ht _).trans
    ((quad_pull hv ha hb ht.le _).trans_eq (test_attains (push_psd V ha) (push_psd V hb) ht))

end QuantumImmanantPetz
