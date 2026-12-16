module

public import QuantumImmanantPetz.Mellin

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Equality in the integrated inequality gives equality at almost
every resolvent parameter. Almost-everywhere equality suffices for
the second integral. -/

open MeasureTheory

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
variable {A B : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

def root (A : Matrix X X ℂ) : Matrix X X ℂ := cfc Real.sqrt A

theorem spectral_root (ha : A.PosSemidef) :
    root A = spectrumMatrix (basis ha) (fun i => Real.sqrt (levels ha i)) :=
  ha.isHermitian.cfc_eq _

theorem root_star (ha : A.PosSemidef) : (root A)ᴴ = root A := by
  have hd : star (fun i => (Real.sqrt (levels ha i) : ℂ)) =
      fun i => (Real.sqrt (levels ha i) : ℂ) := by
    funext i
    simp
  rw [spectral_root ha, spectrumMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hd, Matrix.mul_assoc]

theorem spectrum_mul_same (ha : A.PosSemidef) (p q : X → ℝ) :
    spectrumMatrix (basis ha) p * spectrumMatrix (basis ha) q =
      spectrumMatrix (basis ha) (fun i => p i * q i) := by
  unfold spectrumMatrix
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basis ha)ᴴ, basis_left, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem root_sq (ha : A.PosSemidef) : root A * root A = A := by
  rw [spectral_root ha, spectrum_mul_same ha]
  have e (i : X) : Real.sqrt (levels ha i) * Real.sqrt (levels ha i) = levels ha i :=
    Real.mul_self_sqrt (level_nonneg ha i)
  simp only [e, diagonalize]

omit [DecidableEq Y] in
theorem zero_charge (ha : A.PosSemidef) {J : Matrix Y X ℂ} (h : charge A J = 0) : J * A = 0 := by
  have hn := (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same J).trace_nonneg).2
  have hz : (J * A * Jᴴ).trace = 0 := by
    apply Complex.ext
    · rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      exact h
    · exact hn.symm
  have hq : J * root A = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, root_star ha, ← Matrix.mul_assoc,
      Matrix.mul_assoc J, root_sq ha]
    exact hz
  calc
    J * A = J * (root A * root A) := by rw [root_sq ha]
    _ = 0 := by rw [← Matrix.mul_assoc, hq, Matrix.zero_mul]

omit [DecidableEq Y] in
theorem charge_difference (hv : TP V) (A : Matrix X X ℂ) (Z : Matrix Y Y ℂ) :
    charge (push V A) Z - charge A (pull V Z) =
      ∑ h, charge A (Z * V h - V h * pull V Z) := by
  unfold charge
  rw [← pull_trace, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub,
    compression_defect hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq Y] in
theorem intertwine (hv : TP V) (ha : A.PosSemidef) {Z : Matrix Y Y ℂ}
    (he : charge A (pull V Z) = charge (push V A) Z) :
    Z * push V A = push V (pull V Z * A) := by
  have h := (charge_difference hv A Z).symm
  rw [he, sub_self] at h
  have h0 := (sum_eq_zero_iff_of_nonneg (fun e _ =>
    charge_nonneg ha (Z * V e - V e * pull V Z))).mp h
  rw [push, push, Matrix.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have he' := zero_charge ha (h0 e (mem_univ e))
  rw [Matrix.sub_mul, sub_eq_zero] at he'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he', Matrix.mul_assoc (V e)]

theorem right_coordinates (ha : A.PosSemidef) (hb : B.PosSemidef) (Z : Matrix X X ℂ) :
    charge B Z = ∑ i, ∑ j, levels hb j * Complex.normSq (((basis ha)ᴴ * Z * basis hb) i j) := by
  have h := trace_two_bases (basis ha) (basis hb) Z (fun _ => 1) (levels hb)
  rw [diagonalize_one, diagonalize, Matrix.one_mul, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm] at h
  simpa only [charge, one_mul] using h

theorem solution_coords (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) :
    (basis ha)ᴴ * solution ha hb t * basis hb =
      Matrix.of fun i j => solveEntry (levels ha i) (levels hb j) t
        (((basis ha)ᴴ * basis hb) i j) := by
  rw [solution, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_left,
    Matrix.one_mul, Matrix.mul_assoc, basis_left, Matrix.mul_one]

theorem test_controls_right (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t)
    (Z : Matrix X X ℂ) :
    minimumTest ha hb t + t * charge B (Z - solution ha hb t) ≤ quad A B t Z := by
  rw [right_coordinates ha hb, quad_spectral ha hb, minimumTest, Matrix.mul_sub,
    Matrix.sub_mul, solution_coords]
  simp only [mul_sum, ← sum_add_distrib, Matrix.sub_apply, Matrix.of_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [test_excess (level_nonneg ha i) (level_nonneg hb j) ht]
  apply add_le_add_right
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (level_nonneg ha i))
    (Complex.normSq_nonneg _)

theorem test_transfer (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : TP V)
    {t : ℝ} (ht : 0 < t)
    (he : minimumTest ha hb t = minimumTest (push_psd V ha) (push_psd V hb) t) :
    solution (push_psd V ha) (push_psd V hb) t * push V B =
      push V (solution ha hb t * B) := by
  let Z := solution (push_psd V ha) (push_psd V hb) t
  have eq : minimumTest ha hb t = quad (push V A) (push V B) t Z :=
    he.trans (test_attains _ _ ht).symm
  have l := test_minimum ha hb ht (pull V Z)
  have u := quad_pull hv ha hb ht.le Z
  have z : charge B (pull V Z - solution ha hb t) = 0 := by
    apply le_antisymm _ (charge_nonneg hb _)
    exact nonpos_of_mul_nonpos_right
      (by linarith only [eq, u, test_controls_right ha hb ht (pull V Z)]) ht
  have ez := zero_charge hb z
  rw [Matrix.sub_mul, sub_eq_zero] at ez
  have ec : charge B (pull V Z) = charge (push V B) Z := by
    have h := charge_pull hv ha (1-Z)ᴴ
    rw [pull_adjoint, pull_sub, pull_one hv] at h
    refine le_antisymm (charge_pull hv hb Z) (le_of_mul_le_mul_left ?_ ht)
    unfold quad at l eq
    linarith only [eq, l, h]
  rw [← ez]
  exact intertwine hv hb ec

theorem test_equality_ae (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : TP V)
    {a : ℝ} (h : a ∈ Set.Ioo (0 : ℝ) 1) (he : qOverlap a A B = qOverlap a (push V A) (push V B)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      minimumTest ha hb t = minimumTest (push_psd V ha) (push_psd V hb) t := by
  let f := integrand ha hb a
  let g := integrand (push_psd V ha) (push_psd V hb) a
  have hf : IntegrableOn f (Set.Ioi 0) := integrand_integrable h _ _
  have hg : IntegrableOn g (Set.Ioi 0) := integrand_integrable h _ _
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fun t => g t - f t := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    apply sub_nonneg.mpr
    unfold f g
    rw [integrand_eq h _ _ ht, integrand_eq h _ _ ht]
    exact mul_le_mul_of_nonneg_left (test_dpi hv ha hb ht)
      (div_nonneg (Real.rpow_nonneg ht.le _) ht.le)
  have hz : (∫ t in Set.Ioi (0:ℝ), (g t - f t)) = 0 := by
    rw [integral_sub hg hf]
    unfold f g
    rw [integral_overlap h, integral_overlap h, he, sub_self]
  have hs := (setIntegral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp hz
  filter_upwards [hs, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht hp
  change 0 < t at hp
  change g t - f t = 0 at ht
  unfold f g at ht
  rw [integrand_eq h _ _ hp, integrand_eq h _ _ hp, sub_eq_zero] at ht
  exact mul_left_cancel₀ (div_pos (Real.rpow_pos_of_pos hp _) hp).ne' ht.symm

end QuantumImmanantPetz
