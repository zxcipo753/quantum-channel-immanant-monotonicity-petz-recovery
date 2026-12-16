module

public import QuantumImmanantPetz.LocalCycles

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! An open neighborhood of the diagonal experiment where both
covariance and test matrices are positive definite. -/

variable {I : Type} [Fintype I] [DecidableEq I]
    {u : Matrix I I ℂ} {A : Matrix I I ℝ} {b d : ℝ}

def dominantRegion (d b : ℝ) (u : Matrix I I ℂ) : Set (Matrix I I ℝ) :=
  ⋂ i : I, {A | (∑ j ∈ univ.erase i, ‖(b:ℂ)*u i j*(A i j : ℂ)‖) < d}

theorem dominant_open (d b : ℝ) (u : Matrix I I ℂ) : IsOpen (dominantRegion d b u) := by
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun j _ => (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_apply_apply i j))).norm

theorem diagonal_dominant (hd : 0 < d) (b : ℝ) (u : Matrix I I ℂ) :
    Matrix.of (atom (I := I)) ∈ dominantRegion d b u := by
  apply Set.mem_iInter.mpr
  intro i
  change (∑ j ∈ univ.erase i, ‖(b:ℂ)*u i j*(atom i j : ℂ)‖) < d
  rw [sum_eq_zero]
  · exact hd
  intro j hj
  rw [show atom i j = 0 from ite_eq_right (mem_erase.mp hj).1.symm,Complex.ofReal_zero,
    mul_zero,norm_zero]

theorem dominant_posDef (hu : u.IsHermitian) (ha : A.IsSymm)
    (h : A ∈ dominantRegion d b u) : (phaseMatrix (fun _ => d) b u A).PosDef := by
  let M := phaseMatrix (fun _ => d) b u A
  have hh : M.IsHermitian := phase_hermitian _ _ hu ha
  apply hh.posDef_iff_eigenvalues_pos.mpr
  intro i
  have he : (hh.eigenvalues i : ℂ) ∈ spectrum ℂ M.toLin' := by
    rw [Matrix.spectrum_toLin']
    exact spectrum.algebraMap_mem ℂ (hh.eigenvalues_mem_spectrum_real i)
  obtain ⟨k,hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.mpr he)
  have heq : M k k = (d:ℂ) := ite_eq_left rfl
  have hs : (∑ j ∈ univ.erase k, ‖M k j‖) < d := by
    refine lt_of_eq_of_lt (sum_congr rfl fun j hj => ?_) (Set.mem_iInter.mp h k :
      (∑ j ∈ univ.erase k, ‖(b:ℂ)*u k j*(A k j : ℂ)‖) < d)
    exact congrArg norm (ite_eq_right (mem_erase.mp hj).1.symm)
  rw [mem_closedBall_iff_norm,heq,← Complex.ofReal_sub,Complex.norm_real] at hk
  have ha' := (neg_le_abs (hh.eigenvalues i - d)).trans_lt (by
    simpa only [Real.norm_eq_abs] using hk.trans_lt hs)
  linarith only [ha']

omit [Fintype I] [DecidableEq I] in
theorem half_overlap_symm {X : Type} [Fintype X] (P : Matrix I X ℝ) :
    (overlaps (1/2) P).IsSymm := by
  ext i j
  have h := overlap_flip (1/2) (P i) (P j)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  exact h

omit [Fintype I] [DecidableEq I] in
theorem half_overlap_diag {X : Type} [Fintype X] {P : Matrix I X ℝ} (hp : Stoch P) :
    ∀ i, overlaps (1/2) P i i = 1 := fun i => overlap_self _ (hp i)

end QuantumImmanantPetz
