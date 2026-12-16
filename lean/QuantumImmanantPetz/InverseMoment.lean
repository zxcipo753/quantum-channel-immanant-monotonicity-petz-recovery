module

public import QuantumImmanantPetz.RepeatedMoments

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Mellin representation of the negative intensity test. The
nonnegative integral admits singular covariances and infinite values. -/

open MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]
    {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {s z : I → ℝ}

def orthant (I : Type) := {z : I → ℝ | ∀ i, 0 < z i}

def inverseWeight (s z : I → ℝ) := ∏ i, z i ^ (s i - 1) / Real.Gamma (s i)

def inverseIntegrand (s : I → ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) (z : I → ℝ) :=
  ENNReal.ofReal ((gaussianTest (-1) z u A).det.re⁻¹ * inverseWeight s z)

def inverseMoment (s : I → ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :=
  ∫⁻ z in orthant I, inverseIntegrand s u A z

theorem orthant_open (K : Type) [Fintype K] : IsOpen (orthant K) := by
  have e : orthant K = ⋂ i : K, {z : K → ℝ | 0 < z i} := by
    ext z
    simp [orthant]
  rw [e]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))


omit [DecidableEq I] in
theorem inverseWeight_pos (hs : ∀ i, 0 < s i) (hz : ∀ i, 0 < z i) :
    0 < inverseWeight s z :=
  prod_pos fun i _ => div_pos (Real.rpow_pos_of_pos (hz i) _) (Real.Gamma_pos_of_pos (hs i))

theorem minus_posDef (h : (covariance u A).PosSemidef) (z : I → ℝ) :
    (gaussianTest (-1) z u A).PosDef := by
  let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
  have hd : Dᴴ = D := by
    have e : star (fun i => (Real.sqrt (z i) : ℂ)) = fun i => (Real.sqrt (z i) : ℂ) := by
      funext i
      simp
    rw [show D = _ from (rfl : D = Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))),
      Matrix.diagonal_conjTranspose,e]
  have k := h.mul_mul_conjTranspose_same D
  rw [hd] at k
  simp only [gaussianTest,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,sub_neg_eq_add]
  exact Matrix.PosDef.one.add_posSemidef k

theorem minus_det_pos (h : (covariance u A).PosSemidef) (z : I → ℝ) :
    0 < (gaussianTest (-1) z u A).det.re := by
  have he := principal_pos (minus_posDef h z) univ
  rwa [(principal_full _).2] at he

theorem inverse_measurable (s : I → ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :
    Measurable (inverseIntegrand s u A) := by
  let D := fun z : I → ℝ => Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
  have hd : Continuous D := Continuous.matrix_diagonal
    (continuous_pi fun i => Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_apply i)))
  have hmul : Continuous (fun z : I → ℝ => D z * covariance u A * D z) :=
    (hd.matrix_mul continuous_const).matrix_mul hd
  have hc : Continuous (fun z : I → ℝ => gaussianTest (-1) z u A) := by
    change Continuous (fun z : I → ℝ => (1 : Matrix I I ℂ) - ((-1 : ℝ) : ℂ) • (D z * covariance u A * D z))
    exact continuous_const.sub (hmul.const_smul ((-1 : ℝ) : ℂ))
  have hm : Measurable (inverseWeight s) :=
    Finset.measurable_fun_prod (f := fun i (z : I → ℝ) => z i ^ (s i-1) / Real.Gamma (s i))
      univ fun i _ => ((measurable_pi_apply i).pow_const (s i-1)).div_const _
  exact ((Complex.continuous_re.comp hc.matrix_det).measurable.inv.mul hm).ennreal_ofReal

theorem inverse_growth (hu : u.IsHermitian) (hp : phaseCondition (-1) u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hc : (covariance u A).PosSemidef) (hd : (covariance u B).PosSemidef)
    (hs : ∀ i, 0 < s i) :
    inverseMoment s u A ≤ inverseMoment s u B ∧
    (inverseMoment s u A ≠ ∞ → ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j →
      inverseMoment s u A < inverseMoment s u B) := by
  have hm (z : I → ℝ) (hz : z ∈ orthant I) :=
    gaussian_growth hu hp hA hB ha hab (z := z) hz (by norm_num) (minus_posDef hc z)
      (minus_posDef hd z)
  have he := (orthant_open I).measurableSet
  constructor
  · apply setLIntegral_mono' he
    intro z hz
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hm z hz).1 (inverseWeight_pos hs hz).le)
  · intro hf i j hij hu' he'
    have hn : volume (orthant I) ≠ 0 :=
      (IsOpen.measure_pos volume (orthant_open I) ⟨fun _ => 1,fun _ => zero_lt_one⟩).ne'
    apply setLIntegral_strict_mono he hn (inverse_measurable _ _ _) hf
    apply Filter.Eventually.of_forall
    intro z hz
    have hw := inverseWeight_pos (z := z) hs hz
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.mpr (minus_det_pos hd z)) hw)).mpr
      (mul_lt_mul_of_pos_right ((hm z hz).2 i j hij hu' he') hw)

end QuantumImmanantPetz
