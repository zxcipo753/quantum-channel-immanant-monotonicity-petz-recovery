module

public import QuantumImmanantPetz.DenseTests
public import QuantumImmanantPetz.FidelityCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open scoped Matrix.Norms.L2Operator

variable {I X : Type} [Fintype X] [DecidableEq X]

def rowState (Z : Matrix X X ℂ) : Matrix X X ℂ :=
  (↑((max (1/2:ℝ) (hs Z))⁻¹) : ℂ) • (Zᴴ*Z)

def largeFactors (I X : Type) [Fintype X] : Set (I → Matrix X X ℂ) :=
  ⋂ i, {Z | 1/2 < hs (Z i)}

omit [DecidableEq X] in
theorem hs_continuous : Continuous (hs (X := X) (Y := X)) := by
  have h : Continuous (fun Z : Matrix X X ℂ => Z) := continuous_id
  exact Complex.continuous_re.comp (h.matrix_conjTranspose.matrix_mul h).matrix_trace

omit [DecidableEq X] in
theorem rowState_psd (Z : Matrix X X ℂ) : (rowState Z).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self Z).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr ((hs_nonneg Z).trans (le_max_right _ _))))

omit [DecidableEq X] in
theorem rowState_trace {Z : Matrix X X ℂ} (h : 1/2 < hs Z) : (rowState Z).trace = 1 := by
  have e : (Zᴴ*Z).trace = (hs Z : ℂ) :=
    Complex.ext rfl ((Complex.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg).2.symm.trans
        (Complex.ofReal_im _).symm)
  have hp : 0 < hs Z := lt_trans (by norm_num) h
  rw [rowState,max_eq_right h.le,Matrix.trace_smul,smul_eq_mul,e,← Complex.ofReal_mul,
    inv_mul_cancel₀ hp.ne',Complex.ofReal_one]

omit [DecidableEq X] in
theorem rowState_continuous : Continuous (rowState (X := X)) := by
  have h : Continuous (fun Z : Matrix X X ℂ => Z) := continuous_id
  have hp : Continuous (fun Z : Matrix X X ℂ => (max (1/2:ℝ) (hs Z))⁻¹) :=
    (continuous_const.max hs_continuous).inv₀ fun _ =>
      (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)).ne'
  exact (Complex.continuous_ofReal.comp hp).smul (h.matrix_conjTranspose.matrix_mul h)

omit [DecidableEq X] in
theorem large_open [Fintype I] : IsOpen (largeFactors I X) := by
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const (hs_continuous.comp (continuous_apply i))

theorem normalized_root {A : Matrix X X ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    1/2 < hs (root A) ∧ rowState (root A) = A := by
  have e : hs (root A) = 1 := by rw [hs,root_star ha,root_sq ha,ht,Complex.one_re]
  rw [rowState,e,max_eq_right (by norm_num : (1/2:ℝ) ≤ 1),root_star ha,root_sq ha]
  norm_num

theorem positive_power_continuous {D : Type} [TopologicalSpace D]
    {F : D → Matrix X X ℂ} (hf : Continuous F) (h : ∀ x, (F x).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun z => cfc (fun x : ℝ => x^r) (F z)) :=
  Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (p := IsSelfAdjoint) (fun x : ℝ => x^r)
    Filter.univ_mem hf (fun z => (h z).isHermitian.eq) (Real.continuous_rpow_const hr).continuousOn

theorem root_continuous {D : Type} [TopologicalSpace D]
    {F : D → Matrix X X ℂ} (hf : Continuous F) (h : ∀ x, (F x).PosSemidef) :
    Continuous (fun z => root (F z)) := by
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  simp only [root,e]
  exact positive_power_continuous hf h (by norm_num)

theorem gram_overlap_continuous {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun W : I → Matrix X X ℂ => quantumArray a (fun i => rowState (W i))) := by
  apply continuous_matrix
  intro i j
  have hh (k : I) : Continuous (fun W : I → Matrix X X ℂ => rowState (W k)) :=
    rowState_continuous.comp (continuous_apply k)
  have hi := positive_power_continuous (hh i) (fun _ => rowState_psd _) h.1.le
  have hj := positive_power_continuous (hh j) (fun _ => rowState_psd _) (sub_nonneg.mpr h.2.le)
  exact Complex.continuous_re.comp (hi.matrix_mul hj).matrix_trace

theorem gram_fidelity_continuous :
    Continuous (fun W : I → Matrix X X ℂ => fidelityArray (fun i => rowState (W i))) := by
  apply continuous_matrix
  intro i j
  have hh (k : I) : Continuous (fun W : I → Matrix X X ℂ => root (rowState (W k))) :=
    root_continuous (rowState_continuous.comp (continuous_apply k)) (fun _ => rowState_psd _)
  have h := (hh i).matrix_mul (hh j)
  simp only [fidelityArray,Matrix.of_apply,fidelity,trace_formula]
  exact Complex.continuous_re.comp (root_continuous (h.matrix_conjTranspose.matrix_mul h)
    (fun _ => Matrix.posSemidef_conjTranspose_mul_self _)).matrix_trace

end QuantumImmanantPetz
