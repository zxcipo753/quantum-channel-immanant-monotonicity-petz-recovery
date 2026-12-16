module

public import QuantumImmanantPetz.CubeFactors

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Complete each subnormalized block by a distinct private state.
This operation restores the unit diagonal and leaves off-diagonal
entries unchanged in both overlap domains. -/

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {A : I → Matrix X X ℂ} {a : ℝ}

def privateBlock (i : I) (A : Matrix X X ℂ) :=
  (↑(1-A.trace.re : ℝ) : ℂ) • diagonalState (atom i)

def completedBlocks (A : I → Matrix X X ℂ) (i : I) := direct (A i) (privateBlock i (A i))

def unitDiagonal (B : Matrix I I ℝ) := Matrix.of fun i j => if i = j then 1 else B i j

omit [DecidableEq X] in
theorem privateBlock_psd (i : I) {T : Matrix X X ℂ} (ht : T.trace.re ≤ 1) :
    (privateBlock i T).PosSemidef :=
  (diagonal_psd (atom_law i)).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht))

theorem completed_psd (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace.re ≤ 1)
    (i : I) : (completedBlocks A i).PosSemidef :=
  direct_psd (hp i) (privateBlock_psd i (ht i))

omit [DecidableEq X] in
theorem completed_trace (hp : ∀ i, (A i).PosSemidef) (i : I) :
    (completedBlocks A i).trace = 1 := by
  have h : ((A i).trace.re : ℂ) = (A i).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hp i).trace_nonneg).2
  rw [completedBlocks,direct_trace,privateBlock,Matrix.trace_smul,smul_eq_mul,
    diagonal_trace (atom_law i),mul_one,Complex.ofReal_sub,Complex.ofReal_one,h]
  ring

theorem completed_overlaps (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace.re ≤ 1) :
    quantumArray a (completedBlocks A) = unitDiagonal (quantumArray a A) := by
  apply Matrix.ext
  intro i j
  change qOverlap a (completedBlocks A i) (completedBlocks A j) =
    if i = j then 1 else qOverlap a (A i) (A j)
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,qOverlap_self (completed_psd hp ht i),completed_trace hp,Complex.one_re]
  rw [ite_eq_right e,completedBlocks,completedBlocks,
    qOverlap_direct (hp i) (privateBlock_psd _ (ht i)) (hp j) (privateBlock_psd _ (ht j))]
  have h : qOverlap a (diagonalState (atom i)) (diagonalState (atom j)) = 0 :=
    (diagonal_overlap (atom_law i) (atom_law j) a).trans
      ((atom_overlap ha.1 ha.2 i j).trans (ite_eq_right e))
  apply add_eq_left.mpr
  rw [privateBlock,privateBlock,qOverlap,power_scalar (diagonal_psd (atom_law i)) (sub_nonneg.mpr (ht i)),
    power_scalar (diagonal_psd (atom_law j)) (sub_nonneg.mpr (ht j)),Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,← qOverlap,h,mul_zero,mul_zero]

theorem completed_fidelities (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace.re ≤ 1) :
    fidelityArray (completedBlocks A) = unitDiagonal (fidelityArray A) := by
  apply Matrix.ext
  intro i j
  change fidelity (completedBlocks A i) (completedBlocks A j) =
    if i = j then 1 else fidelity (A i) (A j)
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,fidelity_self (completed_psd hp ht i),completed_trace hp,Complex.one_re]
  have h : fidelity (diagonalState (atom i)) (diagonalState (atom j)) = 0 :=
    (diagonal_fidelity (atom_law i) (atom_law j)).trans
      ((atom_overlap (by norm_num) (by norm_num) i j).trans (ite_eq_right e))
  rw [ite_eq_right e,completedBlocks,completedBlocks,fidelity,
    root_direct (hp i) (privateBlock_psd _ (ht i)),root_direct (hp j) (privateBlock_psd _ (ht j)),
    direct_mul,traceSize_direct]
  change fidelity (A i) (A j) + _ = _
  apply add_eq_left.mpr
  rw [privateBlock,privateBlock,root_scalar (diagonal_psd (atom_law i)) (sub_nonneg.mpr (ht i)),
    root_scalar (diagonal_psd (atom_law j)) (sub_nonneg.mpr (ht j)),Matrix.smul_mul,
    Matrix.mul_smul,traceSize_scale _ (Real.sqrt_nonneg _),traceSize_scale _ (Real.sqrt_nonneg _),
    ← fidelity,h,mul_zero,mul_zero]

theorem completed_upper (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace.re ≤ 1)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (i j : I) :
    unitDiagonal (quantumArray a A) i j ≤ 1 ∧ unitDiagonal (fidelityArray A) i j ≤ 1 := by
  rw [← completed_overlaps ha hp ht,← completed_fidelities hp ht]
  have hi := completed_psd hp ht i
  have hj := completed_psd hp ht j
  exact ⟨qOverlap_le_one hi hj (completed_trace hp i) (completed_trace hp j) ha,
    fidelity_le_one hi hj (completed_trace hp i) (completed_trace hp j)⟩

end QuantumImmanantPetz
