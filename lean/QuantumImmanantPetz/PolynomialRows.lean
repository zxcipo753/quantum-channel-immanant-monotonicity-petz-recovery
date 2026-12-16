module

public import QuantumImmanantPetz.PrivateBlocks

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Pointwise comparison of the arithmetic rows with the exact
derivative tests on all subnormalized geometric blocks. -/

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [DecidableEq X]
    {H : Subgroup (Perm I)} {a b : ℝ} {c : H → ℝ}

def approxB (a : ℝ) (m : ℕ) (A : I → Matrix X X ℂ) :=
  unitDiagonal (Matrix.of fun i j => overlapApprox a m (A i) (A j))

def approxF (m : ℕ) (A : I → Matrix X X ℂ) :=
  unitDiagonal (Matrix.of fun i j => fidelityApprox m (A i) (A j))

theorem matrixApprox_continuous (a : ℝ) (m : ℕ) : Continuous (matrixApprox (X := X) a m) := by
  unfold matrixApprox
  refine continuous_finsetSum _ fun j _ => ?_
  exact Continuous.const_smul
    (continuous_const.sub ((continuous_const.sub (continuous_id : Continuous fun T : Matrix X X ℂ => T)).pow (j+1)))
    (binomialWeight a j : ℂ)

variable {A : (J → ℝ) → I → Matrix X X ℂ}

omit [Fintype I] [Fintype J] in
theorem approxB_continuous (h : ∀ i, Continuous fun x => A x i) (a : ℝ) (m : ℕ) :
    Continuous (fun x => approxB a m (A x)) := by
  apply continuous_matrix
  intro i j
  simp only [approxB,unitDiagonal,Matrix.of_apply]
  by_cases e : i = j
  · simp only [ite_eq_left e,continuous_const]
  simp only [ite_eq_right e]
  exact Complex.continuous_re.comp (((matrixApprox_continuous _ _).comp (h i)).matrix_mul
    ((matrixApprox_continuous _ _).comp (h j))).matrix_trace

omit [Fintype I] [Fintype J] in
theorem approxF_continuous (h : ∀ i, Continuous fun x => A x i) (m : ℕ) :
    Continuous (fun x => approxF m (A x)) := by
  apply continuous_matrix
  intro i j
  simp only [approxF,unitDiagonal,Matrix.of_apply]
  by_cases e : i = j
  · simp only [ite_eq_left e,continuous_const]
  simp only [ite_eq_right e]
  exact Complex.continuous_re.comp
    ((matrixApprox_continuous _ _).comp ((h i).matrix_mul (h j))).matrix_trace

theorem approximation_B_rows (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : ∑ g, |c g| ≤ b) (h : ∀ i, Continuous fun x => A x i)
    (hp : ∀ x ∈ rowCube J, ∀ i, (A x i).PosSemidef ∧ (A x i).trace.re ≤ 1) :
    arithmeticTest a c b (overlapAllowance X a) (fun m x => approxB a m (A x)) ↔
    ∀ x ∈ rowCube J, localSigns a c (unitDiagonal (quantumArray a (A x))) := by
  refine arithmetic_iff hb (overlap_allowance_limit X ha) (approxB_continuous h a) ?_
  intro m x hx
  have h₁ (i : I) := (hp x hx i).1
  have h₂ (i : I) := (hp x hx i).2
  have hδ : 0 ≤ overlapAllowance X a m :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (remainder_pos ha _).le
      (remainder_pos (show 1-a ∈ Set.Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩) _).le)
  refine ⟨hδ,fun i j => ?_⟩
  have hu := (completed_upper h₁ h₂ ha i j).1
  by_cases e : i = j
  · simp [approxB,unitDiagonal,e,hδ]
  obtain ⟨hn,hl,hr⟩ := overlap_error ha (h₁ i) (h₁ j) (h₂ i) (h₂ j) m
  simp only [unitDiagonal,Matrix.of_apply,ite_eq_right e] at hu
  simp only [approxB,unitDiagonal,Matrix.of_apply,ite_eq_right e]
  exact ⟨hn,sub_nonneg.mp hl,hu,hr⟩

theorem approximation_F_rows (hb : ∑ g, |c g| ≤ b) (h : ∀ i, Continuous fun x => A x i)
    (hp : ∀ x ∈ rowCube J, ∀ i, (A x i).PosSemidef ∧ (A x i).trace.re ≤ 1) :
    arithmeticTest (1/2) c b (fidelityAllowance X) (fun m x => approxF m (A x)) ↔
    ∀ x ∈ rowCube J, localSigns (1/2) c (unitDiagonal (fidelityArray (A x))) := by
  refine arithmetic_iff hb (fidelity_allowance_limit X) (approxF_continuous h) ?_
  intro m x hx
  have h₁ (i : I) := (hp x hx i).1
  have h₂ (i : I) := (hp x hx i).2
  have ha : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hδ : 0 ≤ fidelityAllowance X m :=
    mul_nonneg (Nat.cast_nonneg _) (remainder_pos ha _).le
  refine ⟨hδ,fun i j => ?_⟩
  have hu := (completed_upper h₁ h₂ ha i j).2
  by_cases e : i = j
  · simp [approxF,unitDiagonal,e,hδ]
  obtain ⟨hn,hl,hr⟩ := fidelity_error (h₁ i) (h₁ j) (h₂ i) (h₂ j) m
  simp only [unitDiagonal,Matrix.of_apply,ite_eq_right e] at hu
  simp only [approxF,unitDiagonal,Matrix.of_apply,ite_eq_right e]
  exact ⟨hn,sub_nonneg.mp hl,hu,hr⟩

def cubeBlocks (l : ℕ) (x : I × X × X × Bool → ℝ) (i : I) :=
  geoBlock l (cubeFactor x i)

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem cubeBlocks_continuous (l : ℕ) (i : I) :
    Continuous (fun x : I × X × X × Bool → ℝ => cubeBlocks l x i) :=
  (geo_continuous _).comp (cubeFactor_continuous _)

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem cubeBlocks_control [Nonempty X] (l : ℕ) (x : I × X × X × Bool → ℝ)
    (hx : x ∈ rowCube _) (i : I) :
    (cubeBlocks l x i).PosSemidef ∧ (cubeBlocks l x i).trace.re ≤ 1 :=
  geo_substate l ((cubeFactor_mass hx i).trans (by norm_num))

end QuantumImmanantPetz
