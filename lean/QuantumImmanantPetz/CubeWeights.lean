module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Polynomial weights on the real cube. The sign condition is stable
under adding one to either exponent at any coordinate. -/

open MeasureTheory Filter Topology

def rowCube (J : Type) := Set.Icc (fun _ : J => (-1:ℝ)) (fun _ => 1)

variable {J : Type} [Fintype J] {f g : (J → ℝ) → ℝ}

def cubeWeight (a b : J → ℕ) (x : J → ℝ) :=
  ∏ j, (1+x j)^(a j) * (1-x j)^(b j)

theorem cubeWeight_continuous (a b : J → ℕ) : Continuous (cubeWeight a b) :=
  continuous_finsetProd _ fun j _ =>
    ((continuous_const.add (continuous_apply j)).pow _).mul
      ((continuous_const.sub (continuous_apply j)).pow _)

theorem cubeWeight_nonneg (a b : J → ℕ) {x : J → ℝ} (hx : x ∈ rowCube J) :
    0 ≤ cubeWeight a b x := by
  refine prod_nonneg fun j _ => mul_nonneg (pow_nonneg ?_ _) (pow_nonneg ?_ _)
  · exact neg_le_iff_add_nonneg'.mp (hx.1 j)
  · exact sub_nonneg.mpr (hx.2 j)

theorem cube_compact (J : Type) [Fintype J] : IsCompact (rowCube J) := isCompact_Icc

theorem cube_integrable (hf : Continuous f) (a b : J → ℕ) :
    IntegrableOn (fun x => cubeWeight a b x * f x) (rowCube J) volume :=
  ((cubeWeight_continuous a b).mul hf).continuousOn.integrableOn_compact (cube_compact J)

def weightTest (f : (J → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∀ a b : J → ℕ, (∫ x in rowCube J, cubeWeight a b x * f x) ≤ 0

theorem weightTest.add (hf : weightTest f) (hg : weightTest g) :
    weightTest (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,fun a b => ?_⟩
  simp_rw [mul_add]
  rw [integral_add (cube_integrable hf.1 a b) (cube_integrable hg.1 a b)]
  exact add_nonpos (hf.2 a b) (hg.2 a b)

theorem weightTest.scale (hf : weightTest f) {r : ℝ} (hr : 0 ≤ r) :
    weightTest (fun x => r * f x) := by
  refine ⟨continuous_const.mul hf.1,fun a b => ?_⟩
  simp_rw [mul_left_comm (cubeWeight a b _) r]
  rw [integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (hf.2 a b)

theorem weightTest.sum {K : Type} [Fintype K] {F : K → (J → ℝ) → ℝ}
    (h : ∀ k, weightTest (F k)) : weightTest (fun x => ∑ k, F k x) := by
  refine ⟨continuous_finsetSum _ fun k _ => (h k).1,fun a b => ?_⟩
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (f := fun k x => cubeWeight a b x * F k x)
    (fun k _ => cube_integrable (h k).1 a b)]
  exact sum_nonpos fun k _ => (h k).2 a b

def bump (a : J → ℕ) (i : J) := fun j => a j + if j = i then 1 else 0

theorem cubeWeight_left (a b : J → ℕ) (x : J → ℝ) (i : J) :
    cubeWeight (bump a i) b x = cubeWeight a b x * (1+x i) := by
  have he (j : J) : (1+x j)^(bump a i j) * (1-x j)^(b j) =
      (1+x j)^(a j) * (1-x j)^(b j) * (if j = i then 1+x j else 1) := by
    unfold bump
    split <;> simp only [pow_succ,add_zero] <;> ring
  rw [cubeWeight]
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _),cubeWeight]

theorem cubeWeight_right (a b : J → ℕ) (x : J → ℝ) (i : J) :
    cubeWeight a (bump b i) x = cubeWeight a b x * (1-x i) := by
  have he (j : J) : (1+x j)^(a j) * (1-x j)^(bump b i j) =
      (1+x j)^(a j) * (1-x j)^(b j) * (if j = i then 1-x j else 1) := by
    unfold bump
    split <;> simp only [pow_succ,add_zero] <;> ring
  rw [cubeWeight]
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _),cubeWeight]

theorem weightTest.left (hf : weightTest f) (i : J) :
    weightTest (fun x => (1+x i)*f x) := by
  refine ⟨(continuous_const.add (continuous_apply i)).mul hf.1,fun a b => ?_⟩
  simpa only [cubeWeight_left,mul_assoc] using hf.2 (bump a i) b

theorem weightTest.right (hf : weightTest f) (i : J) :
    weightTest (fun x => (1-x i)*f x) := by
  refine ⟨(continuous_const.sub (continuous_apply i)).mul hf.1,fun a b => ?_⟩
  simpa only [cubeWeight_right,mul_assoc] using hf.2 a (bump b i)

end QuantumImmanantPetz
