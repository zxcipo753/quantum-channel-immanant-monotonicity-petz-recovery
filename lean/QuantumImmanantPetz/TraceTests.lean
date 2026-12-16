module

public import QuantumImmanantPetz.Residual

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

def hs (Z : Matrix Y X ℂ) : ℝ := (Zᴴ * Z).trace.re

theorem hs_nonneg (Z : Matrix Y X ℂ) : 0 ≤ hs Z :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg).1

theorem hs_sum (Z : Matrix Y X ℂ) :
    hs Z = ∑ i, ∑ j, Complex.normSq (Z j i) := by
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]

theorem hs_pair (U Z : Matrix Y X ℂ) : (Uᴴ * Z).trace.re ^ 2 ≤ hs U * hs Z := by
  rw [hs_sum, hs_sum, Matrix.trace, Complex.re_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) ?_
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Complex.normSq_nonneg _)
    (fun _ _ => Complex.normSq_nonneg _) ?_
  intro j _
  rw [pow_two]
  refine (Complex.re_sq_le_normSq _).trans ?_
  rw [Complex.normSq_mul, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]

theorem dual_pair [DecidableEq X] {A : Matrix X X ℂ} (ha : A.PosSemidef)
    (U Z : Matrix Y X ℂ) :
    (Z * A * Uᴴ).trace.re ^ 2 ≤ charge A U * charge A Z := by
  have h (W : Matrix Y X ℂ) : hs (W * root A) = charge A W := by
    rw [hs, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, root_star ha,
      ← Matrix.mul_assoc, Matrix.mul_assoc W, root_sq ha, Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm]
    rfl
  have e := hs_pair (U * root A) (Z * root A)
  rw [h, h, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, root_star ha,
    ← Matrix.mul_assoc, Matrix.mul_assoc Z, root_sq ha] at e
  exact e

variable [DecidableEq Y]

def contractive (U : Matrix Y Y ℂ) : Prop := (1 - Uᴴ * U).PosSemidef ∧ (1 - U * Uᴴ).PosSemidef

theorem contractive.adjoint {U : Matrix Y Y ℂ} (h : contractive U) : contractive Uᴴ := by
  rw [contractive, Matrix.conjTranspose_conjTranspose]
  exact h.symm

theorem charge_le_trace {A : Matrix Y Y ℂ} (ha : A.PosSemidef) {U : Matrix Y Y ℂ}
    (h : (1 - Uᴴ * U).PosSemidef) : charge A U ≤ A.trace.re := by
  have hn := (h.mul_mul_conjTranspose_same (root A)).trace_nonneg
  rw [Matrix.trace_mul_cycle, root_star ha, root_sq ha, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub] at hn
  exact sub_nonneg.mp (Complex.nonneg_iff.mp hn).1

omit [DecidableEq Y] in
theorem charge_sum (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) (U : Matrix Y Y ℂ) :
    ∑ e, charge A (U * V e) = charge (push V A) U := by
  rw [charge, ← pull_trace]
  simp only [charge, pull, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq Y] in
theorem test_pair {V : E → Matrix Y X ℂ}
    {A : Matrix X X ℂ} (ha : A.PosSemidef)
    {U : Matrix Y Y ℂ} (hx : charge (push V A) Uᴴ ≤ 1) (Z : Matrix Y Y ℂ) (L : Matrix X X ℂ) :
    ((Z * push V A - push V (L*A)) * U).trace.re ^ 2 ≤ penalty A V Z L := by
  let J := fun e => Z * V e - V e * L
  have h (e : E) : (J e * A * (Uᴴ * V e)ᴴ).trace =
      ((Z * (V e * A * (V e)ᴴ) - V e * (L*A) * (V e)ᴴ) * U).trace := by
    simp only [J, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_assoc]
  have he : ((Z * push V A - push V (L*A)) * U).trace.re =
      ∑ e, (J e * A * (Uᴴ * V e)ᴴ).trace.re := by
    simp_rw [h]
    rw [push, push, Matrix.mul_sum, ← sum_sub_distrib, Matrix.sum_mul,
      Matrix.trace_sum, Complex.re_sum]
  rw [he]
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun e _ => charge_nonneg ha (Uᴴ * V e)) (fun e _ => charge_nonneg ha (J e))
    (fun e _ => dual_pair ha (Uᴴ * V e) (J e))
  rw [charge_sum] at hs
  exact hs.trans (mul_le_of_le_one_left (sum_nonneg fun e _ => charge_nonneg ha (J e)) hx)

end QuantumImmanantPetz
