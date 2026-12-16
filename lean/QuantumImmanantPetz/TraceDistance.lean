module

public import QuantumImmanantPetz.SquareRoots

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Dual characterization of the trace norm. Both defect matrices
are included in the unit ball, making the adjoint operation explicit. -/

variable {J X Y E F : Type}

def traceSize [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : ℝ :=
  sSup {r : ℝ | ∃ U : Matrix X X ℂ, contractive U ∧ r = |(A*U).trace.re|}

theorem traceSize_nonneg [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : 0 ≤ traceSize A := by
  apply Real.sSup_nonneg
  rintro _ ⟨U, _, rfl⟩
  exact abs_nonneg _

theorem traceSize_le [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} {c : ℝ}
    (h : ∀ U : Matrix X X ℂ, contractive U → |(A*U).trace.re| ≤ c) : traceSize A ≤ c := by
  refine csSup_le ⟨_, 0, ?_, rfl⟩ ?_
  · simp only [contractive, Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero]
    exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩
  · rintro _ ⟨U, hu, rfl⟩
    exact h U hu

variable [Fintype X] [Fintype Y] [Fintype E] [Fintype J]

theorem hs_adjoint (P : Matrix X Y ℂ) : hs Pᴴ = hs P := by
  rw [hs, hs, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem hs_contract [DecidableEq X] {U : Matrix X X ℂ} (hu : contractive U) (P : Matrix X Y ℂ) :
    hs (U*P) ≤ hs P := by
  have h := (hu.1.conjTranspose_mul_mul_same P).trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub,
    ← Matrix.mul_assoc Pᴴ, Matrix.mul_assoc (Pᴴ * Uᴴ)] at h
  rw [hs, Matrix.conjTranspose_mul]
  exact sub_nonneg.mp (Complex.nonneg_iff.mp h).1

theorem pull_contractive [DecidableEq X] [DecidableEq Y] {V : E → Matrix Y X ℂ}
    (hv : TP V) {U : Matrix Y Y ℂ} (hu : contractive U) : contractive (pull V U) := by
  have aux (Z : Matrix Y Y ℂ) (hz : (1 - Zᴴ * Z).PosSemidef) :
      (1 - (pull V Z)ᴴ * pull V Z).PosSemidef := by
    have h₁ : (pull V (1-Zᴴ * Z)).PosSemidef :=
      Matrix.posSemidef_sum _ fun e _ => hz.conjTranspose_mul_mul_same (V e)
    have h₂ : (pull V (Zᴴ * Z) - (pull V Z)ᴴ * pull V Z).PosSemidef := by
      rw [compression_defect hv]
      exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _
    rw [pull_sub, pull_one hv] at h₁
    simpa only [sub_add_sub_cancel] using h₁.add h₂
  have h := aux Uᴴ hu.adjoint.1
  rw [pull_adjoint, Matrix.conjTranspose_conjTranspose] at h
  exact ⟨aux U hu.1, h⟩

theorem purification_test [DecidableEq X] {U : Matrix X X ℂ} (hu : contractive U)
    (P Q : Matrix X Y ℂ) {w : ℝ} (hp : hs P = w) (hq : hs Q = w) :
    (((P*Pᴴ-Q*Qᴴ)*U).trace.re)^2 ≤ 4*w*hs (P-Q) := by
  let D := P-Q
  have el : ((P*Pᴴ-Q*Qᴴ)*U).trace.re =
      ((Uᴴ * P)ᴴ * D).trace.re + ((U*Q)ᴴ * D).trace.re := by
    have e : P*Pᴴ-Q*Qᴴ = D*Pᴴ + Q*Dᴴ := by
      unfold D
      rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
      abel
    have r : (Q*Dᴴ*U).trace.re = ((U*Q)ᴴ*D).trace.re := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (U*Q)]
      have c := Matrix.trace_conjTranspose (Dᴴ*(U*Q))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at c
      rw [c, Complex.star_def, Complex.conj_re]
    rw [e, Matrix.add_mul, Matrix.trace_add, Complex.add_re, r, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc D,
      Matrix.trace_mul_comm D]
  have h (Z : Matrix X Y ℂ) (hz : hs Z ≤ w) : (Zᴴ * D).trace.re^2 ≤ w*hs D :=
    (hs_pair Z D).trans (mul_le_mul_of_nonneg_right hz (hs_nonneg D))
  rw [el]
  change _ ≤ 4*w*hs D
  linarith only [h _ ((hs_contract hu.adjoint P).trans_eq hp), h _ ((hs_contract hu Q).trans_eq hq),
    sq_nonneg (((Uᴴ*P)ᴴ * D).trace.re - ((U*Q)ᴴ * D).trace.re)]

theorem purification_error [DecidableEq J] [DecidableEq X] {R : E → Matrix X J ℂ}
    (hr : TP R) (P Q : Matrix J Y ℂ) {w : ℝ} (hp : hs P = w) (hq : hs Q = w) :
    traceSize (push R (P*Pᴴ) - push R (Q*Qᴴ)) ^ 2 ≤ 4*w*hs (P-Q) := by
  have hw := (hs_nonneg P).trans_eq hp
  rw [← Real.le_sqrt (traceSize_nonneg _) (mul_nonneg (by positivity) (hs_nonneg _))]
  apply traceSize_le
  intro U hu
  rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg (by positivity) (hs_nonneg _)), sq_abs,
    ← push_difference, ← pull_trace]
  exact purification_test (pull_contractive hr hu) P Q hp hq

def composeChannel (R : E → Matrix X J ℂ) (S : F → Matrix J Y ℂ) (u : F × E) : Matrix X Y ℂ :=
  R u.2 * S u.1

omit [Fintype Y] in
theorem compose_tp [Fintype F] [DecidableEq J] [DecidableEq Y] {R : E → Matrix X J ℂ}
    {S : F → Matrix J Y ℂ} (hr : TP R) (hs' : TP S) : TP (composeChannel R S) := by
  rw [TP, Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun f _ => ?_) (show ∑ f, (S f)ᴴ * S f = 1 from hs')
  simp only [composeChannel, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, show ∑ e, (R e)ᴴ * R e = 1 from hr, Matrix.one_mul]

omit [Fintype X] in
theorem push_compose [Fintype F] (R : E → Matrix X J ℂ) (S : F → Matrix J Y ℂ)
    (A : Matrix Y Y ℂ) : push (composeChannel R S) A = push R (push S A) := by
  rw [push, Fintype.sum_prod_type, sum_comm]
  simp only [composeChannel, push, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

end QuantumImmanantPetz
