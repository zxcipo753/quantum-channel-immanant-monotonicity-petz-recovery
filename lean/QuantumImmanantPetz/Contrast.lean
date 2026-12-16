module

public import QuantumImmanantPetz.PureStates

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem traceSize_test (A : Matrix X X ℂ) {U : Matrix X X ℂ} (hu : contractive U) :
    |(A*U).trace.re| ≤ traceSize A := by
  have h : BddAbove {r : ℝ | ∃ V : Matrix X X ℂ, contractive V ∧ r = |(A*V).trace.re|} := by
    refine ⟨Real.sqrt (hs A * hs (1 : Matrix X X ℂ)), ?_⟩
    rintro r ⟨V,hv,rfl⟩
    have e := hs_pair Aᴴ V
    rw [Matrix.conjTranspose_conjTranspose,hs_adjoint] at e
    have p := hs_contract hv (1 : Matrix X X ℂ)
    rw [Matrix.mul_one] at p
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact e.trans (mul_le_mul_of_nonneg_left p (hs_nonneg A))
  exact le_csSup h ⟨U,hu,rfl⟩

theorem column_contraction {U : Matrix (Fin 3) (Fin 3) ℂ} (hu : contractive U) :
    (U 0 2).re + (U 1 2).re ≤ 3/2 := by
  have h := (Complex.nonneg_iff.mp (hu.1.diag_nonneg (i := 2))).1
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,Fin.sum_univ_three] at h
  simp only [Matrix.conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.sub_re,Complex.one_re,Complex.add_re,Complex.ofReal_re] at h
  linarith only [h,Complex.normSq_nonneg (U 2 2), Complex.re_sq_le_normSq (U 0 2),
    Complex.re_sq_le_normSq (U 1 2), sq_nonneg ((U 0 2).re - 3/4), sq_nonneg ((U 1 2).re - 3/4)]

theorem row_contraction {U : Matrix (Fin 3) (Fin 3) ℂ} (hu : contractive U) :
    (U 2 0).re + (U 2 1).re ≤ 3/2 := by
  simpa only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re] using
    column_contraction hu.adjoint

def exchange : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

theorem exchange_test : contractive exchange := by
  have e : exchangeᴴ = exchange := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exchange,Matrix.conjTranspose_apply]
  have h : exchange * exchange = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exchange,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_four]
  rw [contractive,e,h,sub_self]
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩

def fourContrast (v : Fin 4 → ℝ) := v 0 - v 1 + v 2 - v 3

set_option maxHeartbeats 1600000 in
theorem contrast_in (c t : ℝ) :
    fourContrast (fun i => (tiltStates c t i * exchange).trace.re) = 8*c*t := by
  norm_num [fourContrast, tiltStates, ray, tiltIn, exchange, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_four,Complex.mul_re]
  ring

set_option maxHeartbeats 1600000 in
theorem contrast_out {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hu : contractive U) :
    fourContrast (fun i => (push forgetFlag (tiltStates c t i) * U).trace.re) ≤ 6*c*t := by
  have e : fourContrast (fun i => (push forgetFlag (tiltStates c t i) * U).trace.re) =
      2*c*t * ((U 0 2).re + (U 1 2).re + ((U 2 0).re + (U 2 1).re)) := by
    simp only [tiltStates,forgetFlag_push]
    norm_num [fourContrast,ray,tiltOut,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Complex.mul_re]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (column_contraction hu) (row_contraction hu))
    (mul_nonneg hc ht)]

theorem tilt_obstruction {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) {F : Type} [Fintype F]
    {R : F → Matrix (Fin 4) (Fin 3) ℂ} (hr : TP R) :
    ∃ i, c*t/2 ≤ traceSize (push R (push forgetFlag (tiltStates c t i)) - tiltStates c t i) := by
  let s := fun i => (tiltStates c t i * exchange).trace.re
  let v := fun i => (push forgetFlag (tiltStates c t i) * pull R exchange).trace.re
  have hs : fourContrast s = 8*c*t := contrast_in c t
  have hv : fourContrast v ≤ 6*c*t := contrast_out hc ht (pull_contractive hr exchange_test)
  by_contra! h
  have e (i : Fin 4) : -(c*t/2) < v i - s i ∧ v i - s i < c*t/2 := by
    have p := (traceSize_test _ exchange_test).trans_lt (h i)
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,← pull_trace] at p
    exact abs_lt.mp p
  unfold fourContrast at hs hv
  linarith only [hs,hv,(e 0).1,(e 1).2,(e 2).1,(e 3).2]

end QuantumImmanantPetz
