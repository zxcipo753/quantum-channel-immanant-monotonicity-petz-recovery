module

public import QuantumImmanantPetz.BinaryTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {Y J X E : Type} [Fintype Y] [Fintype J] [Fintype X] [Fintype E]

theorem corr_identity (U : Matrix J Y ℂ) (W : Matrix Y Y ℂ) (Q : Matrix J Y ℂ)
    (K : Matrix J J ℂ) :
    let F := U*W-Q
    ((U*W*(U*W)ᴴ-Q*Qᴴ)*K).trace.re =
      corr W F (Uᴴ*K) + corr W F (Uᴴ*Kᴴ) - (F*Fᴴ*K).trace.re := by
  intro F
  let P := U*W
  have e : P*Pᴴ-Q*Qᴴ = F*Pᴴ+P*Fᴴ-F*Fᴴ := by
    change _ = (P-Q)*Pᴴ+P*(P-Q)ᴴ-(P-Q)*(P-Q)ᴴ
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h₁ (B : Matrix J J ℂ) : (F*Pᴴ*B).trace.re = corr W F (Uᴴ*B) := by
    rw [corr_cycle]
    unfold P
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc (F*Wᴴ)]
  have h₂ : (P*Fᴴ*K).trace.re = corr W F (Uᴴ*Kᴴ) := by
    rw [← h₁,Matrix.trace_mul_cycle,Matrix.trace_mul_comm (K*P),real_trace_swap,
      Matrix.conjTranspose_mul,Matrix.trace_mul_comm,Matrix.mul_assoc]
  change ((P*Pᴴ-Q*Qᴴ)*K).trace.re = _
  rw [e, Matrix.sub_mul,Matrix.add_mul,Matrix.trace_sub,Matrix.trace_add,
    Complex.sub_re,Complex.add_re,h₁,h₂]

variable [DecidableEq Y] [DecidableEq J]

theorem binary_column_error {U : Matrix J Y ℂ} {S H : Matrix Y Y ℂ}
    {W : Matrix Y (Fin 2 × Y) ℂ} {Z : Matrix J (Fin 2 × Y) ℂ}
    {d k : ℝ} (hu : Uᴴ*U = 1) (he : (U*W-Z)*Wᴴ = U*S)
    (hf : hs (U*W-Z) ≤ d) (hs' : traceSize S ≤ 2*d) (hh : contractive H)
    (hp : hs (cols W 0-H*cols W 0) + hs (cols W 1+H*cols W 1) ≤ 4*k) (i : Fin 2) :
    let P := U*cols W i
    let Q := cols Z i
    traceSize (P*Pᴴ-Q*Qᴴ) ≤ 5*d + 2*Real.sqrt (d*k) := by
  intro P Q
  let F := U*W-Z
  have hfi : hs (cols F i) ≤ d := by
    have h : hs (cols F 0) + hs (cols F 1) ≤ d := (hs_two F).trans_le hf
    fin_cases i
    · exact (le_add_of_nonneg_right (hs_nonneg _)).trans h
    · exact (le_add_of_nonneg_left (hs_nonneg _)).trans h
  apply traceSize_le
  intro K hK
  have hc (A : Matrix J J ℂ) (hA : contractive A) :
      |corr (cols W i) (cols F i) (Uᴴ*A)| ≤ 2*d + Real.sqrt (d*k) :=
    corr_separate hu he ((iso_short hu).adjoint.comp (show shortMap A from hA)) hh hf hs' hp i
  have hm := traceSize_test (cols F i*(cols F i)ᴴ) hK
  rw [traceSize_positive (Matrix.posSemidef_self_mul_conjTranspose _),
    Matrix.trace_mul_comm (cols F i)] at hm
  change _ ≤ hs (cols F i) at hm
  unfold P Q
  rw [corr_identity]
  change |corr (cols W i) (cols F i) (Uᴴ*K) + corr (cols W i) (cols F i) (Uᴴ*Kᴴ) -
    (cols F i*(cols F i)ᴴ*K).trace.re| ≤ _
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hc K hK) (hc Kᴴ hK.adjoint))) (hm.trans hfi)).trans ?_)
  exact le_of_eq (by ring)

variable [DecidableEq X]

omit [DecidableEq Y] in
theorem push_traceSize {R : E → Matrix X J ℂ} (hr : TP R) (A B : Matrix J J ℂ) :
    traceSize (push R A - push R B) ≤ traceSize (A-B) := by
  apply traceSize_le
  intro K hK
  rw [← push_difference,← pull_trace]
  exact traceSize_test _ (pull_contractive hr hK)

omit [Fintype Y] [DecidableEq X] in
theorem restrict_tp {R : E → Matrix X J ℂ} (hr : TP R) {U : Matrix J Y ℂ}
    (hu : Uᴴ*U = 1) : TP (fun e => R e * U) := by
  unfold TP
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, show ∑ e, (R e)ᴴ*R e = 1 from hr,Matrix.one_mul,hu]

omit [Fintype X] [DecidableEq X] [DecidableEq J] [DecidableEq Y] in
theorem push_restrict (R : E → Matrix X J ℂ) (U : Matrix J Y ℂ) (W : Matrix Y Y ℂ) :
    push (fun e => R e*U) (W*Wᴴ) = push R (U*W*(U*W)ᴴ) := by
  simp only [push,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumImmanantPetz
