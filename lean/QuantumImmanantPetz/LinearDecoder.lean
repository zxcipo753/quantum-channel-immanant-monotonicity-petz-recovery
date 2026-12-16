module

public import QuantumImmanantPetz.OptimalTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y J E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J] [Fintype E]

theorem state_linear_error {U W : Matrix J Y ℂ} {A : Matrix Y Y ℂ} (hu : shortMap U)
    (hw : shortMap W) (ha : A.PosSemidef) :
    traceSize (U*A*Uᴴ-W*A*Wᴴ) ≤ 2*nuclear (W*A-U*A) := by
  let M := W*A-U*A
  have e : W*A*Wᴴ-U*A*Uᴴ = M*Wᴴ + U*Mᴴ := by
    unfold M
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      ha.isHermitian.eq,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc U A,
      ← Matrix.mul_assoc U A]
    abel
  have k := nuclear_add (M*Wᴴ) (U*Mᴴ)
  have he : nuclear (W*A*Wᴴ-U*A*Uᴴ) ≤ 2*nuclear M := by
    rw [e,two_mul]
    exact k.trans (add_le_add (nuclear_right M hw.adjoint)
      ((nuclear_left hu Mᴴ).trans_eq (nuclear_star M)))
  rw [nuclear_square] at he
  have hh : U*A*Uᴴ-W*A*Wᴴ = (-1 : ℂ) • (W*A*Wᴴ-U*A*Uᴴ) := by
    rw [neg_one_smul,neg_sub]
  apply traceSize_le
  intro T ht
  rw [hh,neg_one_smul,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,abs_neg]
  exact (traceSize_test _ ht).trans he

def finishMap (x : X) (U : Matrix (E × X) Y ℂ) : E ⊕ Y → Matrix X Y ℂ :=
  Sum.elim (slice U) (fun y => eraseTo x y * root (1-Uᴴ*U))

theorem finish_tp (x : X) [DecidableEq E] {U : Matrix (E × X) Y ℂ} (hu : shortMap U) :
    TP (finishMap x U) := by
  let Q := root (1-Uᴴ*U)
  rw [TP,Fintype.sum_sum_type]
  change (∑ e, (slice U e)ᴴ * slice U e) +
    (∑ y, (eraseTo x y * Q)ᴴ * (eraseTo x y * Q)) = 1
  rw [slice_gram]
  have h (y : Y) : (eraseTo x y * Q)ᴴ * (eraseTo x y * Q) =
      Q * ((eraseTo x y)ᴴ * eraseTo x y) * Q := by
    rw [Matrix.conjTranspose_mul,show Qᴴ = Q from root_star hu.1]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,
    show ∑ y : Y, (eraseTo x y)ᴴ*eraseTo x y = 1 from eraseTo_tp x,Matrix.mul_one,
    show Q*Q = _ from root_sq hu.1]
  abel

def discard (E X : Type) [DecidableEq E] [DecidableEq X] :=
  slice (1 : Matrix (E × X) (E × X) ℂ)

variable [DecidableEq E]

theorem discard_tp (E X : Type) [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] :
    TP (discard E X) := by
  rw [TP,discard,slice_gram,Matrix.conjTranspose_one,Matrix.one_mul]

omit [DecidableEq Y] in
theorem discard_push (U : Matrix (E × X) Y ℂ) (A : Matrix Y Y ℂ) :
    push (discard E X) (U*A*Uᴴ) = push (slice U) A := by
  have e (i : E) : discard E X i * U = slice U i := by
    rw [discard,slice_mul,Matrix.one_mul]
  rw [push,push]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc,← Matrix.conjTranspose_mul,e]

theorem finish_error (x : X) {A : Matrix Y Y ℂ} {B : Matrix X X ℂ}
    (ha : A.PosSemidef) (ht : A.trace = B.trace)
    {U W : Matrix (E × X) Y ℂ} (hu : shortMap U) (hw : shortMap W)
    (he : push (discard E X) (W*A*Wᴴ) = B) :
    traceSize (push (finishMap x U) A - B) ≤ 4*nuclear (W*A-U*A) := by
  let C := push (discard E X) (U*A*Uᴴ)
  let P := push (finishMap x U) A
  have h : traceSize (C-B) ≤ 2*nuclear (W*A-U*A) := by
    rw [← he]
    exact (push_traceSize (discard_tp E X) _ _).trans (state_linear_error hu hw ha)
  have hp : (P-C).PosSemidef := by
    unfold P C
    rw [discard_push,push,Fintype.sum_sum_type]
    let R := fun y => eraseTo x y * root (1-Uᴴ*U)
    change (push (slice U) A + push R A - push (slice U) A).PosSemidef
    rw [add_sub_cancel_left]
    exact push_psd R ha
  have hk : traceSize (P-C) ≤ traceSize (C-B) := by
    rw [traceSize_positive hp, Matrix.trace_sub,show P.trace = B.trace from
      (push_trace (finish_tp x hu) A).trans ht,Complex.sub_re]
    have h₁ : contractive (1 : Matrix X X ℂ) :=
      iso_short (by rw [Matrix.conjTranspose_one,Matrix.one_mul])
    have h₂ := traceSize_test (C-B) h₁
    rw [Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,abs_sub_comm] at h₂
    exact (le_abs_self _).trans h₂
  have hh := nuclear_add (P-C) (C-B)
  rw [sub_add_sub_cancel,nuclear_square,nuclear_square,nuclear_square] at hh
  change traceSize (P-B) ≤ _
  linarith only [hh,hk,h]

end QuantumImmanantPetz
