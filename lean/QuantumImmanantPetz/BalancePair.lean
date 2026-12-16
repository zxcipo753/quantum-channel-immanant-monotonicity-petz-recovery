module

public import QuantumImmanantPetz.WeightedTest

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] {A B U V : Matrix X X ℂ}

def sandwich (A U : Matrix X X ℂ) := root A * U * root A

theorem sandwich_star (ha : A.PosSemidef) (U : Matrix X X ℂ) :
    (sandwich A U)ᴴ = sandwich A Uᴴ := by
  unfold sandwich
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star ha,← Matrix.mul_assoc]

theorem sandwich_cycle (A U V : Matrix X X ℂ) :
    (sandwich A U * V).trace = (sandwich A V * U).trace := by
  unfold sandwich
  rw [Matrix.mul_assoc (root A*U),Matrix.trace_mul_comm,← Matrix.mul_assoc]

theorem sandwich_sub (A U V : Matrix X X ℂ) :
    sandwich A (U-V) = sandwich A U - sandwich A V := by
  unfold sandwich
  rw [Matrix.mul_sub,Matrix.sub_mul]

theorem sandwich_inner (ha : A.PosSemidef) (U V : Matrix X X ℂ) :
    ((sandwich (root A) V)ᴴ * sandwich (root A) U).trace =
      (sandwich A U * Vᴴ).trace := by
  have h := root_psd ha
  rw [sandwich_star h]
  let S := root (root A)
  change (S*Vᴴ*S*(S*U*S)).trace = (root A*U*root A*Vᴴ).trace
  have he : S*S = root A := root_sq h
  rw [Matrix.mul_assoc (S*Vᴴ),← Matrix.mul_assoc S (S*U),← Matrix.mul_assoc S S,
    he,← Matrix.mul_assoc (S*Vᴴ),
    Matrix.trace_mul_cycle,← Matrix.mul_assoc S S,he,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem balance_hs (ha : A.PosSemidef) (U : Matrix X X ℂ) :
    hs (sandwich (root A) U) = balance A U := by
  unfold hs balance
  exact congrArg Complex.re (sandwich_inner ha U U)

theorem balance_nonneg (ha : A.PosSemidef) (U : Matrix X X ℂ) : 0 ≤ balance A U :=
  (hs_nonneg _).trans_eq (balance_hs ha U)

theorem balance_pair (ha : A.PosSemidef) (U V : Matrix X X ℂ) :
    (sandwich A U * Vᴴ).trace.re ^ 2 ≤ balance A U * balance A V := by
  rw [← sandwich_inner ha,← balance_hs ha,← balance_hs ha,mul_comm]
  exact hs_pair _ _

theorem hs_double (hu : contractive U) (M : Matrix X X ℂ) :
    hs (U*M*Uᴴ) ≤ hs M := by
  have h := hs_contract hu (U*M)ᴴ
  rw [hs_adjoint (U*M)] at h
  rw [← hs_adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact h.trans (hs_contract hu _)

theorem balance_unit (ha : A.PosSemidef) (ht : A.trace = 1) (hu : contractive U) :
    balance A U ≤ 1 := by
  have hr : hs (root A) = 1 := by rw [hs,root_star ha,root_sq ha,ht,Complex.one_re]
  have h := hs_pair (root A) (U*root A*Uᴴ)
  have g := (hs_double hu (root A)).trans_eq hr
  rw [root_star ha,hr,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at h
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact h.trans g

theorem sandwich_bound (ha : A.PosSemidef) (ht : A.trace = 1) (Z : Matrix X X ℂ) :
    traceSize (sandwich A Z)^2 ≤ balance A Z := by
  rw [← Real.le_sqrt (traceSize_nonneg _) (balance_nonneg ha Z)]
  apply traceSize_le
  intro U hu
  rw [Real.le_sqrt (abs_nonneg _) (balance_nonneg ha Z),sq_abs]
  have e := balance_pair ha Z Uᴴ
  rw [Matrix.conjTranspose_conjTranspose] at e
  exact e.trans (mul_le_of_le_one_right (balance_nonneg ha Z) (balance_unit ha ht hu.adjoint))

theorem balance_difference (A : Matrix X X ℂ) (hu : Uᴴ = U) (hv : Vᴴ = V) :
    balance A (U-V) = balance A U + balance A V - 2 * (sandwich A U * V).trace.re := by
  change (sandwich A (U-V)*(U-V)ᴴ).trace.re =
    (sandwich A U*Uᴴ).trace.re + (sandwich A V*Vᴴ).trace.re - _
  rw [sandwich_sub,Matrix.conjTranspose_sub,hu,hv,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,sandwich_cycle A V U]
  simp only [Complex.sub_re]
  ring

theorem balance_change (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : A.trace = 1)
    (ht' : B.trace = 1) (hu : contractive U) (he : Uᴴ = U) :
    balance B U - balance A U ≤ 2 * Real.sqrt (hs (root B-root A)) := by
  let R := root B-root A
  have h (M : Matrix X X ℂ) (hm : M.PosSemidef) (htm : M.trace = 1) :
      ((U*root M*U)ᴴ*R).trace.re ≤ Real.sqrt (hs R) := by
    have hr : hs (U*root M*U) ≤ 1 := by
      have e := hs_double hu (root M)
      rw [he] at e
      exact e.trans_eq (by rw [hs,root_star hm,root_sq hm,htm,Complex.one_re])
    apply Real.le_sqrt_of_sq_le
    exact (hs_pair _ _).trans ((mul_le_mul_of_nonneg_right hr (hs_nonneg _)).trans_eq (one_mul _))
  have e (M : Matrix X X ℂ) (hm : M.PosSemidef) :
      ((U*root M*U)ᴴ*R).trace.re =
        (root M*U*root B*U).trace.re - (root M*U*root A*U).trace.re := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star hm,he,
      Matrix.mul_assoc U,Matrix.trace_mul_comm U]
    unfold R
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
  have h₁ := h A ha ht
  have h₂ := h B hb ht'
  rw [e A ha] at h₁
  rw [e B hb] at h₂
  have hx : (root A*U*root B*U).trace = (root B*U*root A*U).trace := by
    rw [Matrix.mul_assoc (root A*U),Matrix.trace_mul_comm,← Matrix.mul_assoc]
  rw [hx] at h₁
  unfold R at h₁ h₂
  rw [balance,balance,he]
  linarith only [h₁,h₂]

end QuantumImmanantPetz
