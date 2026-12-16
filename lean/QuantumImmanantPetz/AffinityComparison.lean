module

public import QuantumImmanantPetz.RotatedRate
public import QuantumImmanantPetz.PolarControl

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Compare the square of root fidelity with affinity by applying the
Hilbert--Schmidt inequality to a product of fourth roots. The same
factorization works with subnormalized input matrices. -/

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A B U : Matrix X X ℂ}

theorem hs_root_eq (ha : A.PosSemidef) : hs (root A) = A.trace.re := by
  rw [hs,root_star ha,root_sq ha]

theorem affinity_trace (ha : A.PosSemidef) (hb : B.PosSemidef) :
    hs (root (root B) * root (root A)) = qOverlap (1/2) A B := by
  let P := root (root A)
  let Q := root (root B)
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  have he : qOverlap (1/2) A B = (root A * root B).trace.re := by
    rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num,root,root,e]
  rw [he,hs,Matrix.conjTranspose_mul,root_star (root_psd ha),root_star (root_psd hb)]
  change (P*Q*(Q*P)).trace.re = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P,show Q*Q = root B from root_sq (root_psd hb),
    Matrix.trace_mul_cycle,show P*P = root A from root_sq (root_psd ha)]

theorem middle_quarter (ha : A.PosSemidef) (hb : B.PosSemidef) (hu : contractive U) :
    2 * hs (root (root B) * U * root (root A)) ≤ A.trace.re + B.trace.re := by
  let P := root (root A)
  let Q := root (root B)
  have he : hs (Q*U*P) = ((root A)ᴴ*(Uᴴ*root B*U)).trace.re := by
    rw [hs,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star ha,
      show Pᴴ = P from root_star (root_psd ha),show Qᴴ = Q from root_star (root_psd hb)]
    rw [← Matrix.mul_assoc (P*(Uᴴ*Q)),Matrix.trace_mul_comm _ P,
      ← Matrix.mul_assoc,← Matrix.mul_assoc P P,show P*P = root A from root_sq (root_psd ha)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q,show Q*Q = root B from root_sq (root_psd hb)]
  have h := hs_nonneg (root A - Uᴴ*root B*U)
  have k := hs_double hu.adjoint (root B)
  rw [Matrix.conjTranspose_conjTranspose,hs_root_eq hb] at k
  rw [hs_difference,hs_root_eq ha,← he] at h
  change 2 * hs (Q*U*P) ≤ _
  linarith only [h,k]

theorem quarter_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (U : Matrix X X ℂ) :
    ((root (root B) * root (root A))ᴴ *
      (root (root B) * U * root (root A))).trace = (root A * root B * U).trace := by
  let P := root (root A)
  let Q := root (root B)
  rw [Matrix.conjTranspose_mul,root_star (root_psd ha),root_star (root_psd hb)]
  change (P*Q*(Q*U*P)).trace = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (P*Q),Matrix.mul_assoc P Q Q,
    show Q*Q = root B from root_sq (root_psd hb),Matrix.trace_mul_comm _ P,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,show P*P = root A from root_sq (root_psd ha)]

theorem fidelity_affinity (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1) :
    fidelity A B ^ 2 ≤ qOverlap (1/2) A B := by
  obtain ⟨D,hD,_,hd⟩ := polar_test (root A * root B)
  have h := hs_pair (root (root B) * root (root A)) (root (root B) * Dᴴ * root (root A))
  have z := middle_quarter ha hb hD.adjoint
  rw [hta,htb,Complex.one_re] at z
  rw [quarter_pair ha hb,Matrix.trace_mul_comm,hd,affinity_trace ha hb] at h
  rw [fidelity,trace_formula]
  exact h.trans (mul_le_of_le_one_right (qOverlap_nonneg ha hb _) (by linarith only [z]))

theorem purification_root_bound (M N : Matrix X Y ℂ) :
    hs (root (M*Mᴴ)-root (N*Nᴴ)) ≤ 2 * hs (M-N) := by
  obtain ⟨D,hD,hd,_,_⟩ := rect_polar Mᴴ
  obtain ⟨F,hF,hf,_,_⟩ := rect_polar Nᴴ
  rw [modulus,Matrix.conjTranspose_conjTranspose] at hd hf
  let A := M*Mᴴ
  let B := N*Nᴴ
  have ha : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hb : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose N
  have e : (root B * Fᴴ) = N := by
    have k := congrArg Matrix.conjTranspose hf
    rwa [Matrix.conjTranspose_mul,root_star hb,Matrix.conjTranspose_conjTranspose] at k
  have hu : contractive (Fᴴ*D) := hF.adjoint.comp hD
  have k := middle_quarter ha hb hu
  have h := hs_nonneg (root (root B) * root (root A) -
    root (root B) * (Fᴴ*D) * root (root A))
  have eq : (root A * root B * (Fᴴ*D)).trace = (Mᴴ*N).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ D,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show D*root A = Mᴴ from hd,Matrix.mul_assoc,e]
  rw [hs_difference,affinity_trace ha hb,quarter_pair ha hb,eq] at h
  rw [root_distance ha hb,hs_difference,← hs_adjoint M,← hs_adjoint N]
  have hm : hs Mᴴ = A.trace.re := by rw [hs,Matrix.conjTranspose_conjTranspose]
  have hn : hs Nᴴ = B.trace.re := by rw [hs,Matrix.conjTranspose_conjTranspose]
  rw [hm,hn]
  linarith only [h,k]

end QuantumImmanantPetz
