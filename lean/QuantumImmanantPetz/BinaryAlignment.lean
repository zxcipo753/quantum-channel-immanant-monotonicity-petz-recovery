module

public import QuantumImmanantPetz.PolarControl

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]

theorem real_trace_swap (A B : Matrix X Y ℂ) :
    (Aᴴ*B).trace.re = (Bᴴ*A).trace.re := by
  have h := Matrix.trace_conjTranspose (Aᴴ*B)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
  rw [h,Complex.star_def,Complex.conj_re]

omit [Fintype X] [Fintype J] in
theorem two_cols (A : Matrix X (Fin 2 × Y) ℂ) (B : Matrix J (Fin 2 × Y) ℂ) :
    A*Bᴴ = cols A 0*(cols B 0)ᴴ + cols A 1*(cols B 1)ᴴ := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.add_apply]
  rfl

theorem hs_two (A : Matrix X (Fin 2 × Y) ℂ) :
    hs (cols A 0) + hs (cols A 1) = hs A := by
  rw [hs,hs,hs,Matrix.trace_mul_comm,Matrix.trace_mul_comm (cols A 1)ᴴ,
    Matrix.trace_mul_comm Aᴴ,two_cols,Matrix.trace_add,Complex.add_re]

omit [Fintype J] [Fintype Y] in
theorem mul_cols (U : Matrix J X ℂ) (W : Matrix X (Fin 2 × Y) ℂ) (i : Fin 2) :
    cols (U*W) i = U*cols W i := rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem aligned_frames (W : Matrix Y J ℂ) (L : Matrix X J ℂ) {d : ℝ}
    (ht : hs W = hs L) (hd : traceSize (Wᴴ*W-Lᴴ*L) ≤ d) :
    ∃ (U : Matrix (X ⊕ Y) Y ℂ) (Z : Matrix (X ⊕ Y) J ℂ) (S : Matrix Y Y ℂ),
      Uᴴ*U = 1 ∧ Zᴴ*Z = Lᴴ*L ∧ hs (U*W-Z) ≤ d ∧
      (U*W-Z)*Wᴴ = U*S ∧ traceSize S ≤ 2*d := by
  let Z := Matrix.fromRows L (0 : Matrix Y J ℂ)
  let T := modulus (L*Wᴴ)
  obtain ⟨U,hu,he⟩ := polar_isometry (L*Wᴴ)
  have hf : U*T = Z*Wᴴ := by
    unfold Z T
    rw [Matrix.fromRows_mul,Matrix.zero_mul,he]
  have hz : Zᴴ*Z = Lᴴ*L := pad_gram L Y
  have h₁ : hs (U*W) = hs W := by
    rw [hs,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
    rfl
  have h₂ : hs Z = hs L := congrArg (fun M : Matrix J J ℂ => M.trace.re) hz
  have h₃ : ((U*W)ᴴ*Z).trace.re = T.trace.re := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, Matrix.trace_mul_comm Wᴴ,
      Matrix.mul_assoc Uᴴ,← hf,← Matrix.mul_assoc,hu,Matrix.one_mul]
  refine ⟨U,Z,W*Wᴴ-T,hu,hz,?_,?_,polar_contraction W L ht hd⟩
  · rw [hs_difference,h₁,h₂,h₃]
    exact polar_cost W L hd
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_sub,hf]

omit [DecidableEq X] [DecidableEq Y] in
theorem hs_plus (A B : Matrix X Y ℂ) :
    hs (A+B) = hs A + hs B + 2*(Aᴴ*B).trace.re := by
  simp only [hs,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.trace_add,Complex.add_re]
  rw [real_trace_swap B A]
  ring

theorem binary_split (A B : Matrix Y Y ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ H : Matrix Y Y ℂ, contractive H ∧
      hs (root A - H*root A) + hs (root B + H*root B) ≤ 4*qOverlap (1/2) A B := by
  obtain ⟨H,hH,h⟩ := powers_stormer ha hb
  refine ⟨H,hH,?_⟩
  have aux {C : Matrix Y Y ℂ} (hc : C.PosSemidef) :
      ((root C)ᴴ*(H*root C)).trace = (C*H).trace := by
    rw [root_star hc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,root_sq hc]
  have h₁ : hs (root A) = A.trace.re := by rw [hs,root_star ha,root_sq ha]
  have h₂ : hs (root B) = B.trace.re := by rw [hs,root_star hb,root_sq hb]
  have e : qOverlap (1/2) A B = (root A*root B).trace.re := by
    have r : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
    rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num,root,root,r]
  rw [hs_difference, root_star ha,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] at h
  rw [hs_difference,hs_plus,aux ha,aux hb,e]
  linarith only [h,h₁,h₂,hs_contract hH (root A),hs_contract hH (root B)]

end QuantumImmanantPetz
