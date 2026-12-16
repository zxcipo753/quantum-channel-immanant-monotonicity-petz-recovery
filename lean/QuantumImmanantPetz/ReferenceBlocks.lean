module

public import QuantumImmanantPetz.ReferenceSplit

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Stack the lifted residuals along the environment coordinate.
The output factor only needs the physical Kraus blocks. The completion
blocks vanish on the right support. -/

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

def liftRows (L : E → Matrix Y X ℂ) : Matrix (E × Y) X ℂ :=
  Matrix.of fun k j => L k.1 k.2 j

omit [Fintype X] in
theorem lift_gram (L : E → Matrix Y X ℂ) :
    (liftRows L)ᴴ * liftRows L = ∑ e, (L e)ᴴ * L e := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => rfl

theorem lift_energy (L : E → Matrix Y X ℂ) :
    hs (liftRows L) = ∑ e, hs (L e) := by
  rw [hs,lift_gram,Matrix.trace_sum,Complex.re_sum]
  rfl

omit [Fintype E] [Fintype X] [Fintype Y] in
theorem integrates.lift {F : E → ℝ → Matrix Y X ℂ} {M : E → Matrix Y X ℂ}
    (h : ∀ e, integrates (F e) (M e)) :
    integrates (fun v => liftRows (fun e => F e v)) (liftRows M) :=
  fun i j => h i.1 i.2 j

theorem lift_sub_bound (P Q : Matrix Y X ℂ) :
    hs (P-Q) ≤ 2*(hs P + hs Q) := by
  have h := hs_nonneg (P - -Q)
  rw [hs_difference,Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re] at h
  have e : hs (-Q) = hs Q := by rw [hs,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]; rfl
  rw [e] at h
  rw [hs_difference]
  linarith only [h]

theorem hs_scaled (c : ℂ) (M : Matrix Y X ℂ) :
    hs (c • M) = ‖c‖^2 * hs M := by
  rw [hs,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

variable [DecidableEq X] [DecidableEq Y] {V : E → Matrix Y X ℂ} {S A : Matrix X X ℂ}

omit [DecidableEq Y] in
theorem lift_tp (hv : TP V) (M : Matrix X X ℂ) :
    (liftRows (fun e => V e * M))ᴴ * liftRows (fun e => V e * M) = Mᴴ*M := by
  rw [lift_gram]
  have e (i : E) : (V i*M)ᴴ*(V i*M) = Mᴴ*((V i)ᴴ*V i)*M := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (V i)ᴴ*V i = 1 from hv,Matrix.mul_one]

def returnBlock (x : X) (V : E → Matrix Y X ℂ) (S : Matrix X X ℂ) (e : E) :=
  reverseChannel x V S (Sum.inl e)

theorem return_product (x : X) (V : E → Matrix Y X ℂ) (hs : S.PosSemidef)
    {M : Matrix Y Y ℂ} (hm : M * root (push V S) * invRoot (push V S) = M) :
    let P := reverseChannel x V S
    let Q := liftRows (fun e => M * (returnBlock x V S e)ᴴ)
    Qᴴ * Q = push P (Mᴴ*M) := by
  intro P Q
  let B := push V S
  have hb := push_psd V hs
  have e (k : E ⊕ Y) : P k * (Mᴴ*M) * (P k)ᴴ = (M*(P k)ᴴ)ᴴ*(M*(P k)ᴴ) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have he (y : Y) : M*(P (Sum.inr y))ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose ((reverse_blocks x V hs).2 y)
    rw [Matrix.conjTranspose_mul,root_star hb,Matrix.conjTranspose_zero] at h
    calc
      _ = (M * root B * invRoot B) * (P (Sum.inr y))ᴴ := by rw [hm]
      _ = _ := by
        rw [Matrix.mul_assoc M,support_switch hb,Matrix.mul_assoc,Matrix.mul_assoc,h,
          Matrix.mul_zero,Matrix.mul_zero]
  unfold Q
  rw [lift_gram,push,Fintype.sum_sum_type]
  simp_rw [e,he,Matrix.conjTranspose_zero,Matrix.zero_mul,sum_const_zero,add_zero]
  rfl

theorem return_intertwine (x : X) (V : E → Matrix Y X ℂ) (hs : S.PosSemidef) (e : E) :
    root (push V S) * (returnBlock x V S e)ᴴ = V e * root S := by
  have k := congrArg Matrix.conjTranspose ((reverse_blocks x V hs).1 e)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    root_star (push_psd V hs),root_star hs] at k
  exact k

omit [DecidableEq Y] in
theorem lift_penalty (V : E → Matrix Y X ℂ) (hS : S.PosSemidef)
    (Z : Matrix Y Y ℂ) (U : Matrix X X ℂ) :
    hs (liftRows (fun e => (Z * V e - V e * U) * root S)) = penalty S V Z U := by
  rw [lift_energy,penalty]
  exact sum_congr rfl fun _ _ => hs_charge hS _

omit [DecidableEq Y] in
theorem penalty_upper (hv : TP V) (hS : S.PosSemidef)
    (Z : Matrix Y Y ℂ) (U : Matrix X X ℂ) :
    penalty S V Z U ≤ 2 * (charge (push V S) Z + charge S U) := by
  let P := liftRows (fun e => (Z * V e) * root S)
  let Q := liftRows (fun e => V e * (U * root S))
  have he : P-Q = liftRows (fun e => (Z * V e - V e * U) * root S) := by
    simp_rw [Matrix.sub_mul,Matrix.mul_assoc (V _) U]
    rfl
  have hp : hs P = charge (push V S) Z := by
    rw [← charge_sum,lift_energy]
    exact sum_congr rfl fun _ _ => hs_charge hS _
  have hq : hs Q = charge S U := by
    rw [hs,lift_tp hv]
    exact hs_charge hS U
  rw [← hp,← hq,← lift_penalty V hS,← he]
  exact lift_sub_bound _ _

end QuantumImmanantPetz
