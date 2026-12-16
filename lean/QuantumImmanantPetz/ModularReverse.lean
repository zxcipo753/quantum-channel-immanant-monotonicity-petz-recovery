module

public import QuantumImmanantPetz.ModularPolarization

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The completed reverse channel transports the reference exactly.
Sandwiching its adjoint implements the original channel on a sandwiched
observable, including when the output reference has a kernel. -/

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {V : E → Matrix Y X ℂ} {S : Matrix X X ℂ}

def reverseChannel (x : X) (V : E → Matrix Y X ℂ) (S : Matrix X X ℂ) :=
  complete x (petzStack V S)

theorem reverse_tp (x : X) (V : E → Matrix Y X ℂ) (h : S.PosSemidef) :
    TP (reverseChannel x V S) := by
  apply complete_tp
  rw [petz_gram V h,score_projection (push_psd V h)]

theorem reverse_support (V : E → Matrix Y X ℂ) (h : S.PosSemidef) (e : E) :
    scoreMatrix (push V S) (push V S) * (V e * root S) = V e * root S := by
  let B := push V S
  let J := scoreMatrix B B - 1
  have hb : B.PosSemidef := push_psd V h
  have hj : J * root B = 0 := by
    rw [show J = scoreMatrix B B - 1 from rfl,Matrix.sub_mul,Matrix.one_mul,score_self hb,
      inverse_root_law hb,sub_self]
  have hj' : J * B = 0 := by
    calc
      _ = J * (root B * root B) := by rw [root_sq hb]
      _ = _ := by rw [← Matrix.mul_assoc,hj,Matrix.zero_mul]
  let R := fun k => V k * S * (V k)ᴴ
  have hr (k : E) : (R k).PosSemidef := h.mul_mul_conjTranspose_same (V k)
  have hm : mix (fun _ => (1:ℝ)) R = B := by
    simp only [mix,Complex.ofReal_one,one_smul]
    rfl
  have he := support_member (p := fun _ => (1:ℝ)) (fun _ => zero_lt_one) hr
    (J := J) (by rw [hm,hj']) e
  have hk : J * R e = 0 := by
    calc
      _ = J * (root (R e) * root (R e)) := by rw [root_sq (hr e)]
      _ = _ := by rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
  have hz : J * (V e * root S) = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    have hd : (V e * root S) * (V e * root S)ᴴ = R e := by
      rw [Matrix.conjTranspose_mul,root_star h,← Matrix.mul_assoc,Matrix.mul_assoc (V e),root_sq h]
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc J,hd,hk,
      Matrix.zero_mul,Matrix.trace_zero]
  unfold J at hz
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz
  exact hz

theorem reverse_blocks (x : X) (V : E → Matrix Y X ℂ) (h : S.PosSemidef) :
    let P := reverseChannel x V S
    let B := push V S
    (∀ e, P (Sum.inl e) * root B = root S * (V e)ᴴ) ∧
    (∀ y, P (Sum.inr y) * root B = 0) := by
  intro P B
  have hb : B.PosSemidef := push_psd V h
  constructor
  · intro e
    have z := reverse_support V h e
    rw [score_self hb] at z
    have k := congrArg Matrix.conjTranspose z
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      root_star h,root_star hb,invRoot_star hb] at k
    change (root S * (V e)ᴴ * invRoot B) * root B = _
    rw [Matrix.mul_assoc]
    exact k
  · intro y
    let D := petzStack V S
    change eraseTo x y * (1-Dᴴ*D) * root B = 0
    have hd : Dᴴ*D = scoreMatrix B B := petz_gram V h
    rw [Matrix.mul_assoc,hd,score_self hb,Matrix.sub_mul,Matrix.one_mul,
      inverse_root_law hb,sub_self,Matrix.mul_zero]

theorem reverse_reference (x : X) (hv : TP V) (h : S.PosSemidef) :
    push (reverseChannel x V S) (push V S) = S := by
  let P := reverseChannel x V S
  let B := push V S
  obtain ⟨he,hy⟩ := reverse_blocks x V h
  have e (y : Y) : P (Sum.inr y) * B * (P (Sum.inr y))ᴴ = 0 := by
    have h₀ : P (Sum.inr y) * B = 0 := by
      calc
        _ = P (Sum.inr y) * (root B * root B) := by rw [root_sq (push_psd V h)]
        _ = _ := by rw [← Matrix.mul_assoc,hy,Matrix.zero_mul]
    rw [h₀,Matrix.zero_mul]
  change push P B = _
  rw [push,Fintype.sum_sum_type,sum_eq_zero (fun y _ => e y),add_zero]
  have z := aligned_petz hv h h he
  rw [petz_eq_push V h] at z
  exact z

theorem reverse_sandwich (x : X) (V : E → Matrix Y X ℂ) (h : S.PosSemidef)
    (U : Matrix X X ℂ) :
    sandwich (push V S) (pull (reverseChannel x V S) U) = push V (sandwich S U) := by
  let P := reverseChannel x V S
  let B := push V S
  obtain ⟨he,hy⟩ := reverse_blocks x V h
  have hh (k : E ⊕ Y) : root B * ((P k)ᴴ * U * P k) * root B =
      (P k * root B)ᴴ * U * (P k * root B) := by
    rw [Matrix.conjTranspose_mul,root_star (push_psd V h)]
    simp only [Matrix.mul_assoc]
    rfl
  change root B * (∑ k, (P k)ᴴ * U * P k) * root B = _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [hh]
  rw [Fintype.sum_sum_type]
  have hzero (y : Y) :
      (P (Sum.inr y)*root B)ᴴ * U * (P (Sum.inr y)*root B) = 0 := by
    rw [hy,Matrix.mul_zero]
  rw [sum_eq_zero (fun y _ => hzero y),add_zero,push]
  refine sum_congr rfl fun e _ => ?_
  rw [he,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,root_star h,sandwich]
  simp only [Matrix.mul_assoc]

end QuantumImmanantPetz
