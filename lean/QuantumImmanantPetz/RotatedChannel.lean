module

public import QuantumImmanantPetz.ModularReverse

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open scoped Real

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [Fintype F] {S A : Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    {P : F → Matrix X Y ℂ} {B : Matrix Y Y ℂ}

def rotatedChannel (x : X) (V : E → Matrix Y X ℂ) (S : Matrix X X ℂ) (t : ℝ)
    (e : E ⊕ Y) : Matrix X Y ℂ :=
  modular S (-t) * reverseChannel x V S e * modular (push V S) t

theorem rotated_tp (x : X) (V : E → Matrix Y X ℂ) (h : S.PosSemidef) (t : ℝ) :
    TP (rotatedChannel x V S t) := by
  let P := reverseChannel x V S
  let U := modular S (-t)
  let W := modular (push V S) t
  have hu : Uᴴ * U = 1 := modular_left h _
  have hw : Wᴴ * W = 1 := modular_left (push_psd V h) _
  have ee (e : E ⊕ Y) : (U * P e * W)ᴴ * (U * P e * W) = Wᴴ * ((P e)ᴴ * P e) * W := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  change ∑ e, (U * P e * W)ᴴ * (U * P e * W) = 1
  simp_rw [ee]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ e, (P e)ᴴ * P e = 1 from reverse_tp x V h,
    Matrix.mul_one,hw]

theorem rotated_apply (x : X) (V : E → Matrix Y X ℂ) (S : Matrix X X ℂ)
    (t : ℝ) (B : Matrix Y Y ℂ) :
    push (rotatedChannel x V S t) B =
      rotateState S (-t) (push (reverseChannel x V S) (rotateState (push V S) t B)) := by
  simp only [rotateState,rotatedChannel,push,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem rotation_transport (hp : TP P) (hb : B.PosSemidef) (ht : B.trace = 1)
    (t : ℝ) (U : Matrix X X ℂ) :
    traceSize (rotateState (push P B) t (sandwich (push P B) U) -
      push P (rotateState B t (sandwich B (pull P U)))) ≤
      2 * Real.cosh (π*t) * Real.sqrt (balanceDefect P B U) := by
  apply traceSize_le
  intro Z hz
  have z := (Complex.abs_re_le_norm _).trans (rotation_mixed hp hb ht t U hz.adjoint)
  rw [rotationDefect,pairing,pairing,Matrix.conjTranspose_conjTranspose,pull_adjoint,
    Matrix.conjTranspose_conjTranspose,pull_trace] at z
  rw [Matrix.sub_mul,Matrix.trace_sub]
  exact z

theorem rotated_distance (x : X) (hv : TP V) (hs : S.PosSemidef) (ht : S.trace = 1)
    (t : ℝ) (U : Matrix X X ℂ) (ea : sandwich S U = A) :
    let P := reverseChannel x V S
    let B := push V S
    traceSize (push (rotatedChannel x V S t) (push V A) - A) ≤
      2 * Real.cosh (π*t) * Real.sqrt (balance S U - balance B (pull P U)) := by
  intro P B
  have hp : TP P := reverse_tp x V hs
  have he : push P B = S := reverse_reference x hv hs
  have hb : B.PosSemidef := push_psd V hs
  have eb : sandwich B (pull P U) = push V A := by rw [← ea]; exact reverse_sandwich x V hs U
  have h := rotation_transport hp hb (by rw [show B = push V S from rfl,push_trace hv,ht]) t U
  rw [balanceDefect,he,ea,eb] at h
  have z := (rotate_size hs (-t) _).trans h
  let M := push P (rotateState B t (push V A))
  have e : rotateState S (-t) (rotateState S t A - M) = A - rotateState S (-t) M := by
    rw [rotateState,Matrix.mul_sub,Matrix.sub_mul]
    exact congrArg (· - rotateState S (-t) M) (rotate_inverse hs t A)
  rw [e] at z
  rw [rotated_apply]
  change traceSize (rotateState S (-t) M - A) ≤ _
  rw [trace_formula,← neg_sub A,Matrix.conjTranspose_neg,neg_mul_neg,← trace_formula]
  exact z

end QuantumImmanantPetz
