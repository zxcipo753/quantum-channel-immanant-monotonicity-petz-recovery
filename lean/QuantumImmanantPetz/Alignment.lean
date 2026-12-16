module

public import QuantumImmanantPetz.Transfer

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Rectangular Gram alignment with explicit completion on the unused
subspace. Only the middle Gram matrix needs a generalized inverse. -/

variable {J X Y Z E : Type}

theorem spectrum_star [Fintype J] [DecidableEq J] (U : Matrix J J ℂ) (p : J → ℝ) :
    (spectrumMatrix U p)ᴴ = spectrumMatrix U p := by
  have hd : star (fun i => (p i : ℂ)) = fun i => (p i : ℂ) := by
    funext i
    simp
  rw [spectrumMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hd, Matrix.mul_assoc]

theorem support_inverse [Fintype J] [DecidableEq J] {G : Matrix J J ℂ} (h : G.PosSemidef) :
    ∃ S : Matrix J J ℂ, Sᴴ = S ∧ G * S * G = G := by
  let S := spectrumMatrix (basis h) (fun i => (levels h i)⁻¹)
  refine ⟨S, spectrum_star _ _, ?_⟩
  have e : spectrumMatrix (basis h) (levels h) * S * spectrumMatrix (basis h) (levels h) =
      spectrumMatrix (basis h) (levels h) := by
    unfold S
    rw [spectrum_mul_same h, spectrum_mul_same h]
    have f (r : ℝ) : r * r⁻¹ * r = r := by
      by_cases e : r = 0
      · rw [e, zero_mul, zero_mul]
      · rw [mul_inv_cancel₀ e, one_mul]
    simp only [f]
  rw [diagonalize h] at e
  exact e

theorem gram_retract [Fintype J] [DecidableEq J] [Fintype X] (L : Matrix X J ℂ)
    (S : Matrix J J ℂ) (h : Lᴴ * L * S * (Lᴴ * L) = Lᴴ * L) :
    L * S * (Lᴴ * L) = L := by
  have he : Lᴴ * L * (S * (Lᴴ * L) - 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hz := (Matrix.conjTranspose_mul_self_mul_eq_zero L _).mp he
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz
  exact hz

theorem align_gram [Fintype J] [DecidableEq J] [Fintype Y] [Fintype Z]
    (W : Matrix Y J ℂ) (L : Matrix Z J ℂ) (h : Lᴴ * L = Wᴴ * W) :
    ∃ D : Matrix Z Y ℂ, D * W = L ∧ Dᴴ * D * W = W ∧ Dᴴ * D * (Dᴴ * D) = Dᴴ * D := by
  obtain ⟨S, hs, he⟩ := support_inverse (Matrix.posSemidef_conjTranspose_mul_self W)
  let D := L * S * Wᴴ
  have hl : D * W = L := by
    unfold D
    rw [Matrix.mul_assoc, ← h]
    exact gram_retract L S (by rw [h, he])
  have hr : Dᴴ * L = W := by
    unfold D
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc (W*S), h]
    exact gram_retract W S he
  have hp : Dᴴ * D * W = W := by rw [Matrix.mul_assoc, hl, hr]
  have hm : Dᴴ * D = W * S * Wᴴ := by
    calc
      _ = Dᴴ * (L * S * Wᴴ) := rfl
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr]
  refine ⟨D, hl, hp, ?_⟩
  calc
    _ = Dᴴ * D * (W * S * Wᴴ) := congrArg (Dᴴ * D * ·) hm
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, ← hm]

def slice (D : Matrix (E × X) Y ℂ) (e : E) : Matrix X Y ℂ :=
  Matrix.of fun x y => D (e,x) y

theorem slice_gram [Fintype E] [Fintype X] (D : Matrix (E × X) Y ℂ) :
    ∑ e, (slice D e)ᴴ * slice D e = Dᴴ * D := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => rfl

theorem slice_mul [Fintype Y] (D : Matrix (E × X) Y ℂ) (W : Matrix Y J ℂ) (e : E) :
    slice D e * W = slice (D*W) e := rfl

def eraseTo [DecidableEq X] [DecidableEq Y] (x : X) (y : Y) : Matrix X Y ℂ :=
  Matrix.single x y 1

theorem eraseTo_tp [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (x : X) :
    TP (eraseTo (Y := Y) x) := by
  simp only [TP, eraseTo, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, one_mul, Matrix.sum_single_one]

def complete [Fintype X] [Fintype Y] [Fintype E] [DecidableEq X] [DecidableEq Y]
    (x : X) (D : Matrix (E × X) Y ℂ) : E ⊕ Y → Matrix X Y ℂ :=
  Sum.elim (slice D) (fun y => eraseTo x y * (1-Dᴴ * D))

theorem complete_tp [Fintype X] [Fintype Y] [Fintype E] [DecidableEq X] [DecidableEq Y]
    (x : X) {D : Matrix (E × X) Y ℂ} (hd : Dᴴ * D * (Dᴴ * D) = Dᴴ * D) :
    TP (complete x D) := by
  let Q := (1-Dᴴ*D)
  have hq : Qᴴ = Q := by
    rw [show Q = 1-Dᴴ*D from rfl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : Q * Q = Q := by
    unfold Q
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hd, sub_self, sub_zero]
  rw [TP, Fintype.sum_sum_type]
  change (∑ e, (slice D e)ᴴ * slice D e) +
    (∑ y, (eraseTo x y * Q)ᴴ * (eraseTo x y * Q)) = 1
  rw [slice_gram]
  have h (y : Y) : (eraseTo x y * Q)ᴴ * (eraseTo x y * Q) =
      Q * ((eraseTo x y)ᴴ * eraseTo x y) * Q := by
    rw [Matrix.conjTranspose_mul, hq]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, show ∑ y : Y, (eraseTo x y)ᴴ * eraseTo x y = 1
    from eraseTo_tp x, Matrix.mul_one, he]
  unfold Q
  abel

end QuantumImmanantPetz
