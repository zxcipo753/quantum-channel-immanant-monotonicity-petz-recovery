module

public import QuantumImmanantPetz.Faithful

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A test between two different dilations. Their two support projections
need not agree. The discarded parts give two positive defect terms. -/

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

def cross (S T : E → Matrix X Y ℂ) (U : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ e, (S e)ᴴ * U * T e

omit [Fintype Y] in
theorem cross_star (S T : E → Matrix X Y ℂ) (U : Matrix X X ℂ) :
    (cross S T U)ᴴ = cross T S Uᴴ := by
  simp only [cross, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [DecidableEq Y]

theorem projection_defect {P : Matrix Y Y ℂ} (hp : Pᴴ = P) (h : P * P = P) :
    (1 - P).PosSemidef := by
  have e : (1-P)ᴴ * (1-P) = 1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h,sub_self,sub_zero]
  exact e ▸ Matrix.posSemidef_conjTranspose_mul_self (1-P)

variable [DecidableEq X] {S T : E → Matrix X Y ℂ} {U : Matrix X X ℂ}

theorem cross_defect (hs : (1-∑ e, (S e)ᴴ*S e).PosSemidef)
    (ht : (1-∑ e, (T e)ᴴ*T e).PosSemidef) (hu : (1-Uᴴ*U).PosSemidef) :
    (1-(cross S T U)ᴴ*cross S T U).PosSemidef := by
  let W := cross S T U
  let D := fun e => U*T e - S e*W
  have he (e : E) : (D e)ᴴ * D e + (T e)ᴴ*(1-Uᴴ*U)*T e =
      (T e)ᴴ*T e - ((S e)ᴴ*U*T e)ᴴ*W -
        (Wᴴ*((S e)ᴴ*U*T e) - Wᴴ*((S e)ᴴ*S e)*W) := by
    simp only [D,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  have hn : (∑ e, ((D e)ᴴ * D e + (T e)ᴴ*(1-Uᴴ*U)*T e)).PosSemidef :=
    Matrix.posSemidef_sum _ fun e _ => (Matrix.posSemidef_conjTranspose_mul_self _).add
      (hu.conjTranspose_mul_mul_same _)
  simp_rw [he, sum_sub_distrib] at hn
  rw [← Matrix.sum_mul, ← Matrix.conjTranspose_sum, ← Matrix.mul_sum, ← Matrix.sum_mul,
    ← Matrix.mul_sum] at hn
  change ((∑ e, (T e)ᴴ*T e) - Wᴴ*W -
    (Wᴴ*W - Wᴴ*(∑ e, (S e)ᴴ*S e)*W)).PosSemidef at hn
  have h := (ht.add hn).add (hs.conjTranspose_mul_mul_same W)
  rw [Matrix.mul_sub Wᴴ, Matrix.mul_one, Matrix.sub_mul] at h
  convert h using 1
  change 1 - Wᴴ*W = _
  abel

theorem cross_contractive (hs : (1-∑ e, (S e)ᴴ*S e).PosSemidef)
    (ht : (1-∑ e, (T e)ᴴ*T e).PosSemidef) (hu : contractive U) :
    contractive (cross S T U) := by
  have h := cross_defect ht hs hu.adjoint.1
  rw [← cross_star, Matrix.conjTranspose_conjTranspose] at h
  exact ⟨cross_defect hs ht hu.1,h⟩

theorem root_dilation (V : E → Matrix Y X ℂ) {A : Matrix X X ℂ} (ha : A.PosSemidef) :
    ∃ S : E → Matrix X Y ℂ, (1 - ∑ e, (S e)ᴴ * S e).PosSemidef ∧
      ∀ e, S e * root (push V A) = root A * (V e)ᴴ := by
  let L : Matrix (E × X) Y ℂ := Matrix.of fun p y => (root A * (V p.1)ᴴ) p.2 y
  let W := root (push V A)
  have he : Lᴴ * L = Wᴴ * W := by
    unfold W
    rw [← slice_gram,root_star (push_psd V ha),root_sq (push_psd V ha),push]
    refine sum_congr rfl fun e _ => ?_
    change (root A * (V e)ᴴ)ᴴ * (root A * (V e)ᴴ) = _
    rw [Matrix.conjTranspose_mul,root_star ha,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc (V e),root_sq ha]
  obtain ⟨D,hd,_,hp⟩ := align_gram W L he
  refine ⟨slice D,?_,fun e => ?_⟩
  · rw [slice_gram]
    exact projection_defect (by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]) hp
  · change slice D e * W = _
    rw [slice_mul, hd]
    rfl

end QuantumImmanantPetz
