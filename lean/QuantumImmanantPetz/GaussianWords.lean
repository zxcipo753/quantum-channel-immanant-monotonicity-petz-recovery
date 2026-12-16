module

public import QuantumImmanantPetz.GaussianCoordinate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Pairings of two words are independent bijections of their fibers.
A repeated letter of multiplicity k therefore contributes k factorial. -/

open MeasureTheory
open scoped Real

variable {I J : Type}

def pairingEquiv (v w : J → I) :
    {g : Perm J // w ∘ g = v} ≃
      (∀ i, {j // v j = i} ≃ {j // w j = i}) where
  toFun g i := g.val.subtypeEquiv (fun j => by
    change v j = i ↔ (w ∘ g.val) j = i
    rw [g.property])
  invFun e := ⟨ofFiberEquiv e,funext (ofFiberEquiv_map e)⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨j,rfl⟩
    rfl

theorem coordinate_pairings (X Y : Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] :
    (∫ z : ℂ, wickCoordinate (Fintype.card X) (Fintype.card Y) z) =
      (Fintype.card (X ≃ Y) : ℂ) := by
  rw [wick_coordinate]
  split
  next h => rw [Fintype.card_equiv (Fintype.equivOfCardEq h)]
  next h =>
    have _ : IsEmpty (X ≃ Y) := ⟨fun e => h (Fintype.card_congr e)⟩
    rw [Fintype.card_eq_zero,Nat.cast_zero]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def gaussianWord (v w : J → I) (x : I → ℂ) : ℂ :=
  ((∏ j, star (x (v j))) * (∏ j, x (w j))) * (complexGaussian x : ℂ)

omit [DecidableEq I] [DecidableEq J] in
theorem gaussian_density_product (x : I → ℂ) :
    (complexGaussian x : ℂ) = ∏ i, (↑(Real.exp (-‖x i‖^2) / π) : ℂ) := by
  rw [← Complex.ofReal_prod,prod_div_distrib,prod_const,card_univ,
    complexGaussian,radialMass,← sum_neg_distrib,Real.exp_sum]

omit [DecidableEq J] in
theorem gaussian_word_product (v w : J → I) (x : I → ℂ) :
    gaussianWord v w x = ∏ i, wickCoordinate
      (Fintype.card {j // v j = i}) (Fintype.card {j // w j = i}) (x i) := by
  unfold wickCoordinate gaussianWord
  rw [prod_mul_distrib,prod_mul_distrib,gaussian_density_product,
    ← Fintype.prod_fiberwise' v (fun i => star (x i)),← Fintype.prod_fiberwise' w x]
  simp only [prod_const,card_univ]

omit [DecidableEq J] in
theorem gaussian_word_integrable (v w : J → I) : Integrable (gaussianWord v w) := by
  rw [funext (gaussian_word_product v w)]
  exact Integrable.fintype_prod
    (μ := fun _ : I => (volume : Measure ℂ))
    (f := fun i => wickCoordinate (Fintype.card {j // v j = i})
      (Fintype.card {j // w j = i})) (fun _ => wick_integrable _ _)

theorem gaussian_word_integral (v w : J → I) :
    (∫ x, gaussianWord v w x) = ∑ g : Perm J, if w ∘ g = v then (1 : ℂ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_one,
    ← Fintype.card_subtype (fun g : Perm J => w ∘ g = v),
    Fintype.card_congr (pairingEquiv v w),Fintype.card_pi,Nat.cast_prod]
  simp_rw [gaussian_word_product]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i => wickCoordinate (Fintype.card {j // v j = i}) (Fintype.card {j // w j = i}))]
  exact prod_congr rfl fun _ _ => coordinate_pairings _ _

end QuantumImmanantPetz
