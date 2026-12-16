module

public import QuantumImmanantPetz.SmallPermanent
public import QuantumImmanantPetz.Recovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The two permutations in the optical intensity sum are independent.
The input amplitudes can be arbitrary. Balance is needed only for the
last normalization. -/

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem relative_product {R : Type} [CommSemiring R] (M : Matrix I I R) (g h : Perm I) :
    (∏ j, M (g j) (h j)) = term M (h * g⁻¹) := by
  rw [term, ← Equiv.prod_comp g (fun i => M i ((h * g⁻¹) i))]
  exact prod_congr rfl fun j _ => by rw [Perm.mul_apply, Perm.inv_def, symm_apply_apply]

theorem boson_double_sum {R : Type} [CommSemiring R] (M : Matrix I I R) :
    (∑ g : Perm I, ∑ h : Perm I, ∏ j, M (g j) (h j)) =
      ((Fintype.card I).factorial : R) * M.permanent := by
  have inner (g : Perm I) :
      (∑ h : Perm I, ∏ j, M (g j) (h j)) = M.permanent := by
    rw [permanent_sum]
    simp_rw [relative_product]
    exact (Group.mulRight_bijective g⁻¹).sum_comp (term M)
  simp_rw [inner]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm]

def port (u : I → ℂ) (M : Matrix I I ℂ) : ℂ :=
  (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) /
    ((Fintype.card I).factorial : ℂ)

theorem bunching (u : I → ℂ) (M : Matrix I I ℂ) :
    port u M = (∏ i, (Complex.normSq (u i) : ℂ)) * M.permanent := by
  have inner (g h : Perm I) :
      (∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) =
      (∏ i, (Complex.normSq (u i) : ℂ)) * ∏ j, M (g j) (h j) := by
    rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp g (fun i => star (u i)),
      Equiv.prod_comp h u, ← prod_mul_distrib]
    refine congrArg (· * ∏ j, M (g j) (h j)) (prod_congr rfl fun i _ => ?_)
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  unfold port
  simp_rw [inner, ← mul_sum]
  have hn : ((Fintype.card I).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (Fintype.card I)).ne'
  rw [boson_double_sum, ← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hn]

theorem balanced_bunching (u : I → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1 / Fintype.card I)
    (M : Matrix I I ℂ) : port u M = M.permanent / (Fintype.card I : ℂ) ^ Fintype.card I := by
  rw [bunching]
  simp only [hu, prod_const, card_univ, div_eq_mul_inv, one_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_pow]
  exact mul_comm _ _

omit [DecidableEq I] in
theorem gauge_term (u : I → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1)
    (M : Matrix I I ℂ) (g : Perm I) :
    term (Matrix.of fun i j => star (u i) * M i j * u j) g = term M g := by
  have e : (∏ i, star (u i)) * ∏ i, u i = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_one]
  simp only [term, Matrix.of_apply, prod_mul_distrib, Equiv.prod_comp g u]
  rw [mul_right_comm, e, one_mul]

theorem gauge_permanent (u : I → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1)
    (M : Matrix I I ℂ) :
    (Matrix.of fun i j => star (u i) * M i j * u j).permanent = M.permanent := by
  rw [permanent_sum, permanent_sum]
  exact sum_congr rfl fun g _ => gauge_term u hu M g

theorem canonical_gram {X : Type} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℂ} (ha : A.PosSemidef) :
    (∑ k : X × X, star (root A k.1 k.2) * root B k.1 k.2).re = qOverlap (1/2) A B := by
  have e : ∑ k : X × X, star (root A k.1 k.2) * root B k.1 k.2 =
      ((root A)ᴴ * root B).trace := by
    rw [Fintype.sum_prod_type, sum_comm]
    rfl
  rw [e, root_star ha, qOverlap, show (1:ℝ)-1/2 = 1/2 by norm_num]
  have hr : Real.sqrt = fun t : ℝ => t ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  rw [root, root, hr]

end QuantumImmanantPetz
