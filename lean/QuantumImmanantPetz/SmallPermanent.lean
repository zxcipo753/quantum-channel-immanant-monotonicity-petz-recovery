module

public import QuantumImmanantPetz.Permanent

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {R : Type} [CommSemiring R]

theorem perm_two (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have h : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [permanent_sum, h, sum_insert (by decide), sum_singleton, term, term,
    Fin.prod_univ_two, Fin.prod_univ_two, Perm.one_apply, Perm.one_apply,
    swap_apply_left, swap_apply_right]

theorem perm_three (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
      A 0 1 * A 1 0 * A 2 2 + A 0 2 * A 1 1 * A 2 0 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 := by
  have h : (univ : Finset (Perm (Fin 3))) =
      {1, swap 1 2, swap 0 1, swap 0 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [permanent_sum, h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [term, Fin.prod_univ_three, Perm.one_apply, Perm.mul_apply, swap_apply_left,
    swap_apply_right, swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2),
    swap_apply_of_ne_of_ne (by decide : (1:Fin 3) ≠ 0) (by decide : (1:Fin 3) ≠ 2),
    swap_apply_of_ne_of_ne (by decide : (2:Fin 3) ≠ 0) (by decide : (2:Fin 3) ≠ 1)]
  ring

def triple (a b c d e f : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1,a,f; b,1,c; e,d,1]

theorem triple_sum (a b c d e f : R) :
    (triple a b c d e f).permanent = 1 + a*b + c*d + e*f + a*c*e + b*d*f := by
  rw [perm_three]
  change 1*1*1 + 1*c*d + a*b*1 + f*1*e + a*c*e + f*b*d = _
  ring

theorem two_triangles {a b c d e f A B C D E F : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha' : a ≤ A) (hb' : b ≤ B) (hc' : c ≤ C) (hd' : d ≤ D) (he' : e ≤ E) (hf' : f ≤ F) :
    let δ := (triple A B C D E F).permanent - (triple a b c d e f).permanent
    (A-a)*C*E + (B-b)*D*F ≤ δ ∧ 4*((A-a)*(B-b))*(E*F)*(C*D) ≤ δ^2 := by
  have u := mul_le_mul ha' hb' hb (ha.trans ha')
  have v := mul_le_mul hc' hd' hd (hc.trans hc')
  have w := mul_le_mul he' hf' hf (he.trans he')
  have i := mul_le_mul_of_nonneg_left (mul_le_mul hc' he' he (hc.trans hc')) ha
  have j := mul_le_mul_of_nonneg_left (mul_le_mul hd' hf' hf (hd.trans hd')) hb
  dsimp only
  rw [triple_sum, triple_sum]
  constructor
  · linarith only [u,v,w,i,j]
  · have l := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (hc.trans hc')) (he.trans he')
    have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (hd.trans hd')) (hf.trans hf')
    apply le_trans (b := ((A-a)*C*E + (B-b)*D*F)^2)
    · linarith only [sq_nonneg ((A-a)*C*E - (B-b)*D*F)]
    · exact pow_le_pow_left₀ (add_nonneg l r) (by linarith only [u,v,w,i,j]) 2

theorem rare_third (t a : ℝ) (ht : 0 < t) :
    (triple (1-t^2) (1-t^2) 0 0 (t^(2+a)) (t^(3-a))).permanent -
      (triple (1-t^2) (1-t^2) 0 0 0 0).permanent = t^5 := by
  rw [triple_sum, triple_sum, ← Real.rpow_add ht (2+a) (3-a),
    show (2+a)+(3-a) = ((5:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

theorem rare_pinning {t e c : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) (hc : c ≤ 1)
    (h : 2*t ≤ 2*e + 2*t^2 + 2*c*t*Real.sqrt (e/t)) : t/16 ≤ e := by
  by_contra! he
  have hs : Real.sqrt (e/t) ≤ 1/4 :=
    (Real.sqrt_le_left (by norm_num)).mpr ((div_le_iff₀ ht).mpr (by linarith))
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le (Real.sqrt_nonneg (e/t)))
  nlinarith only [h1, h, he, mul_le_mul_of_nonneg_left hs ht.le,
    mul_le_mul_of_nonneg_left hu ht.le, ht]

end QuantumImmanantPetz
