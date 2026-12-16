module

public import QuantumImmanantPetz.TraceTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
variable {A B : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem push_difference (V : E → Matrix Y X ℂ) (A B : Matrix X X ℂ) :
    push V (A-B) = push V A - push V B := by
  simp only [push, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem push_star (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) :
    (push V A)ᴴ = push V Aᴴ := by
  simp only [push, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem residual_swap (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {t : ℝ} (ht : 0 < t) (U : Matrix Y Y ℂ) :
    let Z := solution (push_psd V ha) (push_psd V hb) t
    let L := solution ha hb t
    ((Zᴴ * push V A - push V (Lᴴ * A)) * Uᴴ).trace.re =
      -t * ((Z * push V B - push V (L*B))*U).trace.re := by
  intro Z L
  have h : (Zᴴ * push V A - push V (Lᴴ * A))ᴴ =
      -((t:ℂ) • (Z * push V B - push V (L*B))) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, push_star, push_star, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, ha.isHermitian.eq]
    have ex := normal_equation ha hb ht
    have ey := normal_equation (push_psd V ha) (push_psd V hb) ht
    rw [Matrix.mul_sub, Matrix.mul_one] at ex ey
    change A - A*L = (t:ℂ) • (L*B) at ex
    change push V A - push V A * Z = (t:ℂ) • (Z * push V B) at ey
    rw [smul_sub, ← ey, ← push_smul, ← ex, push_difference]
    abel
  have er (C : Matrix Y Y ℂ) : C.trace.re = Cᴴ.trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [er, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h,
    Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
    Complex.neg_re, Complex.re_ofReal_mul, Matrix.trace_mul_comm U, neg_mul]

theorem resolvent_tests (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {U : Matrix Y Y ℂ} (hA : charge (push V A) U ≤ 1) (hB : charge (push V B) Uᴴ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let Z := solution (push_psd V ha) (push_psd V hb) t
    let L := solution ha hb t
    let v := ((Z * push V B - push V (L*B))*U).trace.re
    let g := minimumTest (push_psd V ha) (push_psd V hb) t - minimumTest ha hb t
    t * v^2 ≤ g ∧ t^2 * v^2 ≤ g := by
  intro Z L v g
  have h := penalty_bounds hv ha hb ht
  have r := test_pair hb hB Z L
  have l := test_pair ha (U := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose]; exact hA) Zᴴ Lᴴ
  have e := residual_swap V ha hb ht U
  change ((Zᴴ * push V A - push V (Lᴴ*A))*Uᴴ).trace.re = -t*v at e
  rw [e, mul_pow, neg_sq] at l
  exact ⟨(mul_le_mul_of_nonneg_left r ht.le).trans h.2, l.trans h.1⟩

def envelope (a t : ℝ) : ℝ := if t ≤ 1 then t ^ (-a) else t ^ (-a-1)

theorem density_products {t : ℝ} (ht : 0 < t) (a : ℝ) :
    density a t * t ^ (-a) * t = (density (1/2) t * t)^2 ∧
    density a t * t ^ (-a-1) * t^2 = (density (1/2) t * t)^2 := by
  have e : (density (1/2) t * t)^2 = t ^ (-(1:ℝ)) := by
    rw [density, div_mul_cancel₀ _ ht.ne', pow_two, ← Real.rpow_add ht,
      show (1:ℝ)/2-1+(1/2-1) = -1 by ring]
  rw [e, density, Real.rpow_neg_one]
  have r : t ^ (a-1) * t ^ (-a) = t⁻¹ := by
    rw [← Real.rpow_add ht, show a-1 + -a = -1 by ring, Real.rpow_neg_one]
  have s : t ^ (a-1) * t ^ (-a-1) * t = t⁻¹ := by
    rw [← Real.rpow_add ht, ← Real.rpow_add_one ht.ne',
      show a-1 + (-a-1) + 1 = -1 by ring, Real.rpow_neg_one]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht.ne', r]
  · rw [div_mul_eq_mul_div, pow_two, ← mul_assoc, div_mul_cancel₀ _ ht.ne', s]

theorem wave_bound (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {U : Matrix Y Y ℂ} (hA : charge (push V A) U ≤ 1) (hB : charge (push V B) Uᴴ ≤ 1)
    {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    ((wave (push_psd V ha) (push_psd V hb) t - push V (wave ha hb t)) * U).trace.re ^ 2 ≤
    (integrand (push_psd V ha) (push_psd V hb) a t - integrand ha hb a t) * envelope a t := by
  rw [wave_eq _ _ ht, wave_eq _ _ ht, push_smul, ← smul_sub, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_pow, integrand_eq h _ _ ht,
    integrand_eq h _ _ ht, ← mul_sub, mul_right_comm (density a t)]
  have htest := resolvent_tests hv ha hb hA hB ht
  have hd : 0 ≤ density a t := div_nonneg (Real.rpow_nonneg ht.le _) ht.le
  by_cases e : t ≤ 1
  · rw [envelope, ite_eq_left e, ← (density_products ht a).1, mul_assoc (_ * _) t]
    exact mul_le_mul_of_nonneg_left htest.1 (mul_nonneg hd (Real.rpow_nonneg ht.le _))
  · rw [envelope, ite_eq_right e, ← (density_products ht a).2, mul_assoc (_ * _) (t^2)]
    exact mul_le_mul_of_nonneg_left htest.2 (mul_nonneg hd (Real.rpow_nonneg ht.le _))

end QuantumImmanantPetz
