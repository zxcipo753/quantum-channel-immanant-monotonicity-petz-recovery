module

public import QuantumImmanantPetz.Permanent

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Finite experiments are row-stochastic matrices. No support hypothesis
is imposed on a row or on the common transition matrix. -/

variable {I X Y : Type} [Fintype X] [Fintype Y]

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def Stoch (P : Matrix I X ℝ) : Prop := ∀ i, Law (P i)

def ker (a u v : ℝ) : ℝ := u ^ a * v ^ (1 - a)

def overlap (a : ℝ) (p q : X → ℝ) : ℝ := ∑ x, ker a (p x) (q x)

def overlaps (a : ℝ) (P : Matrix I X ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => overlap a (P i) (P j)

def distance (p q : X → ℝ) : ℝ := ∑ x, |p x - q x|

theorem distance_nonneg (p q : X → ℝ) : 0 ≤ distance p q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem distance_eq_zero {p q : X → ℝ} : distance p q = 0 ↔ p = q := by
  constructor
  · intro h
    funext x
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i - q i))).mp h x (mem_univ x)))
  · rintro rfl
    simp [distance]

theorem distance_triangle (p q r : X → ℝ) : distance p r ≤ distance p q + distance q r := by
  unfold distance
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

theorem distance_symm (p q : X → ℝ) : distance p q = distance q p :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem stoch_mul {P : Matrix I X ℝ} {T : Matrix X Y ℝ}
    (hp : Stoch P) (ht : Stoch T) : Stoch (P * T) := by
  intro i
  constructor
  · intro y
    exact sum_nonneg fun x _ => mul_nonneg ((hp i).1 x) ((ht x).1 y)
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, fun x => (ht x).2, mul_one]
    exact (hp i).2

theorem ker_nonneg (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ ker a u v :=
  mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)

theorem ker_zero_left {a : ℝ} (ha : 0 < a) (v : ℝ) : ker a 0 v = 0 := by
  rw [ker, Real.zero_rpow ha.ne', zero_mul]

theorem ker_zero_right {a : ℝ} (hb : a < 1) (u : ℝ) : ker a u 0 = 0 := by
  rw [ker, Real.zero_rpow (sub_pos.mpr hb).ne', mul_zero]

theorem ker_flip (a u v : ℝ) : ker (1-a) v u = ker a u v := by
  rw [ker, ker, sub_sub_cancel, mul_comm]

theorem ker_diag (a : ℝ) {u : ℝ} (hu : 0 ≤ u) : ker a u u = u := by
  have h : a + (1-a) = 1 := by ring
  rw [ker, ← Real.rpow_add' hu (show a + (1-a) ≠ 0 by linarith), h, Real.rpow_one]

theorem ker_mul (a : ℝ) {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ker a (x*u) (y*v) = ker a x y * ker a u v := by
  unfold ker
  rw [Real.mul_rpow hx hu, Real.mul_rpow hy hv]
  ring

theorem ker_pair (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ker a u v * ker a v u = u*v := by
  calc
    _ = ker a u u * ker a v v := by unfold ker; ring
    _ = _ := by rw [ker_diag a hu, ker_diag a hv]

theorem overlap_nonneg (a : ℝ) {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    0 ≤ overlap a p q := sum_nonneg fun i _ => ker_nonneg a (hp.1 i) (hq.1 i)

theorem overlap_self (a : ℝ) {p : X → ℝ} (hp : Law p) : overlap a p p = 1 :=
  (sum_congr rfl fun i _ => ker_diag a (hp.1 i)).trans hp.2

theorem overlap_flip (a : ℝ) (p q : X → ℝ) : overlap (1-a) q p = overlap a p q :=
  sum_congr rfl fun _ _ => ker_flip _ _ _

theorem overlap_support {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    0 < overlap a p q ↔ ∃ x, 0 < p x ∧ 0 < q x := by
  unfold overlap
  rw [sum_pos_iff_of_nonneg (fun i _ => ker_nonneg a (hp.1 i) (hq.1 i))]
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨x, (hp.1 x).lt_of_ne ?_, (hq.1 x).lt_of_ne ?_⟩
    · intro e
      rw [← e, ker_zero_left ha] at hx
      exact lt_irrefl _ hx
    · intro e
      rw [← e, ker_zero_right hb] at hx
      exact lt_irrefl _ hx
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, mem_univ x, mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)⟩

theorem overlap_reverse_pos {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) (h : 0 < overlap a p q) : 0 < overlap a q p := by
  obtain ⟨x, hx, hy⟩ := (overlap_support ha hb hp hq).mp h
  exact (overlap_support ha hb hq hp).mpr ⟨x, hy, hx⟩

theorem overlap_le_one {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) : overlap a p q ≤ 1 := by
  calc
    _ ≤ ∑ i, (a*p i + (1-a)*q i) := sum_le_sum fun i _ =>
      Real.geom_mean_le_arith_mean2_weighted ha (sub_nonneg.mpr hb)
        (hp.1 i) (hq.1 i) (by ring)
    _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2]; ring

/-! Below the midpoint, interpolate between the second distribution and
the geometric mean. The coefficient of the geometric mean is exactly 2a. -/

theorem ker_mid_bound {a u v : ℝ} (ha : 0 < a) (hm : a ≤ 1/2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ker a u v ≤ (2*a)*(Real.sqrt u * Real.sqrt v) + (1-2*a)*v := by
  have e : ker a u v = (Real.sqrt u * Real.sqrt v) ^ (2*a) * v ^ (1-2*a) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu, ← Real.rpow_mul hv,
        show 1 / 2 * (2*a) = a by ring, mul_assoc, ← Real.rpow_add_of_nonneg hv ha.le
          (show 0 ≤ 1-2*a by linarith), show a+(1-2*a) = 1-a by ring]
    rfl
  rw [e]
  exact Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hv (by ring)

theorem hellinger_gap_low {a : ℝ} (ha : 0 < a) (hm : a ≤ 1/2)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    a * (∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ≤ 1 - overlap a p q := by
  have h : overlap a p q + a * (∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ≤
      ∑ x, (a*p x + (1-a)*q x) := by
    unfold overlap
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    nlinarith only [ker_mid_bound ha hm (hp.1 x) (hq.1 x),
      congrArg (a * ·) (Real.sq_sqrt (hp.1 x)), congrArg (a * ·) (Real.sq_sqrt (hq.1 x))]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2] at h
  linarith only [h]

theorem hellinger_gap {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    min a (1-a) * (∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ≤ 1 - overlap a p q := by
  rcases le_total a (1-a) with h | h
  · rw [min_eq_left h]
    exact hellinger_gap_low ha (by linarith) hp hq
  · rw [min_eq_right h, ← overlap_flip]
    have e : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 =
        (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2 := fun _ => by ring
    simp_rw [e]
    exact hellinger_gap_low (sub_pos.mpr hb) (by linarith) hq hp

theorem distance_gap {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    min a (1-a) * distance p q ^ 2 ≤ 4 * (1 - overlap a p q) := by
  have h : distance p q ^ 2 ≤
      (∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) * ∑ x, 2*(p x + q x) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun x _ => mul_nonneg (by norm_num) (add_nonneg (hp.1 x) (hq.1 x))) ?_
    intro x _
    rw [sq_abs]
    have e : p x - q x = (Real.sqrt (p x) - Real.sqrt (q x)) *
        (Real.sqrt (p x) + Real.sqrt (q x)) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
    rw [e, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)),
      Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
  rw [← mul_sum, sum_add_distrib, hp.2, hq.2] at h
  have l := mul_le_mul_of_nonneg_left h (le_min ha.le (sub_nonneg.mpr hb.le))
  linarith only [l, hellinger_gap ha hb hp hq]

end QuantumImmanantPetz
