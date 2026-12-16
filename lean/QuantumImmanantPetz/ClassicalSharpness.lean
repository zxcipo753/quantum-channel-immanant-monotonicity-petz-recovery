module

public import QuantumImmanantPetz.ClassicalRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A faithful obstruction at every size. Duplicate one of the two rows
as necessary and erase to a singleton. The product of the two summands
in the directed overlap is independent of the exponent. This avoids a
Taylor expansion and controls the deficit uniformly in the exponent. -/

variable {I : Type} [Fintype I] [DecidableEq I]

def bias (t : ℝ) : Fin 2 → ℝ := ![(1+t)/2, (1-t)/2]

theorem bias_pos {t : ℝ} (ht : -1 < t) (hu : t < 1) (x : Fin 2) : 0 < bias t x := by
  fin_cases x
  · change 0 < (1+t)/2
    linarith
  · change 0 < (1-t)/2
    linarith

theorem bias_law {t : ℝ} (ht : -1 < t) (hu : t < 1) : Law (bias t) := by
  refine ⟨fun x => (bias_pos ht hu x).le, ?_⟩
  rw [Fin.sum_univ_two]
  change (1+t)/2 + (1-t)/2 = 1
  ring

theorem bias_overlap (a : ℝ) {t : ℝ} (ht : -1 < t) (hu : t < 1) :
    1-t^2 ≤ overlap a (bias t) (bias (-t)) := by
  let u := (1+t)/2
  let v := (1-t)/2
  have h : 0 ≤ u := (bias_pos ht hu 0).le
  have k : 0 ≤ v := (bias_pos ht hu 1).le
  have hn : 0 ≤ ker a u v + ker a v u := add_nonneg (ker_nonneg a h k) (ker_nonneg a k h)
  rw [overlap, Fin.sum_univ_two]
  change 1-t^2 ≤ ker a u ((1 + -t)/2) + ker a v ((1 - -t)/2)
  rw [show (1 + -t)/2 = v by unfold v; ring, sub_neg_eq_add]
  apply le_of_sq_le_sq _ hn
  have hs : (1-t^2)^2 ≤ 4*(u*v) := by
    unfold u v
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t^2 by nlinarith)]
  nlinarith only [hs, ker_pair a h k, sq_nonneg (ker a u v - ker a v u)]

theorem bias_separation {t : ℝ} (ht : 0 < t) : distance (bias t) (bias (-t)) = 2*t := by
  rw [distance, Fin.sum_univ_two]
  change |(1+t)/2 - (1 + -t)/2| + |(1-t)/2 - (1 - -t)/2| = 2*t
  rw [show (1+t)/2 - (1 + -t)/2 = t by ring,
      show (1-t)/2 - (1 - -t)/2 = -t by ring, abs_neg, abs_of_pos ht, two_mul]

theorem small_power {b C : ℝ} (hb : 0 < b) (hc : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ C * t ^ b < 1 := by
  let r := 1 / (C+2)
  have hr : 0 < r := by unfold r; positivity
  have hs : r < 1 := (div_lt_one (by linarith : 0 < C+2)).mpr (by linarith)
  refine ⟨r ^ b⁻¹, Real.rpow_pos_of_pos hr _, Real.rpow_lt_one hr.le hs (inv_pos.mpr hb), ?_⟩
  rw [Real.rpow_inv_rpow hr.le hb.ne']
  unfold r
  rw [← mul_div_assoc, mul_one]
  exact (div_lt_one (by linarith : 0 < C+2)).mpr (by linarith)

theorem beat_power {g C k : ℝ} {d : ℕ} (hg : 1 < (d : ℝ)*g)
    (hc : 0 ≤ C) (hk : 0 ≤ k) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ C * (k * t ^ d) ^ g < t := by
  obtain ⟨t, ht, hu, h⟩ := small_power (sub_pos.mpr hg) (mul_nonneg hc (Real.rpow_nonneg hk g))
  refine ⟨t, ht, hu, ?_⟩
  rw [Real.mul_rpow hk (pow_nonneg ht.le d), ← Real.rpow_natCast_mul ht.le,
    show (d : ℝ)*g = (d*g - 1) + 1 by ring, Real.rpow_add_one ht.ne']
  simpa only [mul_assoc, one_mul] using mul_lt_mul_of_pos_right h ht

theorem deficit_near_ones {A B : Matrix I I ℝ} {s : ℝ} (hs : 0 ≤ s)
    (ha : ∀ i j, s ≤ A i j) (hb : ∀ i j, B i j = 1) :
    B.permanent - A.permanent ≤
      ((Fintype.card I).factorial : ℝ) * Fintype.card I * (1-s) := by
  rw [permanent_sum, permanent_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Perm I, (Fintype.card I : ℝ) * (1-s) := by
      refine sum_le_sum fun g _ => ?_
      have h : s ^ Fintype.card I ≤ term A g := by
        simpa only [term, prod_const, card_univ] using
          (prod_le_prod₀ (s := univ) (f := fun _ : I => s) (g := fun i => A i (g i))
            (fun _ _ => hs) (fun i _ => ha i (g i)))
      have e : term B g = 1 := prod_eq_one fun i _ => hb i (g i)
      linarith only [e, h, one_add_mul_sub_le_pow (show -1 ≤ s by linarith) (Fintype.card I)]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

theorem faithful_obstruction (i j : I) (hij : i ≠ j) {a g C : ℝ}
    (ha : 0 < a) (hb : a < 1) (hg : 1/2 < g) (hc : 0 ≤ C) :
    ∃ (P : Matrix I (Fin 2) ℝ) (T : Matrix (Fin 2) Unit ℝ),
      Stoch P ∧ (∀ k x, 0 < P k x) ∧ Stoch T ∧
      ∀ R : Matrix Unit (Fin 2) ℝ, Stoch R → ∃ k,
        C * ((overlaps a (P*T)).permanent - (overlaps a P).permanent)^g <
          distance (P k) ((P*T*R) k) := by
  let K := ((Fintype.card I).factorial : ℝ) * Fintype.card I
  obtain ⟨t, ht, hu, h⟩ := beat_power (d := 2) (g := g) (k := K)
    (by norm_num; linarith) hc (by unfold K; positivity)
  let b : I → ℝ := fun k => if k = i then t else -t
  have hbnd (k : I) : -1 < b k ∧ b k < 1 := by
    unfold b
    split <;> constructor <;> linarith
  let P : Matrix I (Fin 2) ℝ := Matrix.of fun k => bias (b k)
  let T : Matrix (Fin 2) Unit ℝ := Matrix.of fun _ _ => 1
  have hp : Stoch P := fun k => bias_law (hbnd k).1 (hbnd k).2
  have ht' : Stoch T := by
    intro x
    exact ⟨fun _ => zero_le_one, by simp [T]⟩
  have e (k : I) (y : Unit) : (P*T) k y = 1 := by
    simp only [Matrix.mul_apply, T, Matrix.of_apply, mul_one]
    exact (hp k).2
  have el (k l : I) : overlaps a (P*T) k l = 1 := by
    change overlap a ((P*T) k) ((P*T) l) = 1
    rw [show (P*T) l = (P*T) k by funext y; rw [e, e]]
    exact overlap_self a (stoch_mul hp ht' k)
  have low (k l : I) : 1-t^2 ≤ overlaps a P k l := by
    change 1-t^2 ≤ overlap a (bias (b k)) (bias (b l))
    by_cases hkl : b l = b k
    · rw [hkl, overlap_self a (bias_law (hbnd k).1 (hbnd k).2)]
      exact sub_le_self _ (sq_nonneg t)
    · have r : b l = -b k := by
        unfold b at hkl ⊢
        split_ifs at hkl ⊢ <;> grind
      have hs : (b k)^2 = t^2 := by unfold b; split <;> ring
      rw [r, ← hs]
      exact bias_overlap a (hbnd k).1 (hbnd k).2
  have hd := deficit_near_ones (show 0 ≤ 1-t^2 by nlinarith) low el
  rw [sub_sub_cancel] at hd
  have hc' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr (classical_permanent_dpi ha hb hp ht')) hd
      (show 0 ≤ g by linarith)) hc) h
  refine ⟨P, T, hp, fun k x => bias_pos (hbnd k).1 (hbnd k).2 x, ht', ?_⟩
  intro R _
  have er (k : I) : (P*T*R) k = R () := by
    funext x
    rw [Matrix.mul_apply, Fintype.sum_unique, e, one_mul]
  by_contra! hbad
  have hi := (hbad i).trans_lt hc'
  have hj := (hbad j).trans_lt hc'
  rw [er] at hi hj
  have eq : distance (P i) (P j) = 2*t := by
    change distance (bias (b i)) (bias (b j)) = _
    rw [show b i = t from ite_eq_left rfl, show b j = -t from ite_eq_right hij.symm]
    exact bias_separation ht
  rw [distance_symm] at hj
  linarith only [eq, hi, hj, distance_triangle (P i) (R ()) (P j)]

end QuantumImmanantPetz
