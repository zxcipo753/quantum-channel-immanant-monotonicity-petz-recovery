module

public import QuantumImmanantPetz.Posterior

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
variable {P : Matrix I X ℝ} {T : Matrix X Y ℝ} {a : ℝ} {w : I → ℝ}

theorem classical_weighted_recovery (ha : 0 < a) (hb : a < 1) (hw : ∀ i, 0 < w i)
    (c : I) (hp : Stoch P) (ht : Stoch T) (i : I) :
    w i * min a (1-a) * distance (P i) ((P*T*posterior w c P T) i)^2 ≤
      ((Fintype.card I - 1 : ℕ) : ℝ) *
        ∑ j ∈ univ.erase i, 4*w j * pairLoss (overlaps a P) (overlaps a (P*T)) i j := by
  let s := univ.erase i
  let f := fun j => ∑ y, cost w c P T i j y
  let b := w i * min a (1-a)
  have h : distance (P i) ((P*T*posterior w c P T) i) ≤ ∑ j ∈ s, f j := by
    have h0 : f i = 0 := cost_self w c P T i
    have e := sum_erase_add univ f (mem_univ i)
    rw [h0, add_zero] at e
    exact (posterior_error hw c hp ht i).trans_eq e.symm
  have hn : 0 ≤ b := mul_nonneg (hw i).le (le_min ha.le (sub_nonneg.mpr hb.le))
  have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
  calc
    _ ≤ b * (∑ j ∈ s, f j)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (distance_nonneg _ _) h 2) hn
    _ ≤ b * (s.card * ∑ j ∈ s, f j ^ 2) := mul_le_mul_of_nonneg_left hh hn
    _ = (s.card : ℝ) * ∑ j ∈ s, b * f j ^ 2 := by rw [← mul_sum]; ring
    _ ≤ (s.card : ℝ) * ∑ j ∈ s, 4*w j * pairLoss (overlaps a P) (overlaps a (P*T)) i j :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => cost_bound ha hb hw c hp ht i j)
        (Nat.cast_nonneg _)
    _ = _ := by simp only [s, card_erase_of_mem (mem_univ i), card_univ]

theorem classical_bound (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T)
    (c i : I) :
    distance (P i) ((P*T*posterior (fun _ => 1) c P T) i) ≤
      2 * Real.sqrt ((Fintype.card I - 1 : ℕ) : ℝ) / Real.sqrt (min a (1-a)) *
        Real.sqrt ((overlaps a (P*T)).permanent - (overlaps a P).permanent) := by
  let n : ℝ := (Fintype.card I - 1 : ℕ)
  let m := min a (1-a)
  let D := (overlaps a (P*T)).permanent - (overlaps a P).permanent
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 < m := lt_min ha (sub_pos.mpr hb)
  have hd : 0 ≤ D := sub_nonneg.mpr (classical_permanent_dpi ha hb hp ht)
  have h := classical_weighted_recovery ha hb (w := fun _ => 1) (fun _ => one_pos) c hp ht i
  simp only [one_mul, mul_one, ← mul_sum] at h
  have hg : (∑ j ∈ univ.erase i, pairLoss (overlaps a P) (overlaps a (P*T)) i j) ≤ D :=
    star_loss (fun k l => overlap_nonneg a (hp k) (hp l)) (classical_dpi ha hb hp ht)
      (fun k => overlap_self a (hp k)) (fun k => overlap_self a (stoch_mul hp ht k)) i
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 4 by norm_num)) hn)
  change _ ≤ 2 * Real.sqrt n / Real.sqrt m * Real.sqrt D
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hm)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hd, Real.sq_sqrt hm.le]
  linarith only [hh]

theorem classical_uniform [Nonempty I] (ha : 0 < a) (hb : a < 1)
    (hp : Stoch P) (ht : Stoch T) :
    ∃ R : Matrix Y X ℝ, Stoch R ∧ ∀ i, distance (P i) ((P*T*R) i) ≤
      2 * Real.sqrt ((Fintype.card I - 1 : ℕ) : ℝ) / Real.sqrt (min a (1-a)) *
        Real.sqrt ((overlaps a (P*T)).permanent - (overlaps a P).permanent) := by
  obtain ⟨c⟩ := ‹Nonempty I›
  exact ⟨_, posterior_stoch (w := fun _ => 1) (fun _ => one_pos) c hp ht,
    classical_bound ha hb hp ht c⟩

theorem posterior_exact (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T)
    (hw : ∀ i, 0 < w i) (c : I) (he : overlaps a (P*T) = overlaps a P) :
    P*T*posterior w c P T = P := by
  funext i
  symm
  apply distance_eq_zero.mp
  have h := classical_weighted_recovery ha hb hw c hp ht i
  simp only [he, pairLoss, sub_self, mul_zero, sum_const_zero] at h
  have hm := mul_pos (hw i) (lt_min ha (sub_pos.mpr hb))
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hm) (sq_nonneg _))

omit [Fintype I] [DecidableEq I] in
theorem restored_overlap (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T)
    {R : Matrix Y X ℝ} (hr : Stoch R) (he : P*T*R = P) :
    overlaps a (P*T) = overlaps a P := by
  ext i j
  have h := classical_dpi ha hb (stoch_mul hp ht) hr i j
  rw [he] at h
  exact le_antisymm h (classical_dpi ha hb hp ht i j)

theorem classical_exact [Nonempty I] {J : Type} [Fintype J] [DecidableEq J]
    (s : J → I) (hs : Function.Surjective s) (ha : 0 < a) (hb : a < 1)
    (hp : Stoch P) (ht : Stoch T) :
    ((overlaps a (P*T)).submatrix s s).permanent = ((overlaps a P).submatrix s s).permanent ↔
      ∃ R : Matrix Y X ℝ, Stoch R ∧ P*T*R = P := by
  constructor
  · intro he
    have ho := stoch_mul hp ht
    have h := repeated_rigid s hs (fun i j => overlap_nonneg a (hp i) (hp j))
      (classical_dpi ha hb hp ht) (fun i => overlap_self a (hp i))
      (fun i => overlap_self a (ho i))
      (fun i j => overlap_reverse_pos ha hb (ho i) (ho j)) he
    obtain ⟨c⟩ := ‹Nonempty I›
    have hw : ∀ _ : I, (0 : ℝ) < 1 := fun _ => one_pos
    exact ⟨_, posterior_stoch hw c hp ht, posterior_exact ha hb hp ht hw c h⟩
  · rintro ⟨R, hr, he⟩
    rw [restored_overlap ha hb hp ht hr he]

end QuantumImmanantPetz
