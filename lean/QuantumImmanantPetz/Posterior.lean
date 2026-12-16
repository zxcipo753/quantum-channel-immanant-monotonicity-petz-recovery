module

public import QuantumImmanantPetz.ClassicalOverlap

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Disintegrate the joint input and output distribution before discarding
the output coordinate. At an unused output the conditional defaults to the
original row. This makes every row a law, including at the boundary. -/

variable {I X Y : Type} [Fintype X] [Fintype Y]
variable {P : Matrix I X ℝ} {T : Matrix X Y ℝ} {a : ℝ}

def condLaw (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (i : I) (y : Y) (x : X) : ℝ :=
  if (P * T) i y = 0 then P i x else P i x * T x y / (P * T) i y

theorem cond_law (hp : Stoch P) (ht : Stoch T) (i : I) (y : Y) :
    Law (condLaw P T i y) := by
  unfold Law condLaw
  by_cases h : (P*T) i y = 0
  · simp only [ite_eq_left h]
    exact hp i
  · simp only [ite_eq_right h]
    refine ⟨fun x => div_nonneg (mul_nonneg ((hp i).1 x) ((ht x).1 y))
      ((stoch_mul hp ht i).1 y), ?_⟩
    rw [← sum_div]
    exact div_self h

theorem disintegrate (hp : Stoch P) (ht : Stoch T) (i : I) (x : X) (y : Y) :
    (P*T) i y * condLaw P T i y x = P i x * T x y := by
  unfold condLaw
  by_cases h : (P*T) i y = 0
  · have e : P i x * T x y ≤ (P*T) i y :=
      single_le_sum (f := fun u => P i u * T u y)
        (fun u _ => mul_nonneg ((hp i).1 u) ((ht u).1 y)) (mem_univ x)
    rw [h, zero_mul]
    exact le_antisymm (mul_nonneg ((hp i).1 x) ((ht x).1 y)) (e.trans h.le)
  · rw [ite_eq_right h, mul_div_cancel₀ _ h]

theorem expand_overlap (hp : Stoch P) (ht : Stoch T) (a : ℝ) (i j : I) :
    overlaps a P i j = ∑ y, ker a ((P*T) i y) ((P*T) j y) *
      overlap a (condLaw P T i y) (condLaw P T j y) := by
  change (∑ x, ker a (P i x) (P j x)) = _
  simp only [overlap, mul_sum]
  rw [sum_comm (s := (univ : Finset Y))]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ y, ker a (P i x) (P j x) * T x y := by rw [← mul_sum, (ht x).2, mul_one]
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rw [← ker_mul a ((stoch_mul hp ht i).1 y) ((stoch_mul hp ht j).1 y)
        ((cond_law hp ht i y).1 x) ((cond_law hp ht j y).1 x),
        disintegrate hp ht, disintegrate hp ht,
        ker_mul a ((hp i).1 x) ((hp j).1 x) ((ht x).1 y) ((ht x).1 y), ker_diag a ((ht x).1 y)]

def localGap (a : ℝ) (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (i j : I) (y : Y) : ℝ :=
  ker a ((P*T) i y) ((P*T) j y) * (1 - overlap a (condLaw P T i y) (condLaw P T j y))

theorem gap_sum (hp : Stoch P) (ht : Stoch T) (a : ℝ) (i j : I) :
    ∑ y, localGap a P T i j y = overlaps a (P*T) i j - overlaps a P i j := by
  rw [expand_overlap hp ht]
  simp only [localGap, mul_sub, mul_one, sum_sub_distrib]
  rfl

theorem localGap_nonneg (hp : Stoch P) (ht : Stoch T) (ha : 0 < a) (hb : a < 1)
    (i j : I) (y : Y) : 0 ≤ localGap a P T i j y :=
  mul_nonneg (ker_nonneg _ ((stoch_mul hp ht i).1 y) ((stoch_mul hp ht j).1 y))
    (sub_nonneg.mpr (overlap_le_one ha.le hb.le (cond_law hp ht i y) (cond_law hp ht j y)))

theorem classical_dpi (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T) (i j : I) :
    overlaps a P i j ≤ overlaps a (P*T) i j := by
  rw [← sub_nonneg, ← gap_sum hp ht]
  exact sum_nonneg fun y _ => localGap_nonneg hp ht ha hb i j y

theorem classical_permanent_dpi [Fintype I] [DecidableEq I]
    (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T) :
    (overlaps a P).permanent ≤ (overlaps a (P*T)).permanent :=
  permanent_mono (fun i j => overlap_nonneg a (hp i) (hp j)) (classical_dpi ha hb hp ht)

variable [Fintype I]

def share (w : I → ℝ) (c : I) (O : Matrix I Y ℝ) (y : Y) (j : I) : ℝ :=
  if (∑ k, w k * O k y) = 0 then (if j = c then 1 else 0)
  else w j * O j y / (∑ k, w k * O k y)

def posterior (w : I → ℝ) (c : I) (P : Matrix I X ℝ) (T : Matrix X Y ℝ) : Matrix Y X ℝ :=
  Matrix.of fun y x => ∑ j, share w c (P*T) y j * condLaw P T j y x

variable {w : I → ℝ} {O : Matrix I Y ℝ}

theorem share_law (hw : ∀ i, 0 < w i) (c : I) (ho : Stoch O) (y : Y) :
    Law (share w c O y) := by
  unfold Law share
  by_cases e : (∑ k, w k * O k y) = 0
  · simp only [ite_eq_left e]
    constructor
    · intro x
      split <;> norm_num
    · simp
  · simp only [ite_eq_right e]
    have hn : ∀ i, 0 ≤ w i * O i y := fun i => mul_nonneg (hw i).le ((ho i).1 y)
    refine ⟨fun i => div_nonneg (hn i) (sum_nonneg fun j _ => hn j), ?_⟩
    rw [← sum_div, div_self e]

theorem share_le_one (hw : ∀ i, 0 < w i) (c : I) (ho : Stoch O) (y : Y) (j : I) :
    share w c O y j ≤ 1 :=
  (single_le_sum (f := share w c O y) (fun i _ => (share_law hw c ho y).1 i)
    (mem_univ j)).trans_eq (share_law hw c ho y).2

theorem share_balance (hw : ∀ i, 0 < w i) (c : I) (ho : Stoch O) (y : Y) (i j : I) :
    w i * O i y * share w c O y j = w j * O j y * share w c O y i := by
  unfold share
  by_cases e : (∑ k, w k * O k y) = 0
  · have h := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hw k).le ((ho k).1 y))).mp e
    rw [h i (mem_univ i), h j (mem_univ j), zero_mul, zero_mul]
  · rw [ite_eq_right e, ite_eq_right e]
    ring

theorem share_square (hw : ∀ i, 0 < w i) (c : I) (ho : Stoch O) (y : Y) (i j : I) :
    w i * (O i y * share w c O y j)^2 ≤ w j * (O i y * O j y) := by
  have lm (k : I) : O i y * share w c O y k ≤ O i y :=
    mul_le_of_le_one_right ((ho i).1 y) (share_le_one hw c ho y k)
  calc
    _ = (w i * O i y * share w c O y j) * (O i y * share w c O y j) := by ring
    _ = (w j * O j y * share w c O y i) * (O i y * share w c O y j) := by
      rw [share_balance hw c ho y i j]
    _ ≤ w j * O j y * O i y := mul_le_mul
      (mul_le_of_le_one_right (mul_nonneg (hw j).le ((ho j).1 y)) (share_le_one hw c ho y i))
      (lm j) (mul_nonneg ((ho i).1 y) ((share_law hw c ho y).1 j))
      (mul_nonneg (hw j).le ((ho j).1 y))
    _ = _ := by ring

theorem posterior_stoch (hw : ∀ i, 0 < w i) (c : I) (hp : Stoch P) (ht : Stoch T) :
    Stoch (posterior w c P T) := by
  intro y
  have h := share_law hw c (stoch_mul hp ht) y
  constructor
  · intro x
    exact sum_nonneg fun j _ => mul_nonneg (h.1 j) ((cond_law hp ht j y).1 x)
  · change (∑ x, ∑ j, share w c (P*T) y j * condLaw P T j y x) = 1
    rw [sum_comm]
    simp_rw [← mul_sum, fun j => (cond_law hp ht j y).2, mul_one]
    exact h.2

def cost (w : I → ℝ) (c : I) (P : Matrix I X ℝ) (T : Matrix X Y ℝ)
    (i j : I) (y : Y) : ℝ :=
  ((P*T) i y * share w c (P*T) y j) * distance (condLaw P T i y) (condLaw P T j y)

theorem cost_self (w : I → ℝ) (c : I) (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (i : I) :
    ∑ y, cost w c P T i i y = 0 := by
  simp [cost, distance]

theorem cost_bound (ha : 0 < a) (hb : a < 1) (hw : ∀ i, 0 < w i) (c : I)
    (hp : Stoch P) (ht : Stoch T) (i j : I) :
    (w i * min a (1-a)) * (∑ y, cost w c P T i j y)^2 ≤
    4*w j * pairLoss (overlaps a P) (overlaps a (P*T)) i j := by
  let O := P*T
  have ho : Stoch O := stoch_mul hp ht
  let m := min a (1-a)
  have hm : 0 ≤ m := le_min ha.le (sub_nonneg.mpr hb.le)
  have hs : 0 ≤ w i * m := mul_nonneg (hw i).le hm
  have hl : ∀ y, (Real.sqrt (w i*m) * cost w c P T i j y)^2 ≤
      (4*w j * localGap a P T i j y) * ker a (O j y) (O i y) := by
    intro y
    let s := O i y * share w c O y j
    let r := condLaw P T i y
    let t := condLaw P T j y
    have hg := distance_gap ha hb (cond_law hp ht i y) (cond_law hp ht j y)
    rw [mul_pow, Real.sq_sqrt hs]
    calc
      _ = (w i * s^2) * (m * distance r t ^ 2) := by
        change w i * m * (s * distance r t)^2 = _
        ring
      _ ≤ (w j * (O i y * O j y)) * (4 * (1 - overlap a r t)) :=
        mul_le_mul (share_square hw c ho y i j) hg (mul_nonneg hm (sq_nonneg _))
          (mul_nonneg (hw j).le (mul_nonneg ((ho i).1 y) ((ho j).1 y)))
      _ = _ := by
        rw [← ker_pair a ((ho i).1 y) ((ho j).1 y)]
        change _ = 4*w j * (ker a (O i y) (O j y) * (1 - overlap a r t)) * _
        ring
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun y _ => mul_nonneg (show 0 ≤ 4*w j from mul_nonneg (by norm_num) (hw j).le)
      (localGap_nonneg hp ht ha hb i j y))
    (fun y _ => ker_nonneg a ((ho j).1 y) ((ho i).1 y))
    (fun y _ => hl y)
  rw [← mul_sum, mul_pow, Real.sq_sqrt hs, ← mul_sum, gap_sum hp ht, mul_assoc (4*w j)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (gap_times_reverse (fun k l => overlap_nonneg a (hp k) (hp l))
      (classical_dpi ha hb hp ht) i j) (mul_nonneg (by norm_num) (hw j).le))

theorem posterior_error (hw : ∀ i, 0 < w i) (c : I) (hp : Stoch P) (ht : Stoch T) (i : I) :
    distance (P i) ((P*T*posterior w c P T) i) ≤ ∑ j, ∑ y, cost w c P T i j y := by
  let O := P*T
  have ho : Stoch O := stoch_mul hp ht
  let s := fun y j => O i y * share w c O y j
  let r := condLaw P T
  have eq (x : X) : P i x - (O * posterior w c P T) i x =
      ∑ y, ∑ j, s y j * (r i y x - r j y x) := by
    have he (y : Y) : ∑ j, s y j * r i y x = P i x * T x y := by
      unfold s
      rw [← sum_mul, ← mul_sum, (share_law hw c ho y).2, mul_one]
      exact disintegrate hp ht i x y
    have hf (y : Y) : ∑ j, s y j * r j y x = O i y * posterior w c P T y x := by
      change _ = O i y * ∑ j, share w c O y j * r j y x
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp only [mul_sub, sum_sub_distrib, he, hf]
    rw [← mul_sum, (ht x).2, mul_one, Matrix.mul_apply]
  change (∑ x, |P i x - (O * posterior w c P T) i x|) ≤ _
  calc
    _ ≤ ∑ x, ∑ y, ∑ j, s y j * |r i y x - r j y x| := by
      refine sum_le_sum fun x _ => ?_
      rw [eq x]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s y j from
        mul_nonneg ((ho i).1 y) ((share_law hw c ho y).1 j))]
    _ = _ := by
      rw [sum_comm, sum_comm (s := (univ : Finset I))]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

end QuantumImmanantPetz
