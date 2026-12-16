module

public import QuantumImmanantPetz.ArithmeticErrors
public import QuantumImmanantPetz.CubeMoments
public import QuantumImmanantPetz.DenseTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Error propagation for a deleted-arrow product. The coefficient
mass can be any upper bound for the sum of absolute coefficients. -/

open Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {c : H → ℝ} {A Z : Matrix I I ℝ} {δ b : ℝ}

def entryControl (δ : ℝ) (Z A : Matrix I I ℝ) := 0 ≤ δ ∧
  ∀ i j, 0 ≤ Z i j ∧ Z i j ≤ A i j ∧ A i j ≤ 1 ∧ A i j - Z i j ≤ δ

omit [Fintype I] in
theorem deleted_product_error (h : entryControl δ Z A) (g : Perm I) (s : Finset I) :
    |(∏ k ∈ s, A k (g k)) - ∏ k ∈ s, Z k (g k)| ≤ (s.card:ℝ) * δ := by
  have hz (i : I) := h.2 i (g i)
  have h₁ (t : Finset I) := prod_le_prod₀ (s := t)
    (fun i _ => (hz i).1) (fun i _ => (hz i).2.1)
  rw [abs_of_nonneg (sub_nonneg.mpr (h₁ s))]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : (∏ k ∈ s, A k (g k)) ≤ 1 := prod_le_one₀
      (fun k _ => (hz k).1.trans (hz k).2.1) (fun k _ => (hz k).2.2.1)
    have hu := mul_le_of_le_one_right (sub_nonneg.mpr (hz i).2.1) ha
    have hv := mul_le_of_le_one_left (sub_nonneg.mpr (h₁ s))
      ((hz i).2.1.trans (hz i).2.2.1)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [ih,hu,hv,(hz i).2.2.2]

theorem arrow_error (h : entryControl δ Z A) (hb : ∑ g, |c g| ≤ b) (i j : I) :
    |arrowDerivative c A i j - arrowDerivative c Z i j| ≤ Fintype.card I * b * δ := by
  have hδ := h.1
  unfold arrowDerivative
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ g : H, |c g| * (Fintype.card I * δ) := by
      refine sum_le_sum fun g _ => ?_
      split
      · rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left ((deleted_product_error h g.val _).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hδ)) (abs_nonneg _)
      · rw [sub_zero,abs_zero]
        positivity
    _ ≤ _ := by
      rw [← sum_mul,mul_comm (Fintype.card I : ℝ) b,mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem edge_error (h : entryControl δ Z A) (hb : ∑ g, |c g| ≤ b) (a : ℝ) (i j : I) :
    |edgeRow a c i j A - edgeRow a c i j Z| ≤ 2*Fintype.card I*b*δ := by
  have h₁ := arrow_error h hb i j
  have h₂ := arrow_error h hb j i
  unfold edgeRow
  split
  · rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · linarith only [h₁,abs_nonneg (arrowDerivative c A i j - arrowDerivative c Z i j)]

variable {J : Type} [Fintype J]

def arithmeticTest (a : ℝ) (c : H → ℝ) (b : ℝ) (δ : ℕ → ℝ)
    (Z : ℕ → (J → ℝ) → Matrix I I ℝ) :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (u v : J → ℕ) (i j : I), i ≠ j →
    cubeRow u v (fun x => edgeRow a c i j (Z m x)) ≤ 2*Fintype.card I*b*δ m

theorem arithmetic_iff {a : ℝ} {r : ℕ → ℝ}
    {Z : ℕ → (J → ℝ) → Matrix I I ℝ} {M : (J → ℝ) → Matrix I I ℝ}
    (hb : ∑ g, |c g| ≤ b) (hr : Tendsto r atTop (𝓝 0))
    (hc : ∀ m, Continuous (Z m)) (he : ∀ m, ∀ x ∈ rowCube J, entryControl (r m) (Z m x) (M x)) :
    arithmeticTest a c b r Z ↔ ∀ x ∈ rowCube J, localSigns a c (M x) := by
  constructor
  · intro h x hx
    apply (sign_rows _ _ _).mpr
    intro i j hij
    have ht : Tendsto (fun m => 2 * (2*Fintype.card I*b*r m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hr.const_mul (2*Fintype.card I*b)).const_mul 2
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h₁ : edgeRow a c i j (Z m x) ≤ 2*Fintype.card I*b*r m :=
      (cube_row_iff ((row_continuous a c i j).comp (hc m)) _).mp
        (fun u v => h m hm u v i j hij) x hx
    have h₂ := (abs_le.mp (edge_error (he m x hx) hb a i j)).2
    linarith
  · intro h m _ u v i j hij
    refine (cube_row_iff ((row_continuous a c i j).comp (hc m)) _).mpr ?_ u v
    intro x hx
    have h₁ := (sign_rows _ _ _).mp (h x hx) i j hij
    have h₂ := (abs_le.mp (edge_error (he m x hx) hb a i j)).1
    change edgeRow a c i j (Z m x) ≤ _
    linarith

end QuantumImmanantPetz
