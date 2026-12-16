module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Finite interpolation and extremum tests for separately affine functions. -/

variable {J : Type} [DecidableEq J]

def separateLinear (f : (J → ℝ) → ℝ) : Prop :=
  ∀ (x : J → ℝ) (i : J), ∃ m b : ℝ, ∀ t : ℝ, f (Function.update x i t) = m*t + b

theorem separate_sum {K : Type} [Fintype K] (f : K → (J → ℝ) → ℝ) (c : K → ℝ)
    (h : ∀ k, separateLinear (f k)) :
    separateLinear (fun x => ∑ k, c k * f k x) := by
  intro x i
  choose m b e using fun k => h k x i
  refine ⟨∑ k, c k * m k, ∑ k, c k * b k, fun t => ?_⟩
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [e, mul_add, mul_assoc]

theorem separate_product {K : Type} (S : Finset K) (p : K → J) (hp : Function.Injective p) :
    separateLinear (fun x => ∏ k ∈ S, x (p k)) := by
  intro x i
  by_cases e : ∃ k ∈ S, p k = i
  · obtain ⟨l, hl, rfl⟩ := e
    refine ⟨∏ k ∈ S.erase l, x (p k), 0, fun t => ?_⟩
    dsimp only
    rw [← prod_erase_mul _ _ hl, Function.update_self, add_zero]
    refine congrArg (· * t) (prod_congr rfl fun k hk => ?_)
    exact Function.update_of_ne (hp.ne (mem_erase.mp hk).1) _ _
  · refine ⟨0, ∏ k ∈ S, x (p k), fun t => ?_⟩
    rw [zero_mul, zero_add]
    exact prod_congr rfl fun k hk => Function.update_of_ne (fun h => e ⟨k,hk,h⟩) _ _

variable [Fintype J] {f : (J → ℝ) → ℝ}

theorem interpolate_grid (hf : separateLinear f) (l u : J → ℝ) (hn : ∀ k, l k ≠ u k)
    (h : ∀ x, (∀ i, x i = l i ∨ x i = u i) → f x = 0) (x : J → ℝ) : f x = 0 := by
  have claim (s : Finset J) : ∀ y, (∀ i, i ∉ s → y i = l i ∨ y i = u i) → f y = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun y hy => h y fun i => hy i (notMem_empty _)
    | @insert i s _ ih =>
      intro y hy
      obtain ⟨m,b,e⟩ := hf y i
      have z (t : ℝ) (ht : t = l i ∨ t = u i) : m*t + b = 0 := by
        rw [← e]
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ht
        · rw [Function.update_of_ne hji]
          exact hy j (by simp [hji, hj])
      have h₁ := z (l i) (Or.inl rfl)
      have h₂ := z (u i) (Or.inr rfl)
      have hm : m = 0 := (mul_eq_zero.mp (show m * (l i-u i) = 0 by linarith only [h₁,h₂])).resolve_right
        (sub_ne_zero.mpr (hn i))
      have he := e (y i)
      rw [Function.update_eq_self] at he
      rw [hm, zero_mul, zero_add] at he h₁
      exact he.trans h₁
  exact claim univ x fun i hi => (hi (mem_univ i)).elim

theorem corner_antitone (hf : separateLinear f)
    (h : ∀ x y : J → ℝ, (∀ i, x i = 0 ∨ x i = 1) → (∀ i, y i = 0 ∨ y i = 1) →
      (∀ i, x i ≤ y i) → f y ≤ f x)
    {x y : J → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ 1) (hle : ∀ i, x i ≤ y i) :
    f y ≤ f x := by
  have claim (s : Finset J) : ∀ u v : J → ℝ, (∀ i, 0 ≤ u i) → (∀ i, v i ≤ 1) →
      (∀ i, u i ≤ v i) → (∀ i, i ∉ s → u i = 0 ∨ u i = 1) →
      (∀ i, i ∉ s → v i = 0 ∨ v i = 1) → f v ≤ f u := by
    induction s using Finset.induction_on with
    | empty =>
      exact fun u v _ _ hu bu bv => h u v (fun i => bu i (notMem_empty _))
        (fun i => bv i (notMem_empty _)) hu
    | @insert i s _ ih =>
      intro u v hu hv huv bu bv
      obtain ⟨m,b,em⟩ := hf u i
      obtain ⟨n,c,en⟩ := hf v i
      have e (l r : ℝ) (hl : l = 0 ∨ l = 1) (hr : r = 0 ∨ r = 1) (hlr : l ≤ r) :
          n*r + c ≤ m*l + b := by
        rw [← en, ← em]
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            rw [Function.update_self]
            rcases hl with rfl|rfl <;> norm_num
          · rw [Function.update_of_ne hj]
            exact hu j
        · intro j
          by_cases hj : j = i
          · subst j
            rw [Function.update_self]
            rcases hr with rfl|rfl <;> norm_num
          · rw [Function.update_of_ne hj]
            exact hv j
        · intro j
          by_cases hj : j = i
          · subst j
            simpa only [Function.update_self] using hlr
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
            exact huv j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa only [Function.update_self] using hl
          · rw [Function.update_of_ne hji]
            exact bu j (by simp [hji,hj])
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa only [Function.update_self] using hr
          · rw [Function.update_of_ne hji]
            exact bv j (by simp [hji,hj])
      have ee := en (v i)
      have ef := em (u i)
      rw [Function.update_eq_self] at ee ef
      rw [ee, ef]
      linarith only [
        mul_le_mul_of_nonneg_left (e 0 0 (Or.inl rfl) (Or.inl rfl) le_rfl) (sub_nonneg.mpr (hv i)),
        mul_le_mul_of_nonneg_left (e 0 1 (Or.inl rfl) (Or.inr rfl) zero_le_one) (sub_nonneg.mpr (huv i)),
        mul_le_mul_of_nonneg_left (e 1 1 (Or.inr rfl) (Or.inr rfl) le_rfl) (hu i)]
  exact claim univ x y hx hy hle (fun i hi => (hi (mem_univ i)).elim)
    (fun i hi => (hi (mem_univ i)).elim)

end QuantumImmanantPetz
