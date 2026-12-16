module

public import QuantumImmanantPetz.Increase

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A two-point grid for each directed entry is sufficient for
coefficient recovery. Each pair uses two sites, one in each order.
Private sites allow independent choices of the diagonal before normalization. -/

def gridMass (a u v : ℝ) : ℝ :=
  if u = v then u else if u = 2 ^ a then 2 else 1

theorem grid_pair {a u v : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hu : u = 2 ^ a ∨ u = 2 ^ (1-a)) (hv : v = 2 ^ a ∨ v = 2 ^ (1-a)) :
    gridMass a u v ∈ Set.Icc (0:ℝ) 2 ∧ ker a (gridMass a u v) (gridMass a v u) = u := by
  have b {t : ℝ} (ht : t ≤ 1) : (2:ℝ)^t ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity, (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht).trans_eq
      (Real.rpow_one _)⟩
  by_cases e : u = v
  · subst v
    have h : u ∈ Set.Icc (0:ℝ) 2 := hu.elim (fun h => h.symm ▸ b ha.2.le)
      (fun h => h.symm ▸ b (by linarith only [ha.1] : 1-a ≤ 1))
    rw [gridMass, ite_eq_left rfl]
    exact ⟨h, ker_diag a h.1⟩
  · rw [gridMass, gridMass, ite_eq_right e, ite_eq_right (Ne.symm e)]
    by_cases h : u = 2 ^ a
    · have hn : v ≠ 2 ^ a := fun hv' => e (h.trans hv'.symm)
      rw [ite_eq_left h, ite_eq_right hn, ker, Real.one_rpow, mul_one, h]
      norm_num
    · have hv' : v = 2 ^ a := hv.resolve_right fun ev => e ((hu.resolve_left h).trans ev.symm)
      rw [ite_eq_right h, ite_eq_left hv', ker, Real.one_rpow, one_mul, hu.resolve_left h]
      norm_num

variable {I : Type} [Fintype I] [DecidableEq I]

def pairSite (a : ℝ) (M : Matrix I I ℝ) (i : I) (p : I × I) : ℝ :=
  if p.1 = p.2 then 0 else if i = p.1 ∨ i = p.2 then
    gridMass a (M i (if i = p.1 then p.2 else p.1)/2) (M (if i = p.1 then p.2 else p.1) i/2)
  else 0

def gridBase (I : Type) [Fintype I] : ℝ := 1 + (Fintype.card (I × I) : ℝ)*2

def gridLo (I : Type) [Fintype I] [DecidableEq I] (a : ℝ) (p : I × I) :=
  if p.1 = p.2 then gridBase I else 2 * 2 ^ a

def gridHi (I : Type) [Fintype I] [DecidableEq I] (a : ℝ) (p : I × I) :=
  if p.1 = p.2 then gridBase I + 1 else 2 * 2 ^ (1-a)

theorem grid_distinct {a : ℝ} (ha : a ≠ 1/2) (p : I × I) : gridLo I a p ≠ gridHi I a p := by
  unfold gridLo gridHi
  split
  · linarith
  · intro h
    have e := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 2)).injective
      (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
    apply ha
    linarith

variable {M : Matrix I I ℝ} {a : ℝ}

def onGrid (a : ℝ) (M : Matrix I I ℝ) :=
  ∀ p : I × I, M p.1 p.2 = gridLo I a p ∨ M p.1 p.2 = gridHi I a p

theorem grid_off (hm : onGrid a M) {i j : I} (h : i ≠ j) :
    M i j / 2 = 2 ^ a ∨ M i j / 2 = 2 ^ (1-a) := by
  have e := hm (i,j)
  simp only [gridLo, gridHi, ite_eq_right h] at e
  exact e.imp (fun e => by rw [e]; ring) (fun e => by rw [e]; ring)

theorem pairSite_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M) (i : I) (p : I × I) :
    pairSite a M i p ∈ Set.Icc (0:ℝ) 2 := by
  unfold pairSite
  split
  · norm_num
  next h =>
    split
    next he =>
      rcases he with rfl | rfl
      · rw [ite_eq_left rfl]
        exact (grid_pair ha (grid_off hm h) (grid_off hm (Ne.symm h))).1
      · rw [ite_eq_right (Ne.symm h)]
        exact (grid_pair ha (grid_off hm (Ne.symm h)) (grid_off hm h)).1
    · norm_num

theorem grid_site_sum (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M) {i j : I} (h : i ≠ j) :
    overlap a (pairSite a M i) (pairSite a M j) = M i j := by
  let f := fun p => ker a (pairSite a M i p) (pairSite a M j p)
  have he (p : I × I) (hp : p = (i,j) ∨ p = (j,i)) : f p = M i j/2 := by
    have e := (grid_pair ha (grid_off hm h) (grid_off hm h.symm)).2
    rcases hp with rfl|rfl <;> simpa [f, pairSite, h, h.symm] using e
  have hn (p : I × I) (h₁ : p ≠ (i,j)) (h₂ : p ≠ (j,i)) : f p = 0 := by
    have hz (k : I) (hk : ¬(k = p.1 ∨ k = p.2)) : pairSite a M k p = 0 := by
      unfold pairSite
      rw [ite_eq_right hk]
      split <;> rfl
    by_cases hl : i = p.1 ∨ i = p.2
    · have hr : ¬(j = p.1 ∨ j = p.2) := by
        rintro (e|e) <;> rcases hl with b|b
        · exact h (b.trans e.symm)
        · exact h₂ (Prod.ext e.symm b.symm)
        · exact h₁ (Prod.ext b.symm e.symm)
        · exact h (b.trans e.symm)
      unfold f
      rw [hz _ hr, ker_zero_right ha.2]
    · unfold f
      rw [hz _ hl, ker_zero_left ha.1]
  change ∑ p, f p = _
  rw [← add_sum_erase univ f (mem_univ (i,j)), sum_eq_single_of_mem (j,i)
    (mem_erase.mpr ⟨by simp [h.symm], mem_univ _⟩) (fun p hp h' => hn p (mem_erase.mp hp).1 h'),
    he _ (Or.inl rfl), he _ (Or.inr rfl), add_halves]

theorem grid_lift (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M) :
    ∃ P : Matrix I ((I × I) ⊕ I) ℝ, Stoch P ∧ ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
       ∀ i j, overlaps a P i j = ker a (d i) (d j) * M i j := by
  let v : I → ℝ := fun i => M i i - ∑ p, pairSite a M i p
  let d : I → ℝ := fun i => (M i i)⁻¹
  have hd (i : I) : gridBase I ≤ M i i := by
    have e := hm (i,i)
    simp only [gridLo, gridHi, ↓reduceIte] at e
    rcases e with h|h <;> linarith
  have hp (i : I) : 0 < M i i := lt_of_lt_of_le (by unfold gridBase; positivity) (hd i)
  have hv (i : I) : 0 ≤ v i := by
    have h : ∑ p, pairSite a M i p ≤ ∑ _ : I × I, (2:ℝ) :=
      sum_le_sum fun p _ => (pairSite_bound ha hm i p).2
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact sub_nonneg.mpr (h.trans ((le_add_of_nonneg_left zero_le_one).trans (hd i)))
  let Q : Matrix I ((I × I) ⊕ I) ℝ :=
    Matrix.of fun i => Sum.elim (pairSite a M i) (fun k => v i * atom i k)
  let P := Matrix.of fun i z => d i * Q i z
  have hd' (i : I) : 0 < d i := inv_pos.mpr (hp i)
  have hq (i z) : 0 ≤ Q i z := by
    cases z with
    | inl p => exact (pairSite_bound ha hm i p).1
    | inr k => exact mul_nonneg (hv i) ((atom_law i).1 k)
  have hs : Stoch P := by
    intro i
    refine ⟨fun z => mul_nonneg (hd' i).le (hq i z), ?_⟩
    simp only [P, Matrix.of_apply, ← mul_sum, Fintype.sum_sum_type, Q, Sum.elim_inl,
      Sum.elim_inr, (atom_law i).2, mul_one]
    have ev : (∑ p, pairSite a M i p) + v i = M i i := by unfold v; abel
    rw [ev, show d i = (M i i)⁻¹ from rfl, inv_mul_cancel₀ (hp i).ne']
  refine ⟨P, hs, d, hd', fun i j => ?_⟩
  by_cases e : i = j
  · subst j
    rw [ker_diag a (hd' i).le, show d i = (M i i)⁻¹ from rfl, inv_mul_cancel₀ (hp i).ne']
    exact overlap_self _ (hs i)
  have hQ : overlap a (Q i) (Q j) = M i j := by
    rw [overlap, Fintype.sum_sum_type]
    refine Eq.trans (congrArg₂ (· + ·) (grid_site_sum ha hm e) (sum_eq_zero fun k _ => ?_))
      (add_zero _)
    change ker a (v i * atom i k) (v j * atom j k) = 0
    by_cases hi : i = k
    · subst k
      rw [show atom j i = 0 from ite_eq_right (Ne.symm e), mul_zero, ker_zero_right ha.2]
    · rw [show atom i k = 0 from ite_eq_right hi, mul_zero, ker_zero_left ha.1]
  rw [← hQ, overlap, mul_sum]
  exact sum_congr rfl fun z _ => ker_mul a (hd' i).le (hd' j).le (hq i z) (hq j z)

end QuantumImmanantPetz
