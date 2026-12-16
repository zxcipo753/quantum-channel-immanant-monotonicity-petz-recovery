module

public import QuantumImmanantPetz.MatchActions

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Removing a symmetric set of pair sites from a directed grid
keeps all remaining entries independent up to row normalization. -/

variable {I : Type} [Fintype I] [DecidableEq I] (W : I → I → Prop)
    {a : ℝ} {M : Matrix I I ℝ}

def masked (M : Matrix I I ℝ) := Matrix.of fun i j => if W i j then M i j else 0

def maskedSite (a : ℝ) (M : Matrix I I ℝ) (i : I) (p : I × I) :=
  if W p.1 p.2 then pairSite a M i p else 0

omit [Fintype I] [DecidableEq I] in
theorem masked_at (M : Matrix I I ℝ) (i j : I) :
    masked W M i j = if W i j then M i j else 0 := rfl

theorem maskedSite_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M)
    (i : I) (p : I × I) : maskedSite W a M i p ∈ Set.Icc (0:ℝ) 2 := by
  unfold maskedSite
  split
  · exact pairSite_bound ha hm i p
  · norm_num

theorem masked_site_sum (hs : ∀ i j, W i j → W j i) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M) {i j : I} (h : i ≠ j) :
    overlap a (maskedSite W a M i) (maskedSite W a M j) = masked W M i j := by
  let f := fun p => ker a (maskedSite W a M i p) (maskedSite W a M j p)
  have he (p : I × I) (hp : p = (i,j) ∨ p = (j,i)) : f p = masked W M i j/2 := by
    have e := (grid_pair ha (grid_off hm h) (grid_off hm h.symm)).2
    have e' : W j i ↔ W i j := ⟨hs _ _,hs _ _⟩
    rcases hp with rfl|rfl <;> by_cases hw : W i j
    · simpa [f,maskedSite,masked,pairSite,h,h.symm,hw] using e
    · simp [f,maskedSite,masked,hw,ker_zero_left ha.1]
    · simpa [f,maskedSite,masked,pairSite,h,h.symm,hw,e'.mpr hw] using e
    · simp [f,maskedSite,masked,hw,mt e'.mp hw,ker_zero_left ha.1]
  have hn (p : I × I) (h₁ : p ≠ (i,j)) (h₂ : p ≠ (j,i)) : f p = 0 := by
    have hz (k : I) (hk : ¬(k = p.1 ∨ k = p.2)) : maskedSite W a M k p = 0 := by
      unfold maskedSite
      split
      · unfold pairSite
        rw [ite_eq_right hk]
        split <;> rfl
      · rfl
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

theorem masked_lift (hr : ∀ i, W i i) (hs : ∀ i j, W i j → W j i) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hm : onGrid a M) :
    ∃ P : Matrix I ((I × I) ⊕ I) ℝ, Stoch P ∧ ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
       ∀ i j, overlaps a P i j = ker a (d i) (d j) * masked W M i j := by
  let v : I → ℝ := fun i => M i i - ∑ p, maskedSite W a M i p
  let d : I → ℝ := fun i => (M i i)⁻¹
  have hd (i : I) : gridBase I ≤ M i i := by
    have e := hm (i,i)
    simp only [gridLo, gridHi, ite_true] at e
    rcases e with h|h <;> linarith
  have hp (i : I) : 0 < M i i := lt_of_lt_of_le (by unfold gridBase; positivity) (hd i)
  have hv (i : I) : 0 ≤ v i := by
    have h : ∑ p, maskedSite W a M i p ≤ ∑ _ : I × I, (2:ℝ) :=
      sum_le_sum fun p _ => (maskedSite_bound W ha hm i p).2
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact sub_nonneg.mpr (h.trans ((le_add_of_nonneg_left zero_le_one).trans (hd i)))
  let Q : Matrix I ((I × I) ⊕ I) ℝ :=
    Matrix.of fun i => Sum.elim (maskedSite W a M i) (fun k => v i * atom i k)
  let P := Matrix.of fun i z => d i * Q i z
  have hd' (i : I) : 0 < d i := inv_pos.mpr (hp i)
  have hq (i z) : 0 ≤ Q i z := by
    cases z with
    | inl p => exact (maskedSite_bound W ha hm i p).1
    | inr k => exact mul_nonneg (hv i) ((atom_law i).1 k)
  have hst : Stoch P := by
    intro i
    refine ⟨fun z => mul_nonneg (hd' i).le (hq i z), ?_⟩
    simp only [P, Matrix.of_apply, ← mul_sum, Fintype.sum_sum_type, Q, Sum.elim_inl,
      Sum.elim_inr, (atom_law i).2, mul_one]
    have ev : (∑ p, maskedSite W a M i p) + v i = M i i := by unfold v; abel
    rw [ev, show d i = (M i i)⁻¹ from rfl, inv_mul_cancel₀ (hp i).ne']
  refine ⟨P, hst, d, hd', fun i j => ?_⟩
  by_cases e : i = j
  · subst j
    rw [masked,Matrix.of_apply,ite_eq_left (hr i),ker_diag a (hd' i).le, show d i = (M i i)⁻¹ from rfl, inv_mul_cancel₀ (hp i).ne']
    exact overlap_self _ (hst i)
  have hQ : overlap a (Q i) (Q j) = masked W M i j := by
    rw [overlap, Fintype.sum_sum_type]
    refine Eq.trans (congrArg₂ (· + ·) (masked_site_sum W hs ha hm e) (sum_eq_zero fun k _ => ?_))
      (add_zero _)
    change ker a (v i * atom i k) (v j * atom j k) = 0
    by_cases hi : i = k
    · subst k
      rw [show atom j i = 0 from ite_eq_right (Ne.symm e), mul_zero, ker_zero_right ha.2]
    · rw [show atom i k = 0 from ite_eq_right hi, mul_zero, ker_zero_left ha.1]
  rw [← hQ, overlap, mul_sum]
  exact sum_congr rfl fun z _ => ker_mul a (hd' i).le (hd' j).le (hq i z) (hq j z)

end QuantumImmanantPetz
