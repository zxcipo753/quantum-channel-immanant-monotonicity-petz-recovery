module

public import QuantumImmanantPetz.ClassicalRows

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Reduce a finite conic combination without changing its value.
At minimum cardinality its weighted generators are independent. -/

variable {X J : Type} [Fintype X] [Fintype J]

omit [Fintype X] [Fintype J] in
theorem positive_relation {v : X → J → ℝ} {s : Finset X}
    (h : ¬LinearIndepOn ℝ v (s : Set X)) :
    ∃ u : X → ℝ, (∑ x ∈ s, u x • v x) = 0 ∧ ∃ x ∈ s, 0 < u x := by
  rw [linearIndepOn_finset_iff] at h
  push Not at h
  obtain ⟨u,he,x,hx,hu⟩ := h
  rcases hu.lt_or_gt with h'|h'
  · refine ⟨fun y => -u y,?_,x,hx,neg_pos.mpr h'⟩
    simp only [neg_smul,sum_neg_distrib,he,neg_zero]
  exact ⟨u,he,x,hx,h'⟩

theorem conic_reduction (v : X → J → ℝ) :
    ∃ s : Finset X, s.card ≤ Fintype.card J ∧ ∃ w : X → ℝ,
      (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x • v x) = ∑ x, v x := by
  let choices := (univ : Finset X).powerset.filter fun s =>
    ∃ w : X → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x • v x) = ∑ x, v x
  have hu : (univ : Finset X) ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),fun _ => 1,fun _ _ => zero_le_one,?_⟩
    simp
  obtain ⟨s,hs,hm⟩ := exists_min_image choices Finset.card ⟨_,hu⟩
  obtain ⟨w,hp,he⟩ := (mem_filter.mp hs).2
  refine ⟨s,?_,w,hp,he⟩
  have hi : LinearIndepOn ℝ (fun x => w x • v x) (s : Set X) := by
    by_contra h
    obtain ⟨u,hz,x,hx,hx'⟩ := positive_relation h
    obtain ⟨y,hy,hmax⟩ := exists_max_image s u ⟨x,hx⟩
    have h₁ := hx'.trans_le (hmax x hx)
    let r := fun z => (1 - (u y)⁻¹ * u z) * w z
    have h₂ (z : X) (hz' : z ∈ s) : 0 ≤ r z := mul_nonneg
      (sub_nonneg.mpr ((inv_mul_le_iff₀ h₁).mpr (by rw [mul_one]; exact hmax z hz'))) (hp z hz')
    have h₃ : (∑ z ∈ s, r z • v z) = ∑ z, v z := by
      have e (z : X) : r z • v z = w z • v z - (u y)⁻¹ • (u z • (w z • v z)) := by
        unfold r
        rw [mul_smul,sub_smul,one_smul,mul_smul]
      simp_rw [e]
      rw [sum_sub_distrib,← smul_sum,hz,smul_zero,sub_zero,he]
    have hr : r y = 0 := by simp [r,h₁.ne']
    have h₄ : s.erase y ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),r,
        fun z hz' => h₂ z (mem_erase.mp hz').2,?_⟩
      rwa [← sum_erase_add _ _ hy,hr,zero_smul,add_zero] at h₃
    exact (card_erase_lt_of_mem hy).not_ge (hm _ h₄)
  have hb := LinearIndependent.fintype_card_le_finrank hi
  simpa [Module.finrank_pi] using hb

theorem reduce_coordinates (v : X → J → ℝ) :
    ∃ s : Finset X, s.card ≤ Fintype.card J ∧ ∃ w : X → ℝ,
      (∀ x ∈ s, 0 ≤ w x) ∧ ∀ j, ∑ x : s, w x.val * v x.val j = ∑ x, v x j := by
  obtain ⟨s,hs,w,hp,he⟩ := conic_reduction v
  refine ⟨s,hs,w,hp,fun j => ?_⟩
  have h := congrFun he j
  rw [Finset.sum_apply,Finset.sum_apply] at h
  rw [sum_coe_sort s (fun x => w x * v x j)]
  exact h

end QuantumImmanantPetz
