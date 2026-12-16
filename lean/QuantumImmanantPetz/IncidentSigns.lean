module

public import QuantumImmanantPetz.MaskedGrid

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Weight each incident derivative by its corresponding entry.
Every moved vertex then counts once as a tail and once as a head. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {a : ℝ} {c : H → ℝ}

def incidentMatrix (M : Matrix I I ℝ) (i : I) := Matrix.of fun x y =>
  (if x = i ∧ y ≠ i then M x y else 0) + (if y = i ∧ x ≠ i then M x y else 0)

theorem incident_sum (M : Matrix I I ℝ) (i : I) (g : Perm I) :
    ∑ x, (∏ k ∈ univ.erase x, M k (g k)) * incidentMatrix M i x (g x) =
      if g i = i then 0 else 2 * term M g := by
  let f := fun x => ∏ k ∈ univ.erase x, M k (g k)
  have h₁ (x : I) : f x * M x (g x) = term M g := prod_erase_mul _ _ (mem_univ x)
  simp only [incidentMatrix,Matrix.of_apply,mul_add,sum_add_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem (g.symm i) (mem_univ _)]
  · change f i * _ + f (g.symm i) * _ = _
    have he : g.symm i = i ↔ g i = i := by rw [g.symm_apply_eq,eq_comm]
    by_cases e : g i = i
    · simp [e,he.mpr e]
    · rw [ite_eq_left ⟨rfl,e⟩,ite_eq_left ⟨g.apply_symm_apply i,mt he.mp e⟩,
        h₁,h₁,ite_eq_right e,two_mul]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx (g.eq_symm_apply.mpr h.1)),mul_zero]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx h.1),mul_zero]

theorem incident_sign (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a c)
    {X : Type} [Fintype X] {P : Matrix I X ℝ} (hp : Stoch P) (i : I) :
    ∑ g ∈ univ.filter (fun g : H => g.val i ≠ i), c g * term (overlaps a P) g.val ≤ 0 := by
  let M := overlaps a P
  have hp' (x y : I) : 0 ≤ M x y := overlap_nonneg _ (hp x) (hp y)
  have h₁ (x : I) : incidentMatrix M i x x = 0 := by simp [incidentMatrix]
  have h₂ (x y : I) : 0 ≤ incidentMatrix M i x y := by
    simp only [incidentMatrix,Matrix.of_apply]
    exact add_nonneg (ite_nonneg (hp' x y) le_rfl) (ite_nonneg (hp' x y) le_rfl)
  have h₃ (e : a = 1/2) (x y : I) : incidentMatrix M i x y = incidentMatrix M i y x := by
    have he : M x y = M y x := by
      change overlap a (P x) (P y) = overlap a (P y) (P x)
      have h := overlap_flip a (P y) (P x)
      rwa [show 1-a = a by linarith] at h
    simp only [incidentMatrix,Matrix.of_apply,he,add_comm]
  have h := direction_nonpos h₁ h₂ h₃ ((classical_derivative_iff ha c).mp hd X P hp)
  rw [direction_expand] at h
  dsimp only [M] at h
  simp_rw [incident_sum] at h
  apply nonpos_of_mul_nonpos_right _ (by norm_num : (0:ℝ) < 2)
  rw [sum_filter,mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h
  by_cases e : g.val i = i
  · simp [e]
  · simp [e]; ring

theorem masked_sign (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a c)
    (W : I → I → Prop) (hr : ∀ i, W i i) (hs : ∀ i j, W i j → W j i)
    (i : I) {M : Matrix I I ℝ} (hm : onGrid a M) :
    ∑ g ∈ univ.filter (fun g : H => g.val i ≠ i ∧ ∀ x, W x (g.val x)),
      c g * term M g.val ≤ 0 := by
  obtain ⟨P,hp,d,hd',e⟩ := masked_lift W hr hs ha hm
  have h := incident_sign ha hd hp i
  have ht (g : H) : term (overlaps a P) g.val = (∏ i, d i) * term (masked W M) g.val := by
    have hk : ∏ i, ker a (d i) (d (g.val i)) = ∏ i, d i := by
      simp only [ker,prod_mul_distrib]
      rw [Equiv.prod_comp g.val (fun i => d i ^ (1-a)),← prod_mul_distrib]
      exact prod_congr rfl fun i _ => ker_diag a (hd' i).le
    simp only [term,e,prod_mul_distrib,hk]
  apply nonpos_of_mul_nonpos_right _ (prod_pos (s := univ) (f := d) (fun i _ => hd' i))
  rw [sum_filter,mul_sum]
  rw [sum_filter] at h
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h
  rw [ht]
  by_cases hW : ∀ x, W x (g.val x)
  · have e' : term (masked W M) g.val = term M g.val :=
      prod_congr rfl fun x _ => ite_eq_left (hW x)
    simp only [hW,implies_true,and_true,e',mul_ite,mul_zero,mul_left_comm]
  · have hW' := hW
    push Not at hW'
    obtain ⟨x,hx⟩ := hW'
    have e' : term (masked W M) g.val = 0 := prod_eq_zero (mem_univ x) (ite_eq_right hx)
    simp [hW,e']

end QuantumImmanantPetz
