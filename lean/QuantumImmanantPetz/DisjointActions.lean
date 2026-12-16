module

public import QuantumImmanantPetz.CentralSwap
public import QuantumImmanantPetz.NormalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The factor condition uses the actual subgroups of the action
and the restrictions of its normalized real character. The multiplication
map records uniqueness as well as existence of the splitting. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}


def twoFactors (U : H →* unitary (Matrix D D ℂ)) :=
  ∃ A B : Subgroup H, (∃ x : A, x.val ≠ 1) ∧ (∃ y : B, y.val ≠ 1) ∧
    Function.Bijective (fun p : A × B => p.1.val * p.2.val) ∧
    (∀ x : A, x.val ≠ 1 → charReal U x.val ≤ 0) ∧
    (∀ y : B, y.val ≠ 1 → charReal U y.val ≤ 0) ∧
    ∀ (x : A) (y : B), Disjoint x.val.val.support y.val.val.support ∧
      charReal U (x.val*y.val) = charReal U x.val * charReal U y.val

def fiveCases (U : H →* unitary (Matrix D D ℂ)) :=
  (∀ g : H, g = 1) ∨
  (∃ N : Subgroup H, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧
      (Fintype.card H : ℝ) * ((Fintype.card N : ℝ)-1) =
        (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2)) ∨
  twoFactors U

omit [Fintype I] [DecidableEq I] in
theorem disjoint_bijective (A B : Subgroup H)
    (hd : ∀ x : A, ∀ y : B, x.val.val.Disjoint y.val.val)
    (hs : ∀ g : H, ∃ x : A, ∃ y : B, x.val*y.val = g) :
    Function.Bijective (fun p : A × B => p.1.val * p.2.val) := by
  constructor
  · rintro ⟨x,y⟩ ⟨p,q⟩ he
    change x.val * y.val = p.val * q.val at he
    have h₁ : (p⁻¹*x).val * (y*q⁻¹).val = 1 := by
      change p.val⁻¹*x.val*(y.val*q.val⁻¹) = 1
      rw [mul_assoc,← mul_assoc x.val,he,mul_inv_cancel_right,inv_mul_cancel]
    have h₂ : (p⁻¹*x).val.val * (y*q⁻¹).val.val = 1 := congrArg Subtype.val h₁
    obtain ⟨h₃,h₄⟩ := (hd _ _).mul_eq_one_iff.mp h₂
    have h₅ : p⁻¹*x = 1 := Subtype.ext (Subtype.ext h₃)
    have h₆ : y*q⁻¹ = 1 := Subtype.ext (Subtype.ext h₄)
    exact Prod.ext (inv_mul_eq_one.mp h₅).symm (mul_inv_eq_one.mp h₆)
  · intro g
    obtain ⟨x,y,h⟩ := hs g
    exact ⟨(x,y),h⟩

theorem split_signs [Nonempty D] (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (hl : Fintype.card I ≤ 5)
    {s g : H} (hs : s.val.IsSwap) (hg : s.val.Disjoint g.val)
    (hn : g ≠ 1) : charReal U g ≤ 0 := by
  have h := card_le_univ (s.val*g.val).support
  rw [hg.card_support_mul,Perm.card_support_eq_two.mpr hs] at h
  have h' := Perm.two_le_card_support_of_ne_one (show g.val ≠ 1 from fun e => hn (Subtype.ext e))
  rcases (show g.val.support.card = 2 ∨ g.val.support.card = 3 by omega) with e|e
  · exact swap_nonpositive ha hd g (Perm.card_support_eq_two.mp e)
  · exact single_cycle_necessary ha (charReal_inv U) hd g
      (card_support_eq_three_iff.mp e).isCycle e.ge

theorem split_positive [Nonempty D] (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) {g : H} (hne : g ≠ 1) (hp : 0 < charReal U g) : twoFactors U := by
  obtain ⟨s,hs,hc⟩ := central_swap_of_positive hu ha hd hl hne hp
  have h₁ := swap_square hs
  have h₂ := inv_eq_of_mul_eq_one_right h₁
  let A : Subgroup H :=
    { carrier := {x | x = 1 ∨ x = s}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (rfl|rfl) (rfl|rfl) <;> simp [h₁]
      inv_mem' := by
        rintro x (rfl|rfl) <;> simp [h₂] }
  let B : Subgroup H :=
    { carrier := {x | s.val.Disjoint x.val}
      one_mem' := Perm.disjoint_one_right _
      mul_mem' := by intro x y hx hy; exact Perm.Disjoint.mul_right hx hy
      inv_mem' := by intro x hx; exact Perm.Disjoint.inv_right hx }
  have hdj (x : A) (y : B) : x.val.val.Disjoint y.val.val := by
    rcases (show x.val = 1 ∨ x.val = s from x.property) with e|e
    · rw [e]; exact Perm.disjoint_one_left _
    · rw [e]; exact y.property
  have hsur (k : H) : ∃ x : A, ∃ y : B, x.val*y.val = k := by
    rcases centralizer_split hs (hc k) with e|e
    · exact ⟨1,⟨k,e⟩,one_mul _⟩
    · exact ⟨⟨s,Or.inr rfl⟩,⟨s*k,e⟩,by change s*(s*k) = k; rw [← mul_assoc,h₁,one_mul]⟩
  have hn (x : A) (h : x.val ≠ 1) : charReal U x.val ≤ 0 := by
    rw [(show x.val = 1 ∨ x.val = s from x.property).resolve_left h]
    exact swap_nonpositive ha hd _ hs
  have hb : ∃ y : B, y.val ≠ 1 := by
    obtain ⟨x,y,h⟩ := hsur g
    refine ⟨y,fun e => ?_⟩
    rw [e,mul_one] at h
    exact hp.not_ge (h ▸ hn x (fun he => hne (h.symm.trans he)))
  refine ⟨A,B,⟨⟨s,Or.inr rfl⟩,swap_ne hs⟩,hb,disjoint_bijective A B hdj hsur,hn,
    fun y hy => split_signs ha hd hl hs y.property hy,fun x y =>
      ⟨(hdj x y).disjoint_support,?_⟩⟩
  rcases (show x.val = 1 ∨ x.val = s from x.property) with e|e
  · rw [e,one_mul,charReal_one,one_mul]
  · have h (k : H) : U s * U k = U k * U s := by rw [← map_mul,← map_mul,hc]
    rw [e,charReal,charReal,charReal,image_character hu h,Complex.mul_re,involution_real U h₁,
      zero_mul,sub_zero]

theorem five_necessary [Nonempty D] (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) : fiveCases U := by
  by_cases h : ∀ g, g ≠ 1 → charReal U g ≤ 0
  · by_cases h₁ : ∀ g, U g = 1
    · left
      intro g
      by_contra e
      have he : charReal U g = charReal U 1 := by unfold charReal character; rw [h₁,h₁]
      rw [charReal_one] at he
      exact one_pos.not_ge (he ▸ h g e)
    exact Or.inr (Or.inl ((sign_degree_criterion hu h₁).mp h))
  push Not at h
  obtain ⟨g,hg,hp⟩ := h
  exact Or.inr (Or.inr (split_positive hu ha hd hl hg hp))

end QuantumImmanantPetz
