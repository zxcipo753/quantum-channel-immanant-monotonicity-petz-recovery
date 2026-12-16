module

public import QuantumImmanantPetz.FullGroup

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Involutions split by retaining complete pairs. Minimal nonempty
such restrictions in the group are the candidate generators. -/

variable {I : Type} {H : Subgroup (Perm I)} {g k m : H}

def basicMatch (g : H) := g*g = 1 ∧ g ≠ 1 ∧ ∀ k : H, k ≠ 1 → restrictsTo g k → k = g

theorem restrictsTo.refl (g : H) : restrictsTo g g := fun _ => Or.inr rfl

theorem restrictsTo.trans (h : restrictsTo g k) (e : restrictsTo k m) : restrictsTo g m := by
  intro i
  rcases e i with h'|h'
  · exact Or.inl h'
  rw [h']
  exact h i

theorem perm_mul_at (g k : H) (i : I) : (g*k).val i = g.val (k.val i) := rfl

theorem square_mul (hc : ∀ x y : H, x*y = y*x) (hg : g*g = 1) (hk : k*k = 1) :
    (g*k)*(g*k) = 1 := by
  rw [mul_assoc,← mul_assoc k,hc k g,mul_assoc g k,hk,mul_one,hg]

theorem match_remainder (hg : g*g = 1) (h : restrictsTo g k) :
    restrictsTo g (g*k) ∧ ∀ i, k.val i ≠ i → (g*k).val i = i := by
  have e (i : I) (hi : k.val i ≠ i) : (g*k).val i = i := by
    rw [perm_mul_at,(h i).resolve_left hi,← perm_mul_at,hg]
    rfl
  refine ⟨fun i => ?_,e⟩
  by_cases hi : k.val i = i
  · right; rw [perm_mul_at,hi]
  exact Or.inl (e i hi)

theorem match_product_ne (hg : g*g = 1) (h : k ≠ g) : g*k ≠ 1 :=
  fun he => h ((inv_eq_of_mul_eq_one_right he).symm.trans (inv_eq_of_mul_eq_one_right hg))

variable [Fintype I] [DecidableEq I]

theorem restrictsTo.subset (h : restrictsTo g k) : k.val.support ⊆ g.val.support := by
  intro i hi
  rw [Perm.mem_support] at hi ⊢
  exact fun he => hi (((h i).resolve_left hi).trans he)

theorem basic_restriction (hg : g*g = 1) (hn : g ≠ 1) :
    ∃ k : H, basicMatch k ∧ restrictsTo g k := by
  let s := univ.filter fun k : H => k ≠ 1 ∧ restrictsTo g k
  have hs : s.Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,hn,restrictsTo.refl _⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_min_image s (fun x => x.val.support.card) hs
  obtain ⟨hnk,hr⟩ := (mem_filter.mp hk).2
  refine ⟨k,⟨restriction_square hg hr,hnk,?_⟩,hr⟩
  intro u hu h
  by_contra h'
  exact (restriction_card h h').not_ge (hm u (mem_filter.mpr ⟨mem_univ _,hu,hr.trans h⟩))

theorem basic_split (hg : g*g = 1) (hn : g ≠ 1) (hp : ¬basicMatch g) :
    ∃ k m : H, basicMatch k ∧ basicMatch m ∧ restrictsTo g k ∧ restrictsTo g m ∧
      Disjoint k.val.support m.val.support := by
  obtain ⟨k,hk,hr⟩ := basic_restriction hg hn
  have he : k ≠ g := by rintro rfl; contradiction
  obtain ⟨h,h'⟩ := match_remainder hg hr
  obtain ⟨m,hm,ht⟩ := basic_restriction (restriction_square hg h) (match_product_ne hg he)
  refine ⟨k,m,hk,hm,hr,h.trans ht,Finset.disjoint_left.mpr ?_⟩
  exact fun i hi hj => Perm.mem_support.mp (ht.subset hj) (h' i (Perm.mem_support.mp hi))

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem commuting_character (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x) (g k : H) :
    character U (g*k) = character U g * character U k := by
  have h (x : H) : (U g).val * (U x).val = (U x).val * (U g).val := by
    change (U g * U x).val = (U x * U g).val
    rw [← map_mul,← map_mul,hc]
  obtain ⟨z,hz⟩ := scalar_commutant hu h
  have hd : (Fintype.card D : ℂ) ≠ 0 := by positivity
  rw [character,character,character,map_mul]
  change ((U g).val * (U k).val).trace / _ = _
  rw [hz,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_one,smul_eq_mul,smul_eq_mul,mul_div_cancel_right₀ _ hd,mul_div_assoc]

theorem basic_negative (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hg : basicMatch g) : character U g = -1 := by
  have h := matching_bound ha hd g hg.1 hg.2.1
    (fun k hk he hr => (he (hg.2.2 k hk hr)).elim)
  have e := commuting_character hu hc g g
  rw [hg.1,character_one] at e
  have hz : (character U g - 1)*(character U g + 1) = 0 := by
    linear_combination -e
  rcases mul_eq_zero.mp hz with h₁|h₁
  · rw [charReal,sub_eq_zero.mp h₁,Complex.one_re] at h
    exact (one_pos.not_ge h).elim
  exact eq_neg_of_add_eq_zero_left h₁

end QuantumImmanantPetz
