module

public import QuantumImmanantPetz.PairImage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Exchange of two negative pairs is impossible. Both an exchange
and its product with a swap would have nonpositive character, although
their normalized values must be opposite signs. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

variable [Nonempty D] {s t g : H}

theorem exchange_nonpositive (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) (he : exchangePair s t)
    (hn : charReal U s < 0) (hn' : charReal U t < 0)
    (hg : g*s = t*g) : charReal U g ≤ 0 := by
  have hne : g ≠ 1 := by
    intro e
    rw [e,one_mul,mul_one] at hg
    exact he.2.2.2.1 hg
  by_contra! h
  obtain ⟨r,hr,he',_⟩ := positive_split ha hd hl hne h
  have hh := (he.2.2.2.2 g).resolve_left
    (fun e => he.2.2.2.1 (mul_right_cancel (e.1.symm.trans hg)))
  have h₁ : r ≠ s := by
    rintro rfl
    exact he.2.2.2.1 (mul_right_cancel (he'.trans hh.1))
  have h₂ : r ≠ t := by
    rintro rfl
    exact he.2.2.2.1 (mul_right_cancel (hh.2.symm.trans he'.symm))
  exact third_swap_impossible hl he.1 he.2.1 hr he.2.2.1
    (negative_isolated hu ha hd he.1 hn hr h₁)
    (negative_isolated hu ha hd he.2.1 hn' hr h₂)

theorem negative_central (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) (hs : s.val.IsSwap) (hn : charReal U s < 0) (k : H) :
    k*s = s*k := by
  by_contra h
  let r := k*s*k⁻¹
  have hne : r ≠ s := fun e => h (mul_inv_eq_iff_eq_mul.mp e)
  have hr : charReal U r < 0 := by rw [show r = k*s*k⁻¹ from rfl,char_conj]; exact hn
  have he : exchangePair s r := negative_orbit hu ha hd hl hs hn rfl hne
  have e := he.image hu hn hr
  have hk : k*s = r*k := (inv_mul_cancel_right (k*s) k).symm
  have he' : (s*k)*s = r*(s*k) := by
    rw [mul_assoc,hk,← mul_assoc,disjoint_commutes he.2.2.1,mul_assoc]
  have hs' := image_negative hu (he.comm e) (swap_square hs) hn.le
  obtain ⟨h₁,h₂⟩ := he.exchange_image hl e hk
  have h₃ := exchange_nonpositive hu ha hd hl he hn hr hk
  have h₄ := exchange_nonpositive hu ha hd hl he hn hr he'
  rw [charReal,image_character hu (he.comm e),hs',neg_one_mul,Complex.neg_re] at h₄
  unfold charReal at h₃
  rcases image_sign hu h₁ h₂ with hz|hz
  · rw [hz,Complex.one_re] at h₃
    exact one_pos.not_ge h₃
  · rw [hz,Complex.neg_re,Complex.one_re] at h₄
    linarith

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem mixed_transitive (hl : Fintype.card I ≤ 5) (hs : s.val.IsSwap)
    (ht : t.val.IsCycle) (hn : t.val.support.card = 3) (he : s.val.Disjoint t.val)
    (hg : g*s ≠ s*g) : H = ⊤ ∧ Fintype.card I = 5 := by
  have hm : (s.val.support ∪ t.val.support).card = 5 := by
    rw [card_union_of_disjoint he.disjoint_support,Perm.card_support_eq_two.mpr hs,hn]
  have h₀ := card_le_univ (s.val.support ∪ t.val.support)
  have hc : Fintype.card I = 5 := by omega
  have hfull : s.val.support ∪ t.val.support = univ := eq_univ_of_card _ (hm.trans hc.symm)
  have hi : ∃ i, s.val i ≠ i ∧ t.val (g.val i) ≠ g.val i := by
    by_contra! h
    have hsub : (g.val*s.val*g.val⁻¹).support ⊆ s.val.support := by
      rw [Perm.support_conj]
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      have he' : g.val i ∈ s.val.support ∪ t.val.support := by rw [hfull]; exact mem_univ _
      exact (mem_union.mp he').resolve_right
        (fun e => Perm.mem_support.mp e (h i (Perm.mem_support.mp hi)))
    have hsame : (g*s*g⁻¹).val.support = s.val.support :=
      eq_of_subset_of_card_le hsub
        (by change #(s.val.support) ≤ #(g.val * s.val * g.val⁻¹).support; rw [Perm.card_support_conj])
    obtain ⟨i,j,hij,e⟩ := hs
    have hi' : s.val i ≠ i := by rw [e,swap_apply_left]; exact hij.symm
    have hi'' := Perm.mem_support.mp (hsame.symm ▸ Perm.mem_support.mpr hi' :
      i ∈ (g*s*g⁻¹).val.support)
    have hj : (g*s*g⁻¹).val i ∈ s.val.support := by
      rw [← hsame,Perm.mem_support]
      exact (g*s*g⁻¹).val.injective.ne hi''
    have hj' := eq_or_eq_of_swap_apply_ne_self (show swap i j ((g*s*g⁻¹).val i) ≠
        (g*s*g⁻¹).val i by rw [← e]; exact Perm.mem_support.mp hj)
    apply hg
    apply mul_inv_eq_iff_eq_mul.mp
    apply Subtype.ext
    rw [swap_moving (conj_isSwap ⟨i,j,hij,e⟩ g) hi'',hj'.resolve_left hi'',e]
  obtain ⟨i,hi,hj⟩ := hi
  have ho : MulAction.orbit H i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    have hk : k ∈ s.val.support ∪ t.val.support := by rw [hfull]; exact mem_univ _
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨n,e⟩ := hs.isCycle.exists_pow_eq hi (Perm.mem_support.mp hk)
      exact MulAction.mem_orbit_iff.mpr ⟨s^n,e⟩
    · obtain ⟨n,e⟩ := ht.exists_pow_eq hj (Perm.mem_support.mp hk)
      exact MulAction.mem_orbit_iff.mpr ⟨t^n*g,e⟩
  have hd : Fintype.card I ∣ Fintype.card H := by
    let _ : Fintype (MulAction.orbit H i) := Fintype.ofFinite _
    let _ : Fintype (MulAction.stabilizer H i) := Fintype.ofFinite _
    have h' := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H i
    have h : Fintype.card (MulAction.orbit H i) = Fintype.card I := by
      rw [← Nat.card_eq_fintype_card,ho,Nat.card_eq_fintype_card,Fintype.card_setUniv]
    rw [h] at h'
    exact ⟨_,h'.symm⟩
  exact ⟨Perm.subgroup_eq_top_of_swap_mem (by rw [hc]; decide) hd s.property hs,hc⟩

theorem central_swap_of_positive (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) (hne : g ≠ 1) (hp : 0 < charReal U g) :
    ∃ s : H, s.val.IsSwap ∧ ∀ k : H, k*s = s*k := by
  obtain ⟨r,hr,_,hn|⟨q,_,hq,hc,he⟩⟩ := positive_split ha hd hl hne hp
  · exact ⟨r,hr,negative_central hu ha hd hl hr hn⟩
  refine ⟨r,hr,fun k => ?_⟩
  by_contra h
  obtain ⟨hH,hI⟩ := mixed_transitive hl hr hq hc he h
  subst H
  have := full_card_bound hu ha hd
  omega

end QuantumImmanantPetz
