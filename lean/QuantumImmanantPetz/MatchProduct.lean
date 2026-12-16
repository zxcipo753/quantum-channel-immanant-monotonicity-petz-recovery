module

public import QuantumImmanantPetz.MatchFactors

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Nonempty D] in
theorem matching_sum (hc : ∀ x y : H, x*y = y*x) (ht : independentMatches U) {s : Finset I}
    (hk : k ∈ matchBasis H s) (f : H → ℝ) :
    ∑ g ∈ matchSet H s, f g =
      (∑ g ∈ matchSet H (s \ k.val.support), f g) +
      ∑ g ∈ matchSet H (s \ k.val.support), f (g*k) := by
  obtain ⟨hb,hs⟩ := (mem_filter.mp hk).2
  let p := fun g : H => Disjoint g.val.support k.val.support
  have he : (matchSet H s).filter p = matchSet H (s \ k.val.support) := by
    ext g
    simp only [matchSet,mem_filter,mem_univ,true_and,p,Finset.disjoint_left,
      Finset.subset_iff,mem_sdiff]
    grind
  rw [← sum_filter_add_sum_filter_not (matchSet H s) p f,he]
  apply congrArg (_ + ·)
  refine sum_bij' (fun g _ => g*k) (fun g _ => g*k) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg',hne⟩ := mem_filter.mp hg
    obtain ⟨hsq,hsub⟩ := (mem_filter.mp hg').2
    have hr := (ht.select hsq hb).resolve_left hne
    obtain ⟨hu,hv⟩ := match_remainder hsq hr
    refine mem_filter.mpr ⟨mem_univ _,square_mul hc hsq hb.1,fun i hi => ?_⟩
    exact mem_sdiff.mpr ⟨hsub (hu.subset hi),fun h =>
      Perm.mem_support.mp hi (hv i (Perm.mem_support.mp h))⟩
  · intro g hg
    obtain ⟨hsq,hsub⟩ := (mem_filter.mp hg).2
    have h₁ : (g*k).val.support ⊆ s := (Perm.support_mul_le g.val k.val).trans
      (union_subset (hsub.trans sdiff_subset) hs)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,square_mul hc hsq hb.1,h₁⟩,?_⟩
    obtain ⟨i,hi⟩ := hb.nonempty
    have hi' : g.val i = i := Perm.notMem_support.mp (fun e => (mem_sdiff.mp (hsub e)).2 hi)
    have h₂ : i ∈ (g*k).val.support := by
      rw [hc,Perm.mem_support,perm_mul_at,hi']
      exact Perm.mem_support.mp hi
    exact fun e => Finset.disjoint_left.mp e h₂ hi
  · exact fun g _ => by rw [mul_assoc,hb.1,mul_one]
  · exact fun g _ => by rw [mul_assoc,hb.1,mul_one]
  · exact fun g _ => by rw [mul_assoc,hb.1,mul_one]

theorem match_product (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ht : independentMatches U) {A : Matrix I I ℝ} (ha : ∀ i, A i i = 1) (s : Finset I) :
    ∑ g ∈ matchSet H s, charReal U g * term A g.val =
      ∏ k ∈ matchBasis H s, (1-term A k.val) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty (matchBasis H s) with he|⟨k,hk⟩
    · rw [he,prod_empty,matchSet_empty he,sum_singleton,charReal_one,one_mul]
      exact term_id ha
    obtain ⟨hb,hsub⟩ := (mem_filter.mp hk).2
    have h (g : H) (hg : g ∈ matchSet H (s \ k.val.support)) :
        charReal U (g*k) * term A (g*k).val =
          -(charReal U g * term A g.val) * term A k.val := by
      have hd : Disjoint g.val.support k.val.support :=
        Finset.disjoint_left.mpr fun _ hi =>
          (mem_sdiff.mp ((mem_filter.mp hg).2.2 hi)).2
      rw [match_term_disjoint ha hd,charReal,commuting_character hu hc,ht.1 _ hb,
        mul_neg_one,Complex.neg_re,charReal]
      ring
    rw [matching_sum hc ht hk,sum_congr rfl h,← sum_mul,sum_neg_distrib,
      ih _ (sdiff_ssubset hsub hb.nonempty),matchBasis_remove ht hk,
      ← prod_erase_mul _ (fun k : H => 1-term A k.val) hk]
    ring

theorem match_monotone (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ht : independentMatches U) {A B : Matrix I I ℝ} (ha : ∀ i, A i i = 1)
    (hb : ∀ i, B i i = 1) (hp : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ B i j)
    (hub : ∀ i j, B i j ≤ 1) :
    ∑ g ∈ matchSet H univ, charReal U g * term B g.val ≤
      ∑ g ∈ matchSet H univ, charReal U g * term A g.val := by
  rw [match_product hu hc ht ha,match_product hu hc ht hb]
  refine prod_le_prod₀ (fun k _ => sub_nonneg.mpr ?_)
    (fun k _ => sub_le_sub_left (term_mono hp hle k.val) 1)
  exact prod_le_one₀ (fun i _ => (hp i (k.val i)).trans (hle i _)) (fun i _ => hub i _)

theorem matches_generate (g : H) (hg : g*g = 1) :
    g ∈ Subgroup.closure {k : H | basicMatch k} := by
  suffices ∀ s : Finset I, ∀ k : H, k*k = 1 → k.val.support ⊆ s →
      k ∈ Subgroup.closure {k : H | basicMatch k} from this univ g hg (subset_univ _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro k hk hs
    by_cases h : k = 1
    · rw [h]
      exact Subgroup.one_mem _
    obtain ⟨m,hm,hr⟩ := basic_restriction hk h
    obtain ⟨he,hf⟩ := match_remainder hk hr
    have e := ih _ (sdiff_ssubset (hr.subset.trans hs) hm.nonempty) (k*m)
      (restriction_square hk he) (fun _ hi => mem_sdiff.mpr ⟨hs (he.subset hi),
        fun hj => Perm.mem_support.mp hi (hf _ (Perm.mem_support.mp hj))⟩)
    have p := Subgroup.mul_mem _ e (Subgroup.subset_closure
      (show m ∈ {x : H | basicMatch x} from hm))
    rwa [mul_assoc,hm.1,mul_one] at p

end QuantumImmanantPetz
