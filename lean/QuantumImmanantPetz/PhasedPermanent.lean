module

public import QuantumImmanantPetz.CycleMass

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A quantitative bound from the two-cycles, each transposition counted
once. Full cycles through each successive vertex contribute a nonnegative
additional difference. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

def swapsWithin (s : Finset I) : Finset (Perm I) :=
  (pinnedPerms s).filter fun g => g.IsSwap

def phasePermanent (u : Matrix I I ℂ) (A : Matrix I I ℝ) (s : Finset I) : ℝ :=
  (principalSum false (phaseMatrix (fun _ => 1) 1 u A) s).re

variable {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {s : Finset I} {i : I}

theorem swaps_erase_le (f : Perm I → ℝ) (hf : ∀ c : Perm I, c.IsCycle → 0 ≤ f c)
    (s : Finset I) (i : I) :
    ∑ g ∈ swapsWithin s, f g ≤
      (∑ g ∈ swapsWithin (s.erase i), f g) + ∑ g ∈ cyclesAt s i, f g := by
  have h : _root_.Disjoint (swapsWithin (s.erase i)) (cyclesAt s i) := by
    refine Finset.disjoint_left.mpr fun g hg hgi => ?_
    exact (notMem_erase i s) (pinned_iff.mp (mem_filter.mp hg).1 (cyclesAt_iff.mp hgi).2.2)
  rw [← sum_union h]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro c hc
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    have ht := pinned_iff.mp hc
    by_cases hi : i ∈ c.support
    · exact mem_union_right _ (cyclesAt_iff.mpr ⟨ht,hc'.isCycle,hi⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨pinned_iff.mpr
        (fun x hx => mem_erase.mpr ⟨fun hxi => hi (hxi ▸ hx),ht hx⟩),hc'⟩)
  · intro c hc _
    exact hf c ((mem_union.mp hc).elim (fun hh => (mem_filter.mp hh).2.isCycle)
      (fun hh => (cyclesAt_iff.mp hh).2.1))

theorem phasePermanent_step (hu : u.IsHermitian) (ha : A.IsSymm) (hi : i ∈ s) :
    phasePermanent u A s = phasePermanent u A (s.erase i) +
      ∑ c ∈ cyclesAt s i, cycleMass 1 u A c * phasePermanent u A (s \ c.support) := by
  have e := cycle_expansion false (phase_hermitian (fun _ => 1) 1 hu ha) hi
  have hd : phaseMatrix (fun _ => 1) 1 u A i i = 1 := by simp [phaseMatrix]
  rw [hd,Complex.one_re,one_mul] at e
  simpa only [phasePermanent,permanent_cycle_mass] using e

theorem phasePermanent_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (s : Finset I) :
    1 ≤ phasePermanent u A s ∧
    (∑ c ∈ swapsWithin s, (cycleMass 1 u B c - cycleMass 1 u A c)) ≤
      phasePermanent u B s - phasePermanent u A s := by
  let f := fun c => cycleMass 1 u B c - cycleMass 1 u A c
  have hf (c : Perm I) (hc : c.IsCycle) : 0 ≤ f c :=
    sub_nonneg.mpr (cycle_mass_bounds hu hp ha hab hc).2
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
    · subst s
      have e : swapsWithin (∅ : Finset I) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro g hg
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
        exact h₂.isCycle.ne_one (support_eq_empty_iff.mp (subset_empty.mp (pinned_iff.mp h₁)))
      simp [phasePermanent,principal_empty,e]
    have p := ih _ (erase_ssubset hi)
    have q (c : Perm I) (hc : c ∈ cyclesAt s i) :=
      ih _ (sdiff_ssubset (cyclesAt_iff.mp hc).1 ⟨i,(cyclesAt_iff.mp hc).2.2⟩)
    rw [phasePermanent_step hu hA hi,phasePermanent_step hu hB hi]
    constructor
    · apply p.1.trans
      exact le_add_of_nonneg_right (sum_nonneg fun c hc => mul_nonneg
        (cycle_mass_bounds hu hp ha hab (cyclesAt_iff.mp hc).2.1).1
        (zero_le_one.trans (q c hc).1))
    · rw [add_sub_add_comm,← sum_sub_distrib]
      refine (swaps_erase_le f hf s i).trans (add_le_add p.2 (sum_le_sum fun c hc => ?_))
      have ec := (cyclesAt_iff.mp hc).2.1
      obtain ⟨hn,hm⟩ := cycle_mass_bounds hu hp ha hab ec
      have hg : phasePermanent u A (s \ c.support) ≤ phasePermanent u B (s \ c.support) :=
        sub_nonneg.mp ((sum_nonneg fun g hg => hf g (mem_filter.mp hg).2.isCycle).trans (q c hc).2)
      unfold f
      linarith only [mul_le_mul_of_nonneg_left hg (hn.trans hm),
        mul_le_mul_of_nonneg_left (q c hc).1 (sub_nonneg.mpr hm)]

theorem phase_permanent_edge (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    {j : I} (hij : i ≠ j) :
    Complex.normSq (u i j) * (B i j ^ 2 - A i j ^ 2) ≤
      (phaseMatrix (fun _ => 1) 1 u B).permanent.re -
      (phaseMatrix (fun _ => 1) 1 u A).permanent.re := by
  have h := (phasePermanent_growth hu hp hA hB ha hab univ).2
  have he : swap i j ∈ swapsWithin univ :=
    mem_filter.mpr ⟨pinned_iff.mpr (subset_univ _),i,j,hij,rfl⟩
  have m := (single_le_sum (f := fun c => cycleMass 1 u B c - cycleMass 1 u A c)
    (fun c hc => sub_nonneg.mpr (cycle_mass_bounds hu hp ha hab (mem_filter.mp hc).2.isCycle).2)
    he).trans h
  rw [cycle_mass_swap 1 hu hB hij,cycle_mass_swap 1 hu hA hij,one_pow,one_mul,
    ← mul_sub,phasePermanent,phasePermanent,(principal_full _).1,(principal_full _).1] at m
  exact m

end QuantumImmanantPetz
