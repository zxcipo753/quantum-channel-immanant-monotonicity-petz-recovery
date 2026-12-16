module

public import QuantumImmanantPetz.TriadTransform

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Permutations supported in a principal set, disintegrated by the
cycle through a chosen vertex. The identity stands for the singleton. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

def pinnedPerms (s : Finset I) : Finset (Perm I) := univ.filter fun g => g.support ⊆ s

def atVertex (s : Finset I) (i : I) : Finset (Perm I) :=
  (pinnedPerms s).filter fun c => c = 1 ∨ (c.IsCycle ∧ i ∈ c.support)

def vertices (i : I) (c : Perm I) : Finset I := insert i c.support

variable {s : Finset I} {i : I} {c g r : Perm I}

theorem pinned_iff : g ∈ pinnedPerms s ↔ g.support ⊆ s := by
  rw [pinnedPerms,mem_filter,and_iff_right (mem_univ _)]

theorem atVertex_iff : c ∈ atVertex s i ↔ c.support ⊆ s ∧
    (c = 1 ∨ (c.IsCycle ∧ i ∈ c.support)) := by
  rw [atVertex,mem_filter,pinned_iff]

theorem vertices_sub (hi : i ∈ s) (hc : c ∈ atVertex s i) : vertices i c ⊆ s :=
  insert_subset hi (atVertex_iff.mp hc).1

theorem cycle_lives (i : I) (hg : g ∈ pinnedPerms s) : g.cycleOf i ∈ atVertex s i := by
  refine atVertex_iff.mpr ⟨(support_cycleOf_le g i).trans (pinned_iff.mp hg),?_⟩
  by_cases h : g i = i
  · exact Or.inl ((cycleOf_eq_one_iff g).mpr h)
  · exact Or.inr ⟨g.isCycle_cycleOf h,mem_support.mpr (by rwa [cycleOf_apply_self])⟩

theorem strip_cycle (hg : g ∈ pinnedPerms s) (he : g.cycleOf i = c) :
    c⁻¹*g ∈ pinnedPerms (s \ vertices i c) := by
  subst c
  apply pinned_iff.mpr
  intro x hx
  have hx' : g x ≠ g.cycleOf i x := by
    intro e
    apply mem_support.mp hx
    rw [Perm.mul_apply,e]
    exact (g.cycleOf i).symm_apply_apply x
  have hnc : ¬ g.SameCycle i x := fun h => hx' h.cycleOf_apply.symm
  have hf := cycleOf_apply_of_not_sameCycle hnc
  exact mem_sdiff.mpr ⟨pinned_iff.mp hg (mem_support.mpr (fun h => hx' (h.trans hf.symm))),
    fun h => (mem_insert.mp h).elim (fun ex => by subst x; exact hx' (cycleOf_apply_self g i).symm)
      (fun hr => (mem_support.mp hr) hf)⟩

theorem residual_fixed (hr : r ∈ pinnedPerms (s \ vertices i c)) {x : I}
    (hx : x ∈ vertices i c) : r x = x :=
  notMem_support.mp fun h => (mem_sdiff.mp (pinned_iff.mp hr h)).2 hx

theorem restore_cycle (hc : c ∈ atVertex s i) (hr : r ∈ pinnedPerms (s \ vertices i c)) :
    c*r ∈ pinnedPerms s ∧ (c*r).cycleOf i = c := by
  have hd : c.Disjoint r := disjoint_iff_disjoint_support.mpr
    (Finset.disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (pinned_iff.mp hr hy)).2
      (mem_insert_of_mem hx))
  obtain ⟨hs,h⟩ := atVertex_iff.mp hc
  constructor
  · apply pinned_iff.mpr
    rw [hd.support_mul]
    exact union_subset hs ((pinned_iff.mp hr).trans sdiff_subset)
  · rw [cycleOf_mul_of_apply_right_eq_self hd.commute i (residual_fixed hr (mem_insert_self _ _))]
    rcases h with rfl|⟨h,hi⟩
    · exact cycleOf_one i
    · exact h.cycleOf_eq (mem_support.mp hi)

theorem residual_action (hr : r ∈ pinnedPerms (s \ vertices i c)) {x : I}
    (hx : x ∈ s \ vertices i c) : (c*r) x = r x := by
  rw [Perm.mul_apply]
  have he := (isInvariant_of_support_le (pinned_iff.mp hr) x).mpr hx
  exact notMem_support.mp fun h => (mem_sdiff.mp he).2 (mem_insert_of_mem h)

theorem partition_cycles (s : Finset I) (i : I) (f : Perm I → ℂ) :
    ∑ g ∈ pinnedPerms s, f g =
      ∑ c ∈ atVertex s i, ∑ r ∈ pinnedPerms (s \ vertices i c), f (c*r) := by
  have hm : ∀ g ∈ pinnedPerms s, g.cycleOf i ∈ atVertex s i := fun _ => cycle_lives i
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun c hc => ?_
  refine sum_bij' (fun g _ => c⁻¹*g) (fun r _ => c*r) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    exact strip_cycle (mem_filter.mp hg).1 (mem_filter.mp hg).2
  · intro r hr
    exact mem_filter.mpr (restore_cycle hc hr)
  · exact fun g _ => mul_inv_cancel_left c g
  · exact fun r _ => inv_mul_cancel_left c r
  · intro g _
    rw [mul_inv_cancel_left]

end QuantumImmanantPetz
