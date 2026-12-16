module

public import QuantumImmanantPetz.CyclePartition

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Removing one movable port. For a permutation fixing the removed
port, the nontrivial cosets can be indexed by the destination of that
port after left translation. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {i : I} {g h : Perm I}

theorem pinned_mul (hg : g ∈ pinnedPerms s) (hh : h ∈ pinnedPerms s) :
    g*h ∈ pinnedPerms s :=
  pinned_iff.mpr ((support_mul_le g h).trans (union_subset (pinned_iff.mp hg) (pinned_iff.mp hh)))

theorem pinned_inv (hg : g ∈ pinnedPerms s) : g⁻¹ ∈ pinnedPerms s := by
  rwa [pinned_iff,support_inv,← pinned_iff]

theorem pinned_erase :
    g ∈ pinnedPerms (s.erase i) ↔ g ∈ pinnedPerms s ∧ g i = i := by
  rw [pinned_iff,pinned_iff,← notMem_support]
  exact ⟨fun h => ⟨h.trans (erase_subset _ _),fun e => (notMem_erase _ _) (h e)⟩,
    fun ⟨h,k⟩ _ he => mem_erase.mpr ⟨fun e => k (e ▸ he),h he⟩⟩

def movingPort (s : Finset I) (i : I) := (pinnedPerms s).filter fun k => k i ≠ i

theorem port_decomposition (s : Finset I) (i : I) (f : Perm I → ℂ) :
    (∑ k ∈ pinnedPerms s, f k) =
      (∑ k ∈ pinnedPerms (s.erase i), f k) + ∑ k ∈ movingPort s i, f k := by
  have h : pinnedPerms (s.erase i) = (pinnedPerms s).filter (fun k => k i = i) := by
    ext k
    rw [mem_filter,pinned_erase]
  rw [h,movingPort]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem port_cosets (hi : i ∈ s) (hg : g ∈ pinnedPerms (s.erase i)) (f : Perm I → ℂ) :
    (∑ k ∈ movingPort s i, f k) =
      ∑ j ∈ s.erase i, ∑ h ∈ pinnedPerms (s.erase i), f (g⁻¹ * swap i j * h) := by
  obtain ⟨hg',egi⟩ := pinned_erase.mp hg
  have hm : ∀ k ∈ movingPort s i, g (k i) ∈ s.erase i := by
    intro k hk
    obtain ⟨hk',hne⟩ := mem_filter.mp hk
    apply mem_erase.mpr
    refine ⟨fun e => hne (g.injective (e.trans egi.symm)),?_⟩
    exact (isInvariant_of_support_le (pinned_iff.mp hg') _).mpr
      ((isInvariant_of_support_le (pinned_iff.mp hk') _).mpr hi)
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have ht : swap i j ∈ pinnedPerms s := by
    rw [pinned_iff,support_swap hne.symm]
    exact insert_subset hi (singleton_subset_iff.mpr hj')
  refine sum_bij' (fun k _ => swap i j * (g*k)) (fun h _ => g⁻¹ * swap i j * h)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk',e⟩ := mem_filter.mp hk
    apply pinned_erase.mpr
    exact ⟨pinned_mul ht (pinned_mul hg' (mem_filter.mp hk').1),
      by rw [Perm.mul_apply,Perm.mul_apply,e,swap_apply_right]⟩
  · intro h hh
    obtain ⟨hh',ei⟩ := pinned_erase.mp hh
    have e : g ((g⁻¹ * swap i j * h) i) = j := by
      rw [Perm.mul_apply,ei,Perm.mul_apply,swap_apply_left,Perm.inv_def,apply_symm_apply]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pinned_mul (pinned_mul (pinned_inv hg') ht) hh',
      fun h => hne (e.symm.trans ((congrArg g h).trans egi))⟩,e⟩
  · intro k _
    rw [mul_assoc,swap_mul_self_mul,inv_mul_cancel_left]
  · intro h _
    rw [← mul_assoc g,← mul_assoc g,mul_inv_cancel,one_mul,← mul_assoc,swap_mul_self,one_mul]
  · intro k _
    rw [mul_assoc,← mul_assoc (swap i j),swap_mul_self,one_mul,inv_mul_cancel_left]

end QuantumImmanantPetz
