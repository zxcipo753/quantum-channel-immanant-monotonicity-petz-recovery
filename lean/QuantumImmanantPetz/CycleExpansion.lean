module

public import QuantumImmanantPetz.CyclePartition

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A common Laplace expansion by cycles for the permanent and determinant.
Taking real parts is justified on each remaining principal set separately. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

def parityWeight (alt : Bool) (g : Perm I) : ℂ :=
  if alt then ((sign g : ℤ) : ℂ) else 1

def cycleTerm (alt : Bool) (M : Matrix I I ℂ) (s : Finset I) (g : Perm I) : ℂ :=
  parityWeight alt g * ∏ x ∈ s, M x (g x)

def principalSum (alt : Bool) (M : Matrix I I ℂ) (s : Finset I) : ℂ :=
  ∑ g ∈ pinnedPerms s, cycleTerm alt M s g

def cyclesAt (s : Finset I) (i : I) : Finset (Perm I) := (atVertex s i).erase 1

theorem cyclesAt_iff {c : Perm I} {s : Finset I} {i : I} :
    c ∈ cyclesAt s i ↔ c.support ⊆ s ∧ c.IsCycle ∧ i ∈ c.support := by
  rw [cyclesAt,mem_erase,atVertex_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2.resolve_left h.1⟩,fun h => ⟨h.2.1.ne_one,h.1,Or.inr h.2⟩⟩

theorem parity_product (alt : Bool) (g h : Perm I) :
    parityWeight alt (g*h) = parityWeight alt g * parityWeight alt h := by
  cases alt <;> simp [parityWeight]

theorem parity_inv (alt : Bool) (g : Perm I) :
    parityWeight alt g⁻¹ = star (parityWeight alt g) := by
  cases alt <;> simp [parityWeight]

variable {s : Finset I} {M : Matrix I I ℂ} {g c r : Perm I} {i : I}

theorem cycle_term_inv (alt : Bool) (h : M.IsHermitian) (hg : g ∈ pinnedPerms s) :
    cycleTerm alt M s g⁻¹ = star (cycleTerm alt M s g) := by
  rw [cycleTerm,cycleTerm,parity_inv,star_mul',star_prod]
  apply congrArg (star (parityWeight alt g) * ·)
  symm
  refine prod_bij (fun x _ => g x) (fun x hx => (isInvariant_of_support_le
    (pinned_iff.mp hg) x).mpr hx) (fun _ _ _ _ e => g.injective e) ?_ ?_
  · intro y hy
    refine ⟨g.symm y,?_,g.apply_symm_apply y⟩
    exact (isInvariant_of_support_le (pinned_iff.mp hg) (g.symm y)).mp
      (by rwa [g.apply_symm_apply])
  · intro x _
    rw [h.apply]
    exact congrArg (M (g x)) (g.symm_apply_apply x).symm

theorem principal_real (alt : Bool) (h : M.IsHermitian) (s : Finset I) :
    principalSum alt M s = ((principalSum alt M s).re : ℂ) := by
  have e : principalSum alt M s = star (principalSum alt M s) := by
    rw [principalSum,star_sum]
    symm
    have ho : ∀ g ∈ pinnedPerms s, g⁻¹ ∈ pinnedPerms s := by
      intro g hg
      rwa [pinned_iff,support_inv,← pinned_iff]
    exact sum_bij' (fun g _ => g⁻¹) (fun g _ => g⁻¹) ho ho (fun _ _ => inv_inv _)
      (fun _ _ => inv_inv _) (fun _ hg => (cycle_term_inv alt h hg).symm)
  have ei := congrArg Complex.im e
  rw [Complex.star_def,Complex.conj_im] at ei
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem cycle_term_factor (alt : Bool) (M : Matrix I I ℂ) (hi : i ∈ s)
    (hc : c ∈ atVertex s i) (hr : r ∈ pinnedPerms (s \ vertices i c)) :
    cycleTerm alt M s (c*r) =
      cycleTerm alt M (vertices i c) c * cycleTerm alt M (s \ vertices i c) r := by
  have h₁ : (∏ x ∈ vertices i c, M x ((c*r) x)) = ∏ x ∈ vertices i c, M x (c x) :=
    prod_congr rfl fun x hx => by rw [Perm.mul_apply,residual_fixed hr hx]
  have h₂ : (∏ x ∈ s \ vertices i c, M x ((c*r) x)) =
      ∏ x ∈ s \ vertices i c, M x (r x) :=
    prod_congr rfl fun x hx => by rw [residual_action hr hx]
  unfold cycleTerm
  rw [parity_product,← prod_sdiff (vertices_sub hi hc),h₁,h₂]
  ring

theorem cycle_expansion (alt : Bool) (h : M.IsHermitian) (hi : i ∈ s) :
    (principalSum alt M s).re =
      (M i i).re * (principalSum alt M (s.erase i)).re +
      ∑ c ∈ cyclesAt s i, (cycleTerm alt M c.support c).re *
        (principalSum alt M (s \ c.support)).re := by
  have e : principalSum alt M s =
      ∑ c ∈ atVertex s i, cycleTerm alt M (vertices i c) c *
        principalSum alt M (s \ vertices i c) := by
    rw [principalSum,partition_cycles _ i]
    refine sum_congr rfl fun c hc => ?_
    rw [principalSum,mul_sum]
    exact sum_congr rfl fun _ hr => cycle_term_factor alt M hi hc hr
  have eid : (1 : Perm I) ∈ atVertex s i :=
    atVertex_iff.mpr ⟨by rw [support_one]; exact empty_subset _,Or.inl rfl⟩
  have el : cycleTerm alt M (vertices i 1) 1 = M i i := by
    cases alt <;> simp [cycleTerm,parityWeight,vertices]
  rw [e,← add_sum_erase _ _ eid,el,show vertices i 1 = {i} by simp [vertices],
    sdiff_singleton_eq_erase,Complex.add_re,Complex.re_sum]
  congr 1
  · rw [principal_real alt h (s.erase i), Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero]
  · refine sum_congr rfl fun c hc => ?_
    have hv : vertices i c = c.support := insert_eq_of_mem (cyclesAt_iff.mp hc).2.2
    rw [hv,principal_real alt h (s \ c.support),Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero]

theorem principal_empty (alt : Bool) (M : Matrix I I ℂ) : principalSum alt M ∅ = 1 := by
  have h : pinnedPerms (∅ : Finset I) = {1} := by
    ext g
    rw [pinned_iff,subset_empty,support_eq_empty_iff,mem_singleton]
  cases alt <;> simp [principalSum,h,cycleTerm,parityWeight]

theorem principal_full (M : Matrix I I ℂ) :
    principalSum false M univ = M.permanent ∧ principalSum true M univ = M.det := by
  have h : pinnedPerms (univ : Finset I) = univ := by
    ext g
    rw [pinned_iff]
    exact iff_of_true (subset_univ _) (mem_univ _)
  constructor
  · rw [← Matrix.permanent_transpose,Matrix.permanent,principalSum,h]
    simp [cycleTerm,parityWeight]
  · rw [← Matrix.det_transpose,Matrix.det_apply',principalSum,h]
    simp [cycleTerm,parityWeight]

end QuantumImmanantPetz
