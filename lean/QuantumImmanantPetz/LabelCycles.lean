module

public import QuantumImmanantPetz.DistinctCopies

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open Equiv.Perm

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {f : J → I} {s : Finset J} {i : J}
    {c : Perm J}

/-- An injectively labelled cycle of copies induces a cycle on the original labels. -/
theorem label_cycle (hc : c.IsCycle) (hf : Set.InjOn f (c.support : Set J)) :
    ∃ d : Perm I, d.IsCycle ∧ d.support = c.support.image f ∧
      ∀ x ∈ c.support, d (f x) = f (c x) := by
  have hon : c.IsCycleOn (c.support : Set J) := by
    rw [coe_support_eq_set_support]
    exact hc.isCycleOn
  have ht : (c.support : Set J).Nontrivial := by
    obtain ⟨x,hx⟩ := hc.nonempty_support
    exact ⟨c x,hon.apply_mem_iff.mpr hx,x,hx,mem_support.mp hx⟩
  let p := c.subtypePerm (fun _ => hon.apply_mem_iff)
  let g : ↥(c.support : Set J) → I := fun a => f a.val
  have hg : Function.Injective g := fun a b e => Subtype.ext (hf a.property b.property e)
  let e := Equiv.ofInjective g hg
  let d := p.extendDomain e
  have hcy : d.IsCycle := IsCycle.extendDomain e (hon.isCycle_subtypePerm ht)
  have hd (x : J) (hx : x ∈ c.support) : d (f x) = f (c x) :=
    p.extendDomain_apply_image e ⟨x,hx⟩
  refine ⟨d,hcy,?_,hd⟩
  ext y
  constructor
  · intro hy
    have hh : y ∈ Set.range g := by
      by_contra hn
      exact mem_support.mp hy (p.extendDomain_apply_not_subtype e hn)
    obtain ⟨a,rfl⟩ := hh
    exact mem_image.mpr ⟨a.val,a.property,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [mem_support,hd x hx]
    exact fun he => mem_support.mp hx (hf (hon.apply_mem_iff.mpr hx) hx he)

theorem labelled_weight (hi : i ∈ c.support)
    (hf : Set.InjOn f (vertices i c : Set J))
    {d : Perm I} (hd : d.support = c.support.image f)
    (he : ∀ x ∈ c.support, d (f x) = f (c x)) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :
    distinctWeight (covariance u A) f i c = cycleMass 1 u A d := by
  rw [distinctWeight,ite_eq_left hf,markedWeight,
    show vertices i c = c.support from insert_eq_of_mem hi,
    ← permanent_cycle_mass (fun _ => 1),cycleTerm,cycleTerm,hd]
  rw [show vertices i c = c.support from insert_eq_of_mem hi] at hf
  rw [prod_image hf]
  refine congrArg Complex.re (congrArg ((1:ℂ) * ·) ?_)
  exact prod_congr rfl fun x hx => by rw [he x hx]; rfl

omit [Fintype I] in
theorem distinct_one (u : Matrix I I ℂ) (A : Matrix I I ℝ) (f : J → I) (i : J) :
    distinctWeight (covariance u A) f i 1 = 1 := by
  have hf : Set.InjOn f (vertices i 1 : Set J) := by
    rw [show vertices i 1 = {i} by simp [vertices],Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  rw [distinctWeight,ite_eq_left hf,marked_one]
  simp [copyMatrix,covariance,phaseMatrix]

theorem distinct_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (f : J → I) (hc : c ∈ atVertex s i) :
    0 ≤ distinctWeight (covariance u A) f i c ∧
      distinctWeight (covariance u A) f i c ≤ distinctWeight (covariance u B) f i c := by
  rcases (atVertex_iff.mp hc).2 with rfl | ⟨hcy,hi⟩
  · rw [distinct_one,distinct_one]
    exact ⟨zero_le_one,le_rfl⟩
  by_cases hf : Set.InjOn f (vertices i c : Set J)
  · have hf' := hf
    rw [show vertices i c = c.support from insert_eq_of_mem hi] at hf'
    obtain ⟨d,hd,hs,he⟩ := label_cycle hcy hf'
    rw [labelled_weight hi hf hs he,labelled_weight hi hf hs he]
    exact cycle_mass_bounds hu hp ha hab hd
  · rw [distinctWeight,distinctWeight,ite_eq_right hf,ite_eq_right hf]
    exact ⟨le_rfl,le_rfl⟩

omit [Fintype I] in
theorem distinct_pair (hu : u.IsHermitian) (hA : A.IsSymm) {j : J} (h : f i ≠ f j) :
    distinctWeight (covariance u A) f i (swap i j) =
      Complex.normSq (u (f i) (f j)) * A (f i) (f j)^2 := by
  have hij : i ≠ j := fun he => h (congrArg f he)
  have he : vertices i (swap i j) = {i,j} := by simp [vertices,support_swap hij]
  have hf : Set.InjOn f (vertices i (swap i j) : Set J) := by
    rw [he]
    intro x hx y hy ex
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    <;> first | rfl | exact False.elim (h ex) | exact False.elim (h ex.symm)
  have e : u (f j) (f i) = star (u (f i) (f j)) := (hu.apply _ _).symm
  rw [distinctWeight,ite_eq_left hf,markedWeight,he,cycleTerm,
    show parityWeight false (swap i j) = 1 by rfl,one_mul,prod_insert (notMem_singleton.mpr hij),
    prod_singleton,swap_apply_left,swap_apply_right]
  simp only [copyMatrix,Matrix.submatrix_apply,covariance,phaseMatrix,Matrix.of_apply,
    ite_eq_right h,ite_eq_right h.symm,Complex.ofReal_one,one_mul,e,hA.apply (f i) (f j)]
  rw [mul_mul_mul_comm,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,sq]

end QuantumImmanantPetz
