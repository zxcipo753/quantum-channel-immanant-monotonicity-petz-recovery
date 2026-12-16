module

public import QuantumImmanantPetz.AveragedPetz
public import QuantumImmanantPetz.UniversalPhases

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Principal determinants and permanents are convolution inverses.
The sign in the determinant of the negative matrix contributes one
minus sign for the cycle through a marked copy, including a singleton. -/

open Equiv.Perm

variable {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} {s : Finset J} {i : J}

def momentPart (M : Matrix J J ℂ) (s : Finset J) :=
  (principalSum false M s).re

def signedMinor (M : Matrix J J ℂ) (s : Finset J) :=
  (principalSum true (-M) s).re

def markedWeight (M : Matrix J J ℂ) (i : J) (c : Perm J) :=
  (cycleTerm false M (vertices i c) c).re

theorem vertex_one (s : Finset J) (i : J) : (1 : Perm J) ∈ atVertex s i :=
  atVertex_iff.mpr ⟨by rw [support_one]; exact empty_subset _,Or.inl rfl⟩

theorem marked_one (M : Matrix J J ℂ) (i : J) : markedWeight M i 1 = (M i i).re := by
  simp [markedWeight,vertices,cycleTerm,parityWeight]

theorem vertex_expansion (alt : Bool) (hm : M.IsHermitian) (hi : i ∈ s) :
    (principalSum alt M s).re =
      ∑ c ∈ atVertex s i, (cycleTerm alt M (vertices i c) c).re *
        (principalSum alt M (s \ vertices i c)).re := by
  have e : cycleTerm alt M (vertices i 1) 1 = M i i := by
    cases alt <;> simp [cycleTerm,vertices,parityWeight]
  rw [cycle_expansion alt hm hi,← add_sum_erase _ _ (vertex_one s i),e,
    show vertices i 1 = {i} by simp [vertices],sdiff_singleton_eq_erase]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have hv : vertices i c = c.support := insert_eq_of_mem (cyclesAt_iff.mp hc).2.2
  rw [hv]

theorem signed_expansion (hm : M.IsHermitian) (hi : i ∈ s) :
    signedMinor M s = ∑ c ∈ atVertex s i, -markedWeight M i c *
      signedMinor M (s \ vertices i c) := by
  rw [signedMinor,vertex_expansion true hm.neg hi]
  refine sum_congr rfl fun c hc => ?_
  have ew : cycleTerm true (-M) (vertices i c) c = -cycleTerm false M (vertices i c) c := by
    rcases (atVertex_iff.mp hc).2 with rfl|⟨hc,h⟩
    · simp [vertices,cycleTerm,parityWeight]
    have es : parityWeight true c = -(-1:ℂ)^c.support.card := by
      simp [parityWeight,hc.sign]
    rw [show vertices i c = c.support from insert_eq_of_mem h,cycleTerm,cycleTerm,es,
      show parityWeight false c = 1 by rfl,one_mul]
    simp only [Matrix.neg_apply,prod_neg]
    rw [← mul_assoc,neg_mul,← mul_pow,neg_one_mul,neg_neg,one_pow,neg_one_mul]
  rw [ew,Complex.neg_re]
  rfl

omit [Fintype J] in
theorem merge_sdiff (t s d : Finset J) : t \ (d ∪ s) = (t \ s) \ d := by
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

theorem pivot_sum (hi : i ∈ s) (G K : Finset J → ℝ)
    (w : Perm J → ℝ)
    (he : ∀ d : Finset J, i ∈ d → G d = ∑ c ∈ atVertex d i, w c * G (d \ vertices i c)) :
    (∑ d ∈ s.powerset with i ∈ d, G d * K d) =
      ∑ c ∈ atVertex s i, w c *
        ∑ a ∈ (s \ vertices i c).powerset, G a * K (a ∪ vertices i c) := by
  let D := fun c : Perm J => s.powerset.filter (fun d => vertices i c ⊆ d)
  have hswap (d : Finset J) (c : Perm J) :
      d ∈ s.powerset.filter (fun d => i ∈ d) ∧ c ∈ atVertex d i ↔
      d ∈ D c ∧ c ∈ atVertex s i := by
    simp only [D,mem_filter,mem_powerset,atVertex_iff,vertices,insert_subset_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2,h.2.1⟩,h.2.1.trans h.1.1,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2,h.2.2⟩⟩
  calc
    _ = ∑ d ∈ s.powerset with i ∈ d, ∑ c ∈ atVertex d i,
        (w c * G (d \ vertices i c)) * K d := by
      refine sum_congr rfl fun d hd => ?_
      rw [he d (mem_filter.mp hd).2,sum_mul]
    _ = ∑ c ∈ atVertex s i, ∑ d ∈ D c, (w c * G (d \ vertices i c)) * K d :=
      sum_comm' hswap
    _ = _ := by
      refine sum_congr rfl fun c hc => ?_
      rw [mul_sum]
      have hv := vertices_sub hi hc
      refine sum_bij' (fun d _ => d \ vertices i c) (fun a _ => a ∪ vertices i c)
        ?_ ?_ ?_ ?_ ?_
      · intro d hd
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hd).1)
          (Finset.Subset.refl _))
      · intro a ha
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
          ((mem_powerset.mp ha).trans sdiff_subset) hv),subset_union_right⟩
      · intro d hd
        exact sdiff_union_of_subset (mem_filter.mp hd).2
      · intro a ha
        exact union_sdiff_cancel_right (Finset.disjoint_left.mpr
          fun _ h h' => (mem_sdiff.mp (mem_powerset.mp ha h)).2 h')
      · intro d hd
        rw [sdiff_union_of_subset (mem_filter.mp hd).2,mul_assoc]

end QuantumImmanantPetz
