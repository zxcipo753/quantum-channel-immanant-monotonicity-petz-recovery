module

public import QuantumImmanantPetz.MomentExpansion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Coefficients of the quotient obtained by retaining a prescribed
set of rows in the numerator. At the full set the two contributions
of the marked cycle cancel. -/

open Equiv.Perm

variable {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} {s t : Finset J} {i : J}

def momentRatio (M : Matrix J J ℂ) (t s : Finset J) :=
  ∑ d ∈ s.powerset, signedMinor M d * momentPart M (t \ d)

theorem ratio_empty (M : Matrix J J ℂ) (t : Finset J) :
    momentRatio M t ∅ = momentPart M t := by
  simp [momentRatio,signedMinor,principal_empty]

omit [Fintype J] in
theorem powerset_erase_filter (s : Finset J) (i : J) :
    s.powerset.filter (fun d => i ∉ d) = (s.erase i).powerset := by
  ext d
  rw [mem_filter,mem_powerset,mem_powerset]
  exact ⟨fun h _ hx => mem_erase.mpr ⟨fun e => h.2 (e ▸ hx),h.1 hx⟩,
    fun h => ⟨h.trans (erase_subset _ _),fun e => notMem_erase _ _ (h e)⟩⟩

omit [Fintype J] in
theorem complement_sum (hi : i ∈ t) (G K : Finset J → ℝ) :
    (∑ a ∈ (t.erase i).powerset, K a * G (t \ a)) =
      ∑ d ∈ t.powerset with i ∈ d, G d * K (t \ d) := by
  refine sum_bij' (fun a _ => t \ a) (fun d _ => t \ d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,mem_sdiff.mpr
      ⟨hi,fun h => notMem_erase _ _ (mem_powerset.mp ha h)⟩⟩
  · intro d hd
    apply mem_powerset.mpr
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨fun e => hn (e.symm ▸ (mem_filter.mp hd).2),hj⟩
  · intro a ha
    exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp ha).trans (erase_subset _ _))
  · intro d hd
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hd).1)
  · intro a ha
    rw [Finset.sdiff_sdiff_eq_self ((mem_powerset.mp ha).trans (erase_subset _ _)),mul_comm]

theorem ratio_split (M : Matrix J J ℂ) (t s : Finset J) (i : J) :
    momentRatio M t s =
      (∑ d ∈ s.powerset with i ∈ d, signedMinor M d * momentPart M (t \ d)) +
      momentRatio M t (s.erase i) := by
  unfold momentRatio
  rw [← powerset_erase_filter,sum_filter_add_sum_filter_not]

theorem ratio_erase (hm : M.IsHermitian) (hi : i ∈ s) (t : Finset J) :
    momentRatio M t (s.erase i) = momentRatio M t s +
      ∑ c ∈ atVertex s i, markedWeight M i c *
        momentRatio M (t \ vertices i c) (s \ vertices i c) := by
  have he := pivot_sum hi (signedMinor M) (fun d => momentPart M (t \ d))
    (fun c => -markedWeight M i c) (fun _ h => signed_expansion hm h)
  simp only [merge_sdiff,neg_mul,sum_neg_distrib] at he
  rw [ratio_split M t s i,he]
  unfold momentRatio
  abel

theorem ratio_full (hm : M.IsHermitian) (hi : i ∈ t) :
    momentRatio M t t = 0 := by
  have hf := pivot_sum hi (momentPart M) (fun d => signedMinor M (t \ d))
    (markedWeight M i) (fun _ h => vertex_expansion false hm h)
  have e : momentRatio M t (t.erase i) =
      ∑ c ∈ atVertex t i, markedWeight M i c *
        momentRatio M (t \ vertices i c) (t \ vertices i c) := by
    rw [momentRatio,complement_sum hi,hf]
    refine sum_congr rfl fun c _ => congrArg (markedWeight M i c * ·) ?_
    let u := t \ vertices i c
    refine sum_bij' (fun a _ => u \ a) (fun a _ => u \ a) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_powerset.mpr sdiff_subset
    · exact fun _ _ => mem_powerset.mpr sdiff_subset
    · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
    · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
    · intro a ha
      rw [merge_sdiff,Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha),mul_comm]
  have z := ratio_erase hm hi t
  rw [e] at z
  exact (add_right_cancel (z.symm.trans (zero_add _).symm) : momentRatio M t t = 0)

end QuantumImmanantPetz
