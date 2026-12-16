module

public import QuantumImmanantPetz.MomentConvolution

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Repetition is arbitrary. A minor with two copies of the same
label vanishes. After exposing a cycle, delete all the labels it visits
from the set of permitted numerator rows. -/

open Equiv.Perm

variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Matrix I I ℂ} {f : J → I} {s t v : Finset J} {i : J}

def copyMatrix (f : J → I) (M : Matrix I I ℂ) := M.submatrix f f

def unusedCopies (f : J → I) (s v : Finset J) :=
  (s \ v).filter fun j => f j ∉ v.image f

def distinctWeight (M : Matrix I I ℂ) (f : J → I) (i : J) (c : Perm J) :=
  if Set.InjOn f (vertices i c : Set J) then markedWeight (copyMatrix f M) i c else 0

omit [DecidableEq I] in
theorem minor_distinct (h : signedMinor (copyMatrix f M) s ≠ 0) :
    Set.InjOn f (s : Set J) := by
  intro x hx y hy he
  by_contra hn
  apply h
  rw [signedMinor,principal_det,retainRows_det]
  have hxy : (⟨x,hx⟩ : s) ≠ ⟨y,hy⟩ := fun e => hn (congrArg Subtype.val e)
  rw [Matrix.det_zero_of_row_eq hxy,Complex.zero_re]
  funext k
  change -M (f x) (f k.val) = -M (f y) (f k.val)
  rw [he]

omit [Fintype J] in
theorem unused_subset (f : J → I) (s v : Finset J) :
    unusedCopies f s v ⊆ s \ v := filter_subset _ _

omit [Fintype J] in
theorem unused_iff {a : Finset J} (ha : a ⊆ s \ v) (hf : Set.InjOn f (a : Set J))
    (hv : Set.InjOn f (v : Set J)) :
    Set.InjOn f ((a ∪ v : Finset J) : Set J) ↔ a ⊆ unusedCopies f s v := by
  constructor
  · intro he x hx
    refine mem_filter.mpr ⟨ha hx,?_⟩
    intro h
    obtain ⟨y,hy,ey⟩ := mem_image.mp h
    have e : y = x := he (mem_union_right _ hy) (mem_union_left _ hx) ey
    exact (mem_sdiff.mp (ha hx)).2 (e ▸ hy)
  · intro h x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hf hx hy e
    · exact False.elim ((mem_filter.mp (h hx)).2 (mem_image.mpr ⟨y,hy,e.symm⟩))
    · exact False.elim ((mem_filter.mp (h hy)).2 (mem_image.mpr ⟨x,hx,e⟩))
    · exact hv hx hy e

def freshPart (M : Matrix I I ℂ) (f : J → I) (t d : Finset J) :=
  if Set.InjOn f (d : Set J) then momentPart (copyMatrix f M) (t \ d) else 0

theorem fresh_term (M : Matrix I I ℂ) (f : J → I) (t d : Finset J) :
    signedMinor (copyMatrix f M) d * momentPart (copyMatrix f M) (t \ d) =
      signedMinor (copyMatrix f M) d * freshPart M f t d := by
  by_cases h : signedMinor (copyMatrix f M) d = 0
  · rw [h,zero_mul,zero_mul]
  rw [freshPart,ite_eq_left (minor_distinct h)]

theorem fresh_ratio (M : Matrix I I ℂ) (f : J → I) (s t : Finset J)
    (i : J) (c : Perm J) :
    markedWeight (copyMatrix f M) i c *
      (∑ a ∈ (s \ vertices i c).powerset, signedMinor (copyMatrix f M) a *
        freshPart M f t (a ∪ vertices i c)) =
    distinctWeight M f i c *
      momentRatio (copyMatrix f M) (t \ vertices i c) (unusedCopies f s (vertices i c)) := by
  let v := vertices i c
  let N := copyMatrix f M
  let k := fun a => signedMinor N a * freshPart M f t (a ∪ v)
  by_cases hv : Set.InjOn f (v : Set J)
  · rw [distinctWeight,ite_eq_left hv]
    apply congrArg (markedWeight N i c * ·)
    calc
      _ = ∑ a ∈ (unusedCopies f s v).powerset, k a := by
        symm
        apply sum_subset (powerset_mono.mpr (unused_subset f s v))
        intro a ha hn
        by_cases he : signedMinor N a = 0
        · dsimp only [k]
          rw [he,zero_mul]
        have hn' := mt (unused_iff (mem_powerset.mp ha) (minor_distinct he) hv).mp
          (mt mem_powerset.mpr hn)
        dsimp only [k]
        rw [freshPart,ite_eq_right hn',mul_zero]
      _ = _ := by
        refine sum_congr rfl fun a ha => ?_
        by_cases he : signedMinor N a = 0
        · change signedMinor N a * _ = signedMinor N a * _
          rw [he,zero_mul,zero_mul]
        have hu := mem_powerset.mp ha
        have h := (unused_iff (hu.trans (unused_subset f s v)) (minor_distinct he) hv).mpr hu
        dsimp only [k]
        rw [freshPart,ite_eq_left h,merge_sdiff]
  · rw [distinctWeight,ite_eq_right hv,zero_mul]
    have hz (a : Finset J) : k a = 0 := by
      have hn : ¬ Set.InjOn f ((a ∪ v : Finset J) : Set J) :=
        fun h => hv (h.mono (Finset.coe_subset.mpr subset_union_right))
      dsimp only [k]
      rw [freshPart,ite_eq_right hn,mul_zero]
    rw [sum_eq_zero (fun a _ => hz a),mul_zero]

theorem distinct_erase (f : J → I) (hm : M.IsHermitian) (hi : i ∈ s) (t : Finset J) :
    momentRatio (copyMatrix f M) t (s.erase i) = momentRatio (copyMatrix f M) t s +
      ∑ c ∈ atVertex s i, distinctWeight M f i c *
        momentRatio (copyMatrix f M) (t \ vertices i c) (unusedCopies f s (vertices i c)) := by
  let N := copyMatrix f M
  have hn : N.IsHermitian := hm.submatrix f
  have he := pivot_sum hi (signedMinor N) (freshPart M f t)
    (fun c => -markedWeight N i c) (fun _ h => signed_expansion hn h)
  have eh :
      (∑ d ∈ s.powerset with i ∈ d, signedMinor N d * momentPart N (t \ d)) =
      -(∑ c ∈ atVertex s i, distinctWeight M f i c *
        momentRatio N (t \ vertices i c) (unusedCopies f s (vertices i c))) := by
    dsimp only [N] at *
    have hsum :
        (∑ d ∈ s.powerset with i ∈ d,
          signedMinor (copyMatrix f M) d * momentPart (copyMatrix f M) (t \ d)) =
        ∑ d ∈ s.powerset with i ∈ d,
          signedMinor (copyMatrix f M) d * freshPart M f t d :=
      sum_congr rfl fun d _ => fresh_term M f t d
    rw [hsum,he]
    simp only [neg_mul,sum_neg_distrib,fresh_ratio]
  rw [ratio_split (copyMatrix f M) t s i,eh]
  dsimp only [N]
  abel

end QuantumImmanantPetz
