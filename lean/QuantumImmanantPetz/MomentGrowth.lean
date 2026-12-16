module

public import QuantumImmanantPetz.LabelCycles

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Induct first on the copies in the denominator and then on the
number of rows deleted in the numerator. The empty numerator gives
the ordinary repeated permanent. -/

open Equiv.Perm

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {s t : Finset J} {i : J} {c : Perm J}

def copyRatio (u : Matrix I I ℂ) (A : Matrix I I ℝ) (f : J → I) (t s : Finset J) :=
  momentRatio (copyMatrix f (covariance u A)) t s

def cycleContribution (u : Matrix I I ℂ) (A : Matrix I I ℝ) (f : J → I)
    (t s : Finset J) (i : J) (c : Perm J) :=
  distinctWeight (covariance u A) f i c *
    copyRatio u A f (t \ vertices i c) (unusedCopies f s (vertices i c))

omit [Fintype I] in
theorem copyRatio_step (hu : u.IsHermitian) (hA : A.IsSymm)
    (f : J → I) (hi : i ∈ s) (t : Finset J) :
    copyRatio u A f t (s.erase i) = copyRatio u A f t s +
      ∑ c ∈ atVertex s i, cycleContribution u A f t s i c :=
  distinct_erase f (phase_hermitian _ _ hu hA) hi t

omit [Fintype I] [Fintype J] in
theorem unused_sub (f : J → I) (hs : s ⊆ t) (v : Finset J) :
    unusedCopies f s v ⊆ t \ v :=
  (unused_subset _ _ _).trans (sdiff_subset_sdiff hs Subset.rfl)

theorem ratio_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (f : J → I) (hs : s ⊆ t) :
    0 ≤ copyRatio u A f t s ∧ copyRatio u A f t s ≤ copyRatio u B f t s := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    suffices h : ∀ d : Finset J, d ⊆ t →
        0 ≤ copyRatio u A f t (t \ d) ∧
        copyRatio u A f t (t \ d) ≤ copyRatio u B f t (t \ d) by
      simpa only [Finset.sdiff_sdiff_eq_self hs] using h (t \ s) sdiff_subset
    intro d
    induction d using Finset.induction_on with
    | empty =>
      intro _
      rw [sdiff_empty]
      rcases t.eq_empty_or_nonempty with rfl|⟨j,hj⟩
      · simp [copyRatio,ratio_empty,momentPart,principal_empty]
      have h₁ : (copyMatrix f (covariance u A)).IsHermitian :=
        (phase_hermitian _ _ hu hA).submatrix f
      have h₂ : (copyMatrix f (covariance u B)).IsHermitian :=
        (phase_hermitian _ _ hu hB).submatrix f
      simp only [copyRatio,ratio_full h₁ hj,ratio_full h₂ hj,le_refl,and_self]
    | @insert j d hj hd =>
      intro h
      obtain ⟨ht,hd'⟩ := insert_subset_iff.mp h
      have hm : j ∈ t \ d := mem_sdiff.mpr ⟨ht,hj⟩
      have hprev := hd hd'
      have hk (c : Perm J) (hc : c ∈ atVertex (t \ d) j) :
          0 ≤ cycleContribution u A f t (t \ d) j c ∧
          cycleContribution u A f t (t \ d) j c ≤ cycleContribution u B f t (t \ d) j c := by
        obtain ⟨hn,hg⟩ := distinct_growth hu hp ha hab f hc
        have hss := sdiff_ssubset ((vertices_sub hm hc).trans sdiff_subset)
          ⟨j,mem_insert_self _ _⟩
        obtain ⟨hx,hy⟩ := ih _ hss (unused_sub f (s := t \ d) sdiff_subset _)
        exact ⟨mul_nonneg hn hx,mul_le_mul hg hy hx (hn.trans hg)⟩
      rw [sdiff_insert,copyRatio_step hu hA f hm,copyRatio_step hu hB f hm]
      exact ⟨add_nonneg hprev.1 (sum_nonneg fun c hc => (hk c hc).1),
        add_le_add hprev.2 (sum_le_sum fun c hc => (hk c hc).2)⟩

theorem contribution_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (f : J → I) (hs : s ⊆ t) (hc : c ∈ atVertex s i) :
    0 ≤ cycleContribution u A f t s i c ∧
    cycleContribution u A f t s i c ≤ cycleContribution u B f t s i c := by
  obtain ⟨hw,hv⟩ := distinct_growth hu hp ha hab f hc
  obtain ⟨hn,hg⟩ := ratio_growth hu hp hA hB ha hab f (unused_sub f hs (vertices i c))
  exact ⟨mul_nonneg hw hn,mul_le_mul hv hg hn (hw.trans hv)⟩

omit [Fintype I] [Fintype J] in
theorem unused_all (f : J → I) (s : Finset J) : unusedCopies f s s = ∅ := by
  simp [unusedCopies]

theorem ratio_one (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (f : J → I) (t : Finset J) :
    1 ≤ copyRatio u A f t ∅ := by
  induction t using Finset.induction_on with
  | empty => simp [copyRatio,ratio_empty,momentPart,principal_empty]
  | @insert i t hi ih =>
    have hs : ({i} : Finset J) ⊆ insert i t := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hr := (ratio_growth hu hp hA hA ha (fun _ _ => le_rfl) f hs).1
    have e := copyRatio_step hu hA f (mem_singleton_self i) (insert i t)
    rw [erase_singleton] at e
    rw [e]
    have hle := single_le_sum (f := cycleContribution u A f (insert i t) {i} i)
      (fun _ hc => (contribution_growth hu hp hA hA ha (fun _ _ => le_rfl) f hs hc).1)
      (vertex_one {i} i)
    refine le_trans ?_ (hle.trans (le_add_of_nonneg_left hr))
    rw [cycleContribution,distinct_one,one_mul,show vertices i 1 = {i} by simp [vertices],
      unused_all,sdiff_singleton_eq_erase,erase_insert hi]
    exact ih

theorem ratio_edge_step (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (f : J → I) (hs : s ⊆ t) (hi : i ∈ s) (hc : c ∈ atVertex s i) :
    (copyRatio u B f t s - copyRatio u A f t s) +
      (cycleContribution u B f t s i c - cycleContribution u A f t s i c) ≤
    copyRatio u B f t (s.erase i) - copyRatio u A f t (s.erase i) := by
  rw [copyRatio_step hu hB f hi,copyRatio_step hu hA f hi,add_sub_add_comm,← sum_sub_distrib]
  exact add_le_add le_rfl (single_le_sum (fun _ h => sub_nonneg.mpr
    (contribution_growth hu hp hA hB ha hab f hs h).2) hc)

end QuantumImmanantPetz
