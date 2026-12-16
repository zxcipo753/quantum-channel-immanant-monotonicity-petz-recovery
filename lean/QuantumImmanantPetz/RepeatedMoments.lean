module

public import QuantumImmanantPetz.MomentGrowth
public import QuantumImmanantPetz.GaussianRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open Equiv.Perm

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {f : J → I} {i j : J}

def repeatedMoment (u : Matrix I I ℂ) (f : J → I) (A : Matrix I I ℝ) :=
  (copyMatrix f (covariance u A)).permanent.re

omit [Fintype I] in
theorem repeated_eval (u : Matrix I I ℂ) (f : J → I) (A : Matrix I I ℝ) :
    repeatedMoment u f A = copyRatio u A f univ ∅ := by
  rw [copyRatio,ratio_empty,momentPart,(principal_full _).1]
  rfl

theorem repeated_edge (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (h : f i ≠ f j) :
    Complex.normSq (u (f i) (f j)) * (B (f i) (f j)^2 - A (f i) (f j)^2) ≤
      repeatedMoment u f B - repeatedMoment u f A := by
  have hij : i ≠ j := fun he => h (congrArg f he)
  let r := fun C s => copyRatio u C f univ s
  let w := fun C => cycleContribution u C f univ {i,j} i (swap i j)
  have hc : swap i j ∈ atVertex {i,j} i := by
    apply atVertex_iff.mpr
    rw [support_swap hij]
    exact ⟨Finset.Subset.refl _,Or.inr ⟨(show (swap i j).IsSwap from ⟨i,j,hij,rfl⟩).isCycle,
      mem_insert_self _ _⟩⟩
  have h₁ := ratio_edge_step hu hp hA hB ha hab f (subset_univ {i,j}) (mem_insert_self _ _) hc
  have h₂ := ratio_edge_step hu hp hA hB ha hab f (subset_univ {j}) (mem_singleton_self _)
    (vertex_one {j} j)
  have h₃ := (contribution_growth hu hp hA hB ha hab f (subset_univ {j}) (vertex_one {j} j)).2
  have h₄ := (ratio_growth hu hp hA hB ha hab f (subset_univ {i,j})).2
  rw [erase_insert (notMem_singleton.mpr hij)] at h₁
  rw [erase_singleton] at h₂
  have hw : w B - w A ≤ r B ∅ - r A ∅ := by
    unfold w r
    linarith only [h₁,h₂,h₃,h₄]
  have hv : vertices i (swap i j) = {i,j} := by simp [vertices,support_swap hij]
  rw [repeated_eval,repeated_eval]
  apply le_trans _ hw
  unfold w cycleContribution
  rw [distinct_pair hu hB h,distinct_pair hu hA h,hv,unused_all]
  let t := (univ : Finset J) \ {i,j}
  have hl := ratio_one hu hp hA ha f t
  have hm := (ratio_growth hu hp hA hB ha hab f (empty_subset t)).2
  have hf : 0 ≤ Complex.normSq (u (f i) (f j)) := Complex.normSq_nonneg _
  have hq := pow_le_pow_left₀ (ha (f i) (f j)) (hab (f i) (f j)) 2
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hf (sq_nonneg (B (f i) (f j)))),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hf (sub_nonneg.mpr hq))]

theorem repeated_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (f : J → I) :
    repeatedMoment u f A ≤ repeatedMoment u f B ∧
    ∀ i j : J, f i ≠ f j → u (f i) (f j) ≠ 0 → A (f i) (f j) < B (f i) (f j) →
      repeatedMoment u f A < repeatedMoment u f B := by
  constructor
  · rw [repeated_eval,repeated_eval]
    exact (ratio_growth hu hp hA hB ha hab f (empty_subset univ)).2
  · intro i j hij he hx
    exact sub_pos.mp ((mul_pos (Complex.normSq_pos.mpr he) (sub_pos.mpr
      (pow_lt_pow_left₀ hx (ha _ _) (by decide : (2:ℕ) ≠ 0)))).trans_le
        (repeated_edge hu hp hA hB ha hab hij))

def universalMoments (u : Matrix I I ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
    universalObservation u (fun A B => repeatedMoment u f A ≤ repeatedMoment u f B)

theorem moments_phase_iff (hu : u.IsHermitian) :
    universalMoments u ↔ phaseCondition 1 u := by
  constructor
  · intro h
    apply (bunch_phase_iff hu).mp
    have he (A : Matrix I I ℝ) : repeatedMoment u id A = (covariance u A).permanent.re := by
      rw [repeatedMoment,copyMatrix,Matrix.submatrix_id_id]
    have e := h I id
    simp_rw [he] at e
    exact e
  · intro hp K _ _ g X Y E _ _ _ _ _ ρ V hr _ hv A B _ _
    have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
    have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
    exact (repeated_growth hu hp hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
      (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) g).1

theorem repeated_exact {X Y E : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (hu : u.IsHermitian) (hp : phaseCondition 1 u) (hf : Function.Surjective f)
    (ho : ∀ i j, u i j = 0 → quantumArray (1/2) ρ i j = quantumArray (1/2) (outputs V ρ) i j) :
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    repeatedMoment u f A ≤ repeatedMoment u f B ∧
    (repeatedMoment u f A = repeatedMoment u f B ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  intro A B
  have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
  have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
  have e := repeated_growth hu hp hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) f
  refine ⟨e.1,observed_exact x hr hv (repeatedMoment u f) ?_ ho⟩
  intro a b
  obtain ⟨l,rfl⟩ := hf a
  obtain ⟨k,rfl⟩ := hf b
  exact e.2 l k

end QuantumImmanantPetz
