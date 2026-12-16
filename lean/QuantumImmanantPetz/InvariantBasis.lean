module

public import QuantumImmanantPetz.NormalOrders

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! An isometric coordinate system for a nonzero invariant subspace.
The original representation uses functions with the algebraic module
structure. Transport along the Euclidean space equivalence only when
choosing the orthonormal basis. -/

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

omit [DecidableEq X] in
theorem coordinates_basis (W : Submodule ℂ (X → ℂ)) (hn : W ≠ ⊥) :
    ∃ (n : ℕ) (_h : 0 < n) (Q : Matrix X (Fin n) ℂ),
      Qᴴ * Q = 1 ∧ LinearMap.range Q.mulVecLin = W := by
  let e : EuclideanSpace ℂ X ≃ₗ[ℂ] (X → ℂ) := WithLp.linearEquiv 2 ℂ (X → ℂ)
  let L := W.comap e.toLinearMap
  let n := Module.finrank ℂ L
  let b : OrthonormalBasis (Fin n) ℂ L := stdOrthonormalBasis ℂ L
  let Q : Matrix X (Fin n) ℂ := Matrix.of fun x i => (b i).val x
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    change inner ℂ (b i).val (b j).val = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) h
    exact mul_comm _ _
  have hr : LinearMap.range Q.mulVecLin = W := by
    have hcol : Q.col = e.toLinearMap ∘ L.subtype ∘ b.toBasis := rfl
    rw [Matrix.range_mulVecLin,hcol,Set.range_comp,Set.range_comp,← Submodule.map_span,
      ← Submodule.map_span,b.toBasis.span_eq,Submodule.map_subtype_top]
    exact Submodule.map_comap_eq_of_surjective e.surjective W
  have hp : 0 < n := by
    by_contra! hz
    have : IsEmpty (Fin n) := ⟨fun i => (Nat.not_lt_of_ge (Nat.le_trans hz
      (Nat.zero_le i.val))) i.isLt⟩
    have he : Q.mulVecLin = 0 := by
      apply LinearMap.ext
      intro v
      funext x
      simp [Matrix.mulVec,dotProduct]
    exact hn (by rw [← hr,he,LinearMap.range_zero])
  exact ⟨n,hp,Q,hQ,hr⟩

omit [DecidableEq X] in
theorem columns_injective {Q : Matrix X J ℂ} (hq : Qᴴ * Q = 1) :
    Function.Injective Q.mulVecLin := by
  intro v w e
  have z := congrArg (fun x => Qᴴ *ᵥ x) e
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hq,Matrix.one_mulVec] using z

variable {G : Type} [Group G] {U : G →* unitary (Matrix X X ℂ)}

def stableSpace (U : G →* unitary (Matrix X X ℂ)) (W : Submodule ℂ (X → ℂ)) :=
  ∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W

theorem minimal_space {W : Submodule ℂ (X → ℂ)} (hw : W ≠ ⊥) (hs : stableSpace U W) :
    ∃ L : Submodule ℂ (X → ℂ), L ≠ ⊥ ∧ L ≤ W ∧ stableSpace U L ∧
      ∀ K : Submodule ℂ (X → ℂ), K ≤ L → stableSpace U K → K = ⊥ ∨ K = L := by
  let P (n : ℕ) : Prop :=
    ∃ K : Submodule ℂ (X → ℂ), K ≠ ⊥ ∧ K ≤ W ∧ stableSpace U K ∧ Module.finrank ℂ K = n
  have hP : ∃ n, P n := ⟨Module.finrank ℂ W, W, hw, le_rfl, hs, rfl⟩
  obtain ⟨L, hLne, hLW, hLs, hLdim⟩ := Nat.find_spec hP
  refine ⟨L, hLne, hLW, hLs, fun K hKL hKs => ?_⟩
  by_cases he : K = ⊥
  · exact Or.inl he
  · right
    have hle : Module.finrank ℂ L ≤ Module.finrank ℂ K := by
      rw [hLdim]
      exact Nat.find_min' hP ⟨K, he, hKL.trans hLW, hKs, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hKL hle

theorem invariant_extension {Q : Matrix X J ℂ} (hq : Qᴴ * Q = 1)
    (hw : stableSpace U (LinearMap.range Q.mulVecLin)) (g : G) :
    Q * (Qᴴ * (U g).val * Q) = (U g).val * Q := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  obtain ⟨w,hw'⟩ := hw g (Q *ᵥ v) ⟨v,rfl⟩
  change Q *ᵥ w = (U g).val *ᵥ (Q *ᵥ v) at hw'
  simp only [← Matrix.mulVec_mulVec]
  rw [← hw',Matrix.mulVec_mulVec w Qᴴ Q,hq,Matrix.one_mulVec]

end QuantumImmanantPetz
