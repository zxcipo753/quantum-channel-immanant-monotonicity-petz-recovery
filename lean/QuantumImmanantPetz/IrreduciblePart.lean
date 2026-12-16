module

public import QuantumImmanantPetz.InvariantBasis

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G X J : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {U : G →* unitary (Matrix X X ℂ)} {Q : Matrix X J ℂ}

theorem compress_representation (hq : Qᴴ * Q = 1)
    (hw : stableSpace U (LinearMap.range Q.mulVecLin)) :
    ∃ V : G →* unitary (Matrix J J ℂ), ∀ g, Q * (V g).val = (U g).val * Q := by
  let R := fun g => Qᴴ * (U g).val * Q
  have hR (g : G) : Q * R g = (U g).val * Q := invariant_extension hq hw _
  have h₁ : R 1 = 1 := by
    unfold R
    rw [map_one]
    change Qᴴ * 1 * Q = _
    rw [Matrix.mul_one,hq]
  have hm (g h : G) : R (g*h) = R g * R h := by
    change Qᴴ * (U (g*h)).val * Q = Qᴴ * (U g).val * Q * R h
    rw [Matrix.mul_assoc _ Q,hR,map_mul]
    change Qᴴ * ((U g).val * (U h).val) * Q = _
    simp only [Matrix.mul_assoc]
  have he (g : G) : R g⁻¹ = (R g)ᴴ := by
    unfold R
    rw [map_inv,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc]
    rfl
  have hv (g : G) : R g ∈ unitary (Matrix J J ℂ) := by
    change (R g)ᴴ * R g = 1 ∧ R g * (R g)ᴴ = 1
    rw [← he,← hm,← hm,inv_mul_cancel,mul_inv_cancel,h₁]
    exact ⟨rfl,rfl⟩
  exact ⟨{ toFun := fun g => ⟨R g,hv g⟩
           map_one' := Subtype.ext h₁
           map_mul' := fun g h => Subtype.ext (hm g h) },hR⟩

theorem compress_irreducible (hq : Qᴴ * Q = 1)
    (hmin : ∀ K : Submodule ℂ (X → ℂ), K ≤ LinearMap.range Q.mulVecLin →
      stableSpace U K → K = ⊥ ∨ K = LinearMap.range Q.mulVecLin)
    {V : G →* unitary (Matrix J J ℂ)} (he : ∀ g, Q * (V g).val = (U g).val * Q) :
    irreducible V := by
  intro K hk
  have h₁ : K.map Q.mulVecLin ≤ LinearMap.range Q.mulVecLin :=
    fun _ h => by obtain ⟨v,_,rfl⟩ := h; exact ⟨v,rfl⟩
  have h₂ : stableSpace U (K.map Q.mulVecLin) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,hk g v hv,by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]⟩
  have inj := Submodule.map_injective_of_injective (columns_injective hq)
  rcases hmin _ h₁ h₂ with h|h
  · exact Or.inl (inj (h.trans (Submodule.map_bot _).symm))
  · exact Or.inr (inj (h.trans (Submodule.map_top _).symm))

theorem irreducible_part {W : Submodule ℂ (X → ℂ)} (hw : W ≠ ⊥) (hs : stableSpace U W) :
    ∃ (n : ℕ) (_h : 0 < n) (V : G →* unitary (Matrix (Fin n) (Fin n) ℂ))
        (Q : Matrix X (Fin n) ℂ), irreducible V ∧ Qᴴ * Q = 1 ∧
      LinearMap.range Q.mulVecLin ≤ W ∧ ∀ g, Q * (V g).val = (U g).val * Q := by
  obtain ⟨L,hl,hw',hu,hmin⟩ := minimal_space hw hs
  obtain ⟨n,hn,R,hr,he⟩ := coordinates_basis L hl
  rw [← he] at hu hmin hw'
  obtain ⟨V,hV⟩ := compress_representation hr hu
  exact ⟨n,hn,V,R,compress_irreducible hr hmin hV,hr,hw',hV⟩

end QuantumImmanantPetz
