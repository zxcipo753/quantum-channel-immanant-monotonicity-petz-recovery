module

public import QuantumImmanantPetz.ComplexSeparation
public import QuantumImmanantPetz.Exceptional

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Distinct normalized character functions are counted once, without
weighting by the representation degree or the choice of a basis. -/

abbrev characterLines (G : Type) [Group G] :=
  {χ : G → ℂ // ∃ n : ℕ, 0 < n ∧ ∃ U : G →* unitary (Matrix (Fin n) (Fin n) ℂ),
    irreducible U ∧ character U = χ}

variable {G : Type} [Group G]

theorem line_cycle (χ : characterLines G) (g k : G) : χ.val (g*k) = χ.val (k*g) := by
  rcases χ with ⟨_,_,_,U,_,rfl⟩
  exact character_cycle U g k

theorem line_inv (χ : characterLines G) (g : G) : χ.val g⁻¹ = star (χ.val g) := by
  rcases χ with ⟨_,_,_,U,_,rfl⟩
  exact character_inv U g

def lineVector (χ : characterLines G) (c : ConjClasses G) : ℂ :=
  χ.val (ConjClasses.exists_rep c).choose

theorem line_value (χ : characterLines G) (g : G) : lineVector χ (ConjClasses.mk g) = χ.val g := by
  let x := (ConjClasses.exists_rep (ConjClasses.mk g)).choose
  have he : ConjClasses.mk x = ConjClasses.mk g :=
    (ConjClasses.exists_rep (ConjClasses.mk g)).choose_spec
  obtain ⟨k,hk⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  change χ.val x = χ.val g
  exact (show χ.val x = χ.val (k*x*k⁻¹) by rw [line_cycle χ (k*x),inv_mul_cancel_left]).trans
    (congrArg χ.val hk)

variable [Fintype G]

theorem line_orthogonal {χ ψ : characterLines G} (hne : χ ≠ ψ) :
    (∑ g, χ.val g⁻¹ * ψ.val g) = 0 := by
  by_contra hz
  apply hne
  apply Subtype.ext
  obtain ⟨n,hn,U,hu,he⟩ := χ.property
  obtain ⟨m,hm,V,hv,hf⟩ := ψ.property
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [← he,← hf] at hz ⊢
  exact (funext (character_dual_pair hu hv hz)).symm

theorem line_nonzero (χ : characterLines G) : (∑ g, χ.val g⁻¹ * χ.val g) ≠ 0 := by
  have h₁ : χ.val 1 = 1 := by
    obtain ⟨n,hn,U,_,he⟩ := χ.property
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    rw [← he,character_one]
  have hz : 0 < ∑ g, Complex.normSq (χ.val g) :=
    sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨1,mem_univ _,by rw [h₁,map_one]; norm_num⟩
  simp_rw [line_inv,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  rw [← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr hz.ne'

def lineTransform (G : Type) [Group G] [Fintype G] :
    (ConjClasses G → ℂ) →ₗ[ℂ] (characterLines G → ℂ) where
  toFun f χ := ∑ g, f (ConjClasses.mk g) * χ.val g
  map_add' f k := by
    funext χ
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' z f := by
    funext χ
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem transform_injective : Function.Injective (lineTransform G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f he
  have hc (g k : G) : f (ConjClasses.mk (g*k)) = f (ConjClasses.mk (k*g)) :=
    congrArg f (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
      ⟨k,by rw [← mul_assoc,mul_inv_cancel_right]⟩))
  have h := central_complex_separation (fun g => f (ConjClasses.mk g)) hc
    (fun n hn V hV => congrFun he (⟨character V,n,hn,V,hV,rfl⟩ : characterLines G))
  funext c
  obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective c
  exact h g

theorem line_independent : LinearIndependent ℂ (lineVector (G := G)) := by
  apply linearIndependent_iff'.mpr
  intro s a he χ hχ
  let test := fun f : ConjClasses G → ℂ => ∑ g, χ.val g⁻¹ * f (ConjClasses.mk g)
  have h := congrArg test he
  simp only [test,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,line_value,mul_sum,
    Pi.zero_apply,mul_zero,sum_const_zero] at h
  rw [sum_comm,sum_eq_single_of_mem χ hχ] at h
  · simp_rw [mul_left_comm (χ.val _)] at h
    rw [← mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_right (line_nonzero χ)
  · intro ψ _ hne
    simp_rw [mul_left_comm (χ.val _)]
    rw [← mul_sum,line_orthogonal (Ne.symm hne),mul_zero]

theorem character_line_count (G : Type) [Group G] [Fintype G] :
    Nat.card (characterLines G) = Nat.card (ConjClasses G) := by
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  have hl := line_independent (G := G)
  let : Finite (characterLines G) := hl.finite
  let : Fintype (characterLines G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have hi := LinearMap.finrank_le_finrank_of_injective (transform_injective (G := G))
  rw [Module.finrank_pi,Module.finrank_pi] at hi
  exact le_antisymm (hl.fintype_card_le_finrank.trans_eq (Module.finrank_pi ℂ)) hi

end QuantumImmanantPetz
