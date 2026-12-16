module

public import QuantumImmanantPetz.WordProjection
public import QuantumImmanantPetz.Optics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype D] [DecidableEq D] [Nonempty D] {H : Subgroup (Perm I)}
    {U : H →* unitary (Matrix D D ℂ)}

def word (v : I → X → ℂ) (w : I → X) := ∏ i, v i (w i)

def innerArray (u v : I → X → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ x, star (u i x)*v j x

omit [DecidableEq I] [Fintype X] in
theorem word_shift (v : I → X → ℂ) (g : Perm I) (w : I → X) :
    word v (wordMove g w) = ∏ i, v (g i) (w i) := by
  rw [word,← Equiv.prod_comp g (fun i => v i (wordMove g w i))]
  refine prod_congr rfl fun i _ => ?_
  change v (g i) (w (g⁻¹ (g i))) = _
  rw [Perm.inv_def,symm_apply_apply]

theorem tensor_coefficient (u v : I → X → ℂ) (g : Perm I) :
    (∑ w, star (word u w)*word v (wordMove g w)) = term (innerArray u v) g := by
  have e := Fintype.prod_sum (κ := fun _ : I => X)
    (fun i x => star (u i x)*v (g i) x)
  refine Eq.trans ?_ e.symm
  exact sum_congr rfl fun w _ => by rw [word_shift,word,star_prod,prod_mul_distrib]

theorem sector_identity (hu : irreducible U) (u v : I → X → ℂ) :
    wordPair (sector U (word u)) (sector U (word v)) =
      sectorFactor H D * ∑ g, character U g * term (innerArray u v) g.val := by
  rw [sector_adjoint,sector_idempotent hu,sector_pair]
  simp_rw [tensor_coefficient]

theorem sector_probability (hu : irreducible U) (v : I → X → ℂ) :
    ((∑ w, Complex.normSq (sector U (word v) w) : ℝ):ℂ) =
      sectorFactor H D * ∑ g, character U g * term (innerArray v v) g.val := by
  rw [← word_norm,sector_identity hu]

theorem sector_norm_bound (hu : irreducible U) (f : (I → X) → ℂ) :
    ∑ w, Complex.normSq (sector U f w) ≤ ∑ w, Complex.normSq (f w) := by
  have e : wordPair (f-sector U f) (f-sector U f) = wordPair f f -
      wordPair (sector U f) (sector U f) := by
    have h₁ : wordPair f (sector U f) = wordPair (sector U f) (sector U f) := by
      rw [sector_adjoint,sector_idempotent hu]
    have h₂ : wordPair (sector U f) f = wordPair (sector U f) (sector U f) :=
      (sector_adjoint U f f).trans h₁
    have h₃ : wordPair (f-sector U f) (f-sector U f) =
        wordPair f f - wordPair f (sector U f) -
          (wordPair (sector U f) f - wordPair (sector U f) (sector U f)) := by
      simp only [wordPair,Pi.sub_apply,star_sub,sub_mul,mul_sub,sum_sub_distrib]
      ring
    rw [h₃,h₁,h₂,sub_self,sub_zero]
  rw [word_norm,word_norm,word_norm,← Complex.ofReal_sub,Complex.ofReal_inj] at e
  rw [← sub_nonneg,← e]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sector_unit (hu : irreducible U) (v : I → X → ℂ)
    (hv : ∀ i, ∑ x, Complex.normSq (v i x) = 1) :
    ∑ w, Complex.normSq (sector U (word v) w) ≤ 1 := by
  apply (sector_norm_bound hu _).trans
  have e := Fintype.prod_sum (κ := fun _ : I => X) (fun i x => Complex.normSq (v i x))
  simpa only [word,map_prod,hv,prod_const_one] using e.symm.le

end QuantumImmanantPetz
