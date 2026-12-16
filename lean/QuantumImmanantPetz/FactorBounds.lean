module

public import QuantumImmanantPetz.DisjointActions

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Restricted characters need not be irreducible. Their sums are
nonnegative by the Hilbert–Schmidt square of the averaging operator.
This justifies multiplying the two monotonicity inequalities. -/

section Average

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]

theorem restricted_sum_nonneg (U : G →* unitary (Matrix D D ℂ)) :
    0 ≤ ∑ g, charReal U g := by
  let S := ∑ g, (U g).val
  have he (k : G) : (U k).valᴴ * S = S := by
    have he' : (U k).valᴴ = (U k⁻¹).val := by rw [map_inv]; rfl
    unfold S
    rw [he',Matrix.mul_sum]
    simp only [rep_mul]
    exact (Group.mulLeft_bijective k⁻¹).sum_comp (fun g => (U g).val)
  have h := hs_nonneg S
  have e : Sᴴ * S = ∑ _k : G, S := by
    conv_lhs => lhs; rw [show S = ∑ g, (U g).val from rfl,Matrix.conjTranspose_sum]
    rw [Matrix.sum_mul]
    exact sum_congr rfl fun k _ => he k
  rw [hs,e,Matrix.trace_sum,Complex.re_sum,sum_const,card_univ,nsmul_eq_mul] at h
  have ht := nonneg_of_mul_nonneg_right h (by positivity : (0:ℝ) < Fintype.card G)
  unfold S at ht
  rw [Matrix.trace_sum,Complex.re_sum] at ht
  simp only [charReal,character_re,← sum_div]
  exact div_nonneg ht (by positivity)

end Average

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

variable {M N : Matrix I I ℝ}

def restrictedPoly (U : H →* unitary (Matrix D D ℂ)) (A : Subgroup H) (M : Matrix I I ℝ) :=
  ∑ x : A, charReal U x.val * term M x.val.val

theorem restricted_bounds [Nonempty D] (A : Subgroup H)
    (h : ∀ x : A, x.val ≠ 1 → charReal U x.val ≤ 0)
    (hm : ∀ i, M i i = 1) (hn : ∀ i, N i i = 1)
    (h₀ : ∀ i j, 0 ≤ M i j) (h₁ : ∀ i j, M i j ≤ N i j) (h₂ : ∀ i j, N i j ≤ 1) :
    0 ≤ restrictedPoly U A N ∧ restrictedPoly U A N ≤ restrictedPoly U A M := by
  have e {B : Matrix I I ℝ} (hb : ∀ i, B i i = 1) : term B 1 = 1 :=
    prod_eq_one fun i _ => hb i
  constructor
  · refine (restricted_sum_nonneg (U.comp A.subtype)).trans ?_
    apply sum_le_sum
    intro x _
    change charReal U x.val ≤ charReal U x.val * term N x.val.val
    by_cases hx : x.val = 1
    · rw [hx]; change _ ≤ _ * term N 1; rw [e hn,mul_one]
    have he : term N x.val.val ≤ 1 := prod_le_one₀
      (fun i _ => (h₀ _ _).trans (h₁ _ _)) (fun i _ => h₂ _ _)
    simpa only [mul_one] using mul_le_mul_of_nonpos_left he (h x hx)
  · apply sum_le_sum
    intro x _
    by_cases hx : x.val = 1
    · rw [hx]
      change _ * term N 1 ≤ _ * term M 1
      rw [e hm,e hn]
    exact mul_le_mul_of_nonpos_left (term_mono h₀ h₁ _) (h x hx)

theorem factor_identity {A B : Subgroup H}
    (hb : Function.Bijective (fun p : A × B => p.1.val * p.2.val))
    (hf : ∀ (x : A) (y : B), Disjoint x.val.val.support y.val.val.support ∧
      charReal U (x.val*y.val) = charReal U x.val * charReal U y.val)
    (hm : ∀ i, M i i = 1) :
    polynomial (charReal U) M = restrictedPoly U A M * restrictedPoly U B M := by
  unfold polynomial restrictedPoly
  rw [← hb.sum_comp (fun g => charReal U g * term M g.val),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [(hf x y).2,match_term_disjoint hm (hf x y).1]
  ring

theorem five_monotone [Nonempty D] (hu : irreducible U) (hc : fiveCases U)
    (hm : ∀ i, M i i = 1) (hn : ∀ i, N i i = 1)
    (h₀ : ∀ i j, 0 ≤ M i j) (h₁ : ∀ i j, M i j ≤ N i j) (h₂ : ∀ i j, N i j ≤ 1) :
    polynomial (charReal U) N ≤ polynomial (charReal U) M := by
  have h (he : ∀ g : H, g ≠ 1 → charReal U g ≤ 0) :
      polynomial (charReal U) N ≤ polynomial (charReal U) M := by
    have hs := coefficient_decrease (character U) he h₀ h₁
      (fun i => (hm i).trans (hn i).symm)
    rw [statistic_re,statistic_re] at hs
    exact hs
  rcases hc with e|e|⟨A,B,_,_,hb,ha,hb',hf⟩
  · exact h (fun g hg => (hg (e g)).elim)
  · have hn' : ¬∀ g, U g = 1 := by
      obtain ⟨_,_,⟨g,_,hg⟩,_⟩ := e
      exact fun hall => hg (hall g)
    exact h ((sign_degree_criterion hu hn').mpr e)
  · rw [factor_identity hb hf hn,factor_identity hb hf hm]
    obtain ⟨hA,hA'⟩ := restricted_bounds A ha hm hn h₀ h₁ h₂
    obtain ⟨hB,hB'⟩ := restricted_bounds B hb' hm hn h₀ h₁ h₂
    exact mul_le_mul hA' hB' hB (hA.trans hA')

end QuantumImmanantPetz
