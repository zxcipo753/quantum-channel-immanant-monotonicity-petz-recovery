module

public import QuantumImmanantPetz.GaussianWords

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Complex Gaussian moments for a rectangular factor. The column
labels can repeat and the covariance can be singular. -/

open MeasureTheory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def rowMonomial (M : Matrix J I ℂ) (v : J → I) := ∏ j, M j (v j)

omit [DecidableEq I] in
theorem row_word_expansion (M : Matrix J I ℂ) (x : I → ℂ) :
    (∏ j, (M *ᵥ x) j) = ∑ w : J → I, rowMonomial M w * ∏ j, x (w j) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

omit [DecidableEq I] in
theorem intensity_word_expansion (M : Matrix J I ℂ) (x : I → ℂ) :
    ((complexGaussian x * ∏ j, ‖(M *ᵥ x) j‖^2 : ℝ) : ℂ) =
      ∑ w : J → I, ∑ v : J → I, (star (rowMonomial M v) * rowMonomial M w) *
        gaussianWord v w x := by
  have h : ((∏ j, ‖(M *ᵥ x) j‖^2 : ℝ) : ℂ) =
      star (∏ j, (M *ᵥ x) j) * ∏ j, (M *ᵥ x) j := by
    rw [Complex.ofReal_prod,star_prod,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by
      rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul,h,row_word_expansion,star_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [gaussianWord,star_mul,star_prod]
  ring

omit [DecidableEq I] in
theorem wick_permutation_sum (M : Matrix J I ℂ) (g : Perm J) :
    (∑ w : J → I, star (rowMonomial M (w ∘ g)) * rowMonomial M w) =
      ∏ j, (M * Mᴴ) (g j) j := by
  let e := Equiv.arrowCongr g.symm (Equiv.refl I)
  have he (w : J → I) : e w = w ∘ g := rfl
  simp_rw [Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Fintype.prod_sum,← e.sum_comp (fun w : J → I =>
    ∏ j, M (g j) (w j) * star (M j (w j)))]
  apply sum_congr rfl
  intro w _
  rw [prod_mul_distrib,he,rowMonomial,rowMonomial,star_prod,mul_comm,
    ← Equiv.prod_comp g (fun j => M j (w j))]
  rfl

theorem wick_integral (M : Matrix J I ℂ) :
    ((∫ x : I → ℂ, complexGaussian x * ∏ j, ‖(M *ᵥ x) j‖^2 : ℝ) : ℂ) =
      (M * Mᴴ).permanent := by
  let F := fun (w v : J → I) (x : I → ℂ) =>
    (star (rowMonomial M v) * rowMonomial M w) * gaussianWord v w x
  have hi (w v : J → I) : Integrable (F w v) :=
    (gaussian_word_integrable v w).const_mul _
  rw [← integral_complex_ofReal]
  simp_rw [intensity_word_expansion]
  rw [integral_finsetSum univ (f := fun w x => ∑ v, F w v x)
    (fun w _ => integrable_finsetSum _ fun v _ => hi w v)]
  have hv (w : J → I) :
      (∫ x, ∑ v, F w v x) =
        ∑ g : Perm J, star (rowMonomial M (w ∘ g)) * rowMonomial M w := by
    rw [integral_finsetSum univ (f := F w) (fun v _ => hi w v)]
    simp_rw [F,integral_const_mul,gaussian_word_integral,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  simp_rw [hv]
  rw [sum_comm,Matrix.permanent]
  exact sum_congr rfl fun g _ => wick_permutation_sum M g

def intensityMoment (f : J → I) (H : Matrix I I ℂ) :=
  ∫ x : I → ℂ, complexGaussian x * ∏ j, intensity H x (f j)

theorem wick_moment (f : J → I) {H : Matrix I I ℂ} (hh : H.PosSemidef) :
    (intensityMoment f H : ℂ) = (copyMatrix f H).permanent := by
  let M := (root H).submatrix f id
  have he : M * Mᴴ = copyMatrix f H := by
    ext i j
    change (M * Mᴴ) i j = H (f i) (f j)
    calc
      _ = (root H * (root H)ᴴ) (f i) (f j) := by
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,M,Matrix.submatrix_apply,id_eq]
      _ = _ := by rw [root_star hh,root_sq hh]
  rw [← he,← wick_integral]
  rfl

theorem gaussian_repetition (f : J → I) {u : Matrix I I ℂ} {A : Matrix I I ℝ}
    (hc : (covariance u A).PosSemidef) :
    intensityMoment f (covariance u A) = repeatedMoment u f A :=
  congrArg Complex.re (wick_moment f hc)

end QuantumImmanantPetz
