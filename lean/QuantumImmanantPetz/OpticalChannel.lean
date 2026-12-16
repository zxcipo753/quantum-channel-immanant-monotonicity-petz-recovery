module

public import QuantumImmanantPetz.PureChannel
public import QuantumImmanantPetz.SevenPhotons

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! The Schur factor has modulus at most one on every edge.
In the seven-vector example the lost factor is a conjugate copy
of the surviving qubit. -/

variable {I E : Type} [Fintype E] {w : I → E → ℂ}

theorem environment_bound (hw : ∀ i, environmentPair w i i = 1) (i j : I) :
    ‖environmentPair w i j‖ ≤ 1 := by
  have h (k : I) : (∑ e, ‖w k e‖^2) = 1 := by
    have he := congrArg Complex.re (hw k)
    simpa only [environmentPair,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.one_re] using he
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun e => ‖w i e‖) (fun e => ‖w j e‖)
  rw [h,h,mul_one] at hh
  unfold environmentPair
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul,norm_star]
  exact le_of_sq_le_sq (by rw [one_pow]; exact hh) zero_le_one

variable [Fintype I] [DecidableEq I]

theorem nonnegative_permutations {A B : Matrix I I ℂ}
    (hw : ∀ i, environmentPair w i i = 1)
    (he : ∀ i j, A i j = environmentPair w i j * B i j)
    (hb : ∀ g : Perm I, 0 ≤ term B g) : A.permanent.re ≤ B.permanent.re := by
  rw [permanent_sum,permanent_sum,Complex.re_sum,Complex.re_sum]
  refine sum_le_sum fun g _ => (Complex.re_le_norm _).trans ?_
  have h : term A g = (∏ i, environmentPair w i (g i)) * term B g := by
    unfold term
    simp_rw [he,prod_mul_distrib]
  rw [h,norm_mul,norm_prod,(Complex.re_eq_norm.mpr (hb g))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => environment_bound hw i (g i)))

theorem pure_port_growth {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {P : I → Matrix X Unit ℂ} {Q : I → Matrix Y Unit ℂ}
    {V : E → Matrix Y X ℂ} (hv : TP V) (hp : ∀ i, (P i)ᴴ * P i = 1)
    (hq : ∀ i, (Q i)ᴴ * Q i = 1) (he : ∀ i, push V (projectColumn (P i)) = projectColumn (Q i))
    (hb : ∀ g : Perm I, 0 ≤ term (pureGram Q) g) (u : I → ℂ) :
    (port u (pureGram P)).re ≤ (port u (pureGram Q)).re := by
  obtain ⟨w,hw,h⟩ := factor_gram hv hp hq he
  rw [bunching,bunching,← Complex.ofReal_prod,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (nonnegative_permutations hw h hb)
    (prod_nonneg fun _ _ => Complex.normSq_nonneg _)

def asColumn {X : Type} (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun x _ => v x

theorem seven_normal {z : ℂ} (hz : IsPrimitiveRoot z 5) (i : Fin 7) :
    innerArray (sevenVector z) (sevenVector z) i i = 1 := by
  have h : rawSeven z i i = if i.val < 2 then (1:ℂ) else 2 := by
    have he : (starRingEnd ℂ) z * z = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        hz.norm'_eq_one (by decide),one_pow,Complex.ofReal_one]
    rw [rawSeven,Matrix.of_apply,← fifth_conjugate hz]
    fin_cases i <;> norm_num [firstSeven,directSeven,star_pow,← mul_pow,he]
  rw [seven_gram hz,scaleGram,Matrix.of_apply,h,sevenScale]
  split
  · norm_num
  · have hh : ((Real.sqrt 2 : ℝ):ℂ)⁻¹ * ((Real.sqrt 2 : ℝ):ℂ)⁻¹ = 1/2 := by
      rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
      norm_num
    linear_combination 2*hh

theorem discard_copy {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    let v := sevenVector z
    (∀ i, innerArray v v i i = 1) ∧
    (∀ i, innerArray (doubleVector v) (doubleVector v) i i = 1) ∧
    ∃ V : Fin 2 ⊕ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ, TP V ∧
      ∀ i, push V (projectColumn (asColumn (doubleVector v i))) =
        projectColumn (asColumn (v i)) := by
  intro v
  have h : ∀ i, innerArray v v i i = 1 := seven_normal hz
  refine ⟨h,fun i => by rw [double_gram,h,mul_one],?_⟩
  let w := fun i j => star (v i j)
  have hw (i j : Fin 7) : environmentPair w i j = innerArray v v j i := by
    unfold environmentPair innerArray w
    rw [Matrix.of_apply]
    exact sum_congr rfl fun _ _ => by rw [star_star,mul_comm]
  apply channel_of_gram (w := w) 0 (fun i => (hw i i).trans (h i))
  intro i j
  change innerArray (doubleVector v) (doubleVector v) i j = environmentPair w i j * innerArray v v i j
  rw [double_gram,hw,mul_comm]

end QuantumImmanantPetz
