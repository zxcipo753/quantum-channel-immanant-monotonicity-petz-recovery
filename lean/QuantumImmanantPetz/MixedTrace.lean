module

public import QuantumImmanantPetz.BosonLower
public import QuantumImmanantPetz.AffinityComparison

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Independent mixed-state injection. Expand in the columns of
any common purification, before summing over the unobserved columns.
Each permutation contracts successive internal indices. -/

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {ρ : I → Matrix X X ℂ}

def photonColumns (ρ : I → Matrix X X ℂ) (x : I → X) := fun i y => root (ρ i) y (x i)

def mixedPort (u : I → ℂ) (ρ : I → Matrix X X ℂ) : ℂ :=
  ∑ x, port u (innerArray (photonColumns ρ x) (photonColumns ρ x))

def mixedTerm (ρ : I → Matrix X X ℂ) (g : Perm I) :=
  ∑ w : I → X, ∏ i, ρ i (w (g⁻¹ i)) (w i)

def independentInput (ρ : I → Matrix X X ℂ) : Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y => ∏ i, ρ i (x i) (y i)

def modePermutation (g : Perm I) : Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y => if wordMove g x = y then 1 else 0

theorem mode_trace (ρ : I → Matrix X X ℂ) (g : Perm I) :
    (modePermutation g * independentInput ρ).trace = mixedTerm ρ g := by
  rw [Matrix.trace,mixedTerm]
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  simp only [modePermutation,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]
  rfl

omit [DecidableEq X] in
theorem mixed_identity (ρ : I → Matrix X X ℂ) : mixedTerm ρ 1 = ∏ i, (ρ i).trace := by
  exact (Fintype.prod_sum (fun i x => ρ i x x)).symm

theorem column_marginal (hr : ∀ i, (ρ i).PosSemidef) (g : Perm I) :
    (∑ x : I → X, term (innerArray (photonColumns ρ x) (photonColumns ρ x)) g) =
      mixedTerm ρ g := by
  simp_rw [← tensor_coefficient]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have h (i : I) : ρ i (w (g⁻¹ i)) (w i) =
      ∑ y, root (ρ i) (w (g⁻¹ i)) y * star (root (ρ i) (w i) y) := by
    have e : root (ρ i) * (root (ρ i))ᴴ = ρ i := by rw [root_star (hr i),root_sq (hr i)]
    exact (congrArg (fun M : Matrix X X ℂ => M (w (g⁻¹ i)) (w i)) e).symm
  simp_rw [h]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [word,word,star_prod,prod_mul_distrib,mul_comm]
  rfl

theorem mixed_port_law (hr : ∀ i, (ρ i).PosSemidef) (u : I → ℂ)
    (hu : ∀ i, Complex.normSq (u i) = 1 / Fintype.card I) :
    mixedPort u ρ = (∑ g, mixedTerm ρ g) / (Fintype.card I : ℂ) ^ Fintype.card I := by
  unfold mixedPort
  simp_rw [balanced_bunching u hu]
  rw [← sum_div]
  simp_rw [permanent_sum]
  rw [sum_comm]
  exact congrArg (· / ((Fintype.card I : ℂ) ^ Fintype.card I))
    (sum_congr rfl fun g _ => column_marginal hr g)

theorem mixed_lower (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    1 ≤ (∑ g, mixedTerm ρ g).re := by
  have hi : mixedTerm ρ 1 = 1 := by rw [mixed_identity]; exact prod_eq_one fun i _ => ht i
  have e : (1:ℝ) = (mixedTerm ρ 1).re := by rw [hi,Complex.one_re]
  rw [e]
  simp_rw [← column_marginal hr]
  rw [sum_comm (s := (univ : Finset (Perm I))),Complex.re_sum,Complex.re_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← permanent_sum]
  exact gram_permanent_lower _

theorem mixed_factors (hr : ∀ i, (ρ i).PosSemidef) (g : Perm I) :
    mixedTerm ρ g =
      ∑ x : I → X, ∏ i, (root (ρ i) * root (ρ (g i))) (x i) (x (g i)) := by
  rw [← column_marginal hr]
  refine sum_congr rfl fun x _ => prod_congr rfl fun i _ => ?_
  calc
    _ = ((root (ρ i))ᴴ * root (ρ (g i))) (x i) (x (g i)) := rfl
    _ = _ := by rw [root_star (hr i)]

end QuantumImmanantPetz
