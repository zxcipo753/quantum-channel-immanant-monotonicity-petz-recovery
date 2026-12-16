module

public import QuantumImmanantPetz.MixedTrace
public import QuantumImmanantPetz.OrbitCorners

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Factoring each consecutive square-root product independently
bounds an entire permutation by a product of trace norms. The second
factor of the Hilbert--Schmidt inequality is just reindexed. -/

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {ρ : I → Matrix X X ℂ}

theorem split_trace_cost (M : Matrix X X ℂ) :
    ∃ A B : Matrix X X ℂ, A*Bᴴ = M ∧ hs A ≤ traceSize M ∧ hs B = traceSize M := by
  obtain ⟨D,hD,he,_⟩ := polar_test M
  let L := root (Mᴴ*M)
  have hl : L.PosSemidef := root_psd (Matrix.posSemidef_conjTranspose_mul_self M)
  have e : hs (root L) = traceSize M := (hs_root_eq hl).trans (trace_formula M).symm
  refine ⟨D*root L,root L,?_,(hs_contract hD _).trans_eq e,e⟩
  rw [root_star hl,Matrix.mul_assoc,root_sq hl]
  exact he

def permutedTensor (A : I → Matrix X X ℂ) (g : Perm I) : Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x (g i)) (y i)

omit [DecidableEq X] in
theorem tensor_hs (A : I → Matrix X X ℂ) (g : Perm I) :
    hs (permutedTensor A g) = ∏ i, hs (A i) := by
  rw [hs_sum]
  simp_rw [hs_sum]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  let e := Equiv.arrowCongr g.symm (Equiv.refl X)
  rw [Fintype.prod_sum,← e.sum_comp
    (fun x => ∏ i, Complex.normSq (A i (x i) (y i)))]
  refine sum_congr rfl fun x _ => ?_
  rw [permutedTensor,Matrix.of_apply,map_prod]
  rfl

omit [DecidableEq X] in
theorem tensor_contract (A B : I → Matrix X X ℂ) (g : Perm I) :
    ((permutedTensor B g)ᴴ * permutedTensor A 1).trace =
      ∑ x : I → X, ∏ i, (A i * (B i)ᴴ) (x i) (x (g i)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [permutedTensor,permutedTensor,Matrix.of_apply,Matrix.of_apply,star_prod,
    prod_mul_distrib,mul_comm]
  rfl

theorem trace_contraction_bound (M : I → Matrix X X ℂ) (g : Perm I) :
    (∑ x : I → X, ∏ i, M i (x i) (x (g i))).re ≤ ∏ i, traceSize (M i) := by
  choose A B hab ha hb using fun i => split_trace_cost (M i)
  have z := hs_pair (permutedTensor B g) (permutedTensor A 1)
  rw [tensor_contract,tensor_hs,tensor_hs] at z
  simp_rw [hab,hb] at z
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => traceSize_nonneg _)
  rw [sq (∏ i, traceSize (M i))]
  exact z.trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => hs_nonneg _) (fun i _ => ha i))
    (prod_nonneg fun _ _ => traceSize_nonneg _))

theorem mixed_upper (hr : ∀ i, (ρ i).PosSemidef) :
    (∑ g, mixedTerm ρ g).re ≤ (fidelityArray ρ).permanent := by
  rw [Complex.re_sum,permanent_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mixed_factors hr]
  exact trace_contraction_bound (fun i => root (ρ i)*root (ρ (g i))) g

theorem mixed_sandwich (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    let K := Matrix.of fun i j => Real.sqrt (qOverlap (1/2) (ρ i) (ρ j))
    1 ≤ (∑ g, mixedTerm ρ g).re ∧
      (∑ g, mixedTerm ρ g).re ≤ (fidelityArray ρ).permanent ∧
      (fidelityArray ρ).permanent ≤ K.permanent ∧ K.permanent ≤ (Fintype.card I).factorial := by
  intro K
  have hd (i : I) : K i i = 1 := by
    unfold K
    rw [Matrix.of_apply,qOverlap_self (hr i),ht,Complex.one_re,Real.sqrt_one]
  have hu (i j : I) : K i j ≤ 1 :=
    (Real.sqrt_le_sqrt (qOverlap_le_one (hr i) (hr j) (ht i) (ht j)
      (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1))).trans_eq Real.sqrt_one
  exact ⟨mixed_lower hr ht,mixed_upper hr,
    permanent_mono (fun _ _ => traceSize_nonneg _)
      (fun i j => Real.le_sqrt_of_sq_le (fidelity_affinity (hr i) (hr j) (ht i) (ht j))),
    (permanent_bounds (fun i j => show 0 ≤ K i j from Real.sqrt_nonneg _) hd hu).2⟩

end QuantumImmanantPetz
