module

public import QuantumImmanantPetz.BlockTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem transferConst_nonneg (a : ℝ) : 0 ≤ transferConst a :=
  div_nonneg (Real.sqrt_nonneg _) (mellin_pos (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)).le

theorem gain_self (V : E → Matrix Y X ℂ) (hv : TP V) (a : ℝ) {A : Matrix X X ℂ}
    (ha : A.PosSemidef) : gain a V A A = 0 := by
  rw [gain, qOverlap_self (push_psd V ha), qOverlap_self ha, push_trace hv, sub_self]

theorem weighted_gram_test (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    {p : I → ℝ} (hp : ∀ i, 0 < p i) {S : Matrix (I × Y) (I × Y) ℂ}
    (hS : contractive S) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    ((Wᴴ*W-Lᴴ*L)*S).trace.re ≤
      transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i))) := by
  intro W L
  let f := fun i k => Real.sqrt (p i * p k) *
    Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i)))
  have hsum (i : I) : (∑ k ∈ univ.erase i, f i k) = ∑ k, f i k := by
    rw [← add_sum_erase univ (f i) (mem_univ i)]
    have hz : f i i = 0 := by
      simp only [f, gain_self V hv a (hr i), min_self, Real.sqrt_zero, mul_zero]
    rw [hz, zero_add]
  change _ ≤ transferConst a * ∑ i, ∑ k ∈ univ.erase i, f i k
  simp_rw [hsum]
  rw [part_trace, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hm := both_directions (hr i) (hr k) (ht i) (ht k) hv h (part_contractive hS k i)
  have hk := part_residue V hr p i k
  change part (Wᴴ*W-Lᴴ*L) i k = _ at hk
  rw [hk, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  unfold f
  rw [Real.sqrt_mul (hp i).le, mul_left_comm (transferConst a)]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem weighted_recovery (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    {p : I → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤
      4 * transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i))) := by
  let W := weigh p (blockW V ρ)
  let L := weigh p (blockL V ρ)
  obtain ⟨R, hR, he⟩ := common_channel x j hr ht hv hp
  obtain ⟨S, hS, hd⟩ := powers_stormer (Matrix.posSemidef_conjTranspose_mul_self W)
    (Matrix.posSemidef_conjTranspose_mul_self L)
  refine ⟨R, hR, he.trans ?_⟩
  rw [mul_assoc 4]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply hd.trans
  exact weighted_gram_test hr ht hv h hp hS

end QuantumImmanantPetz
