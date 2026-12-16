module

public import QuantumImmanantPetz.AffinityComparison

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The price of adding the reference state to the experiment. -/

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    {ρ : I → Matrix X X ℂ} {p : I → ℝ} {a : ℝ}

def referenceLoss (p : I → ℝ) (V : E → Matrix Y X ℂ) (ρ : I → Matrix X X ℂ)
    (a : ℝ) := transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
      Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i)))

def referenceKappa (d p : ℝ) := min 1 (Real.sqrt (2*d) * (1+(Real.sqrt p)⁻¹))

omit [DecidableEq X] in
theorem hs_sqrt_scale (M : Matrix X X ℂ) {p : ℝ} (hp : 0 ≤ p) :
    hs ((Real.sqrt p : ℂ) • M) = p * hs M := by
  rw [hs,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hp,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem mixture_root_channel (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (hv : TP V) (hp : ∀ i, 0 < p i) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    let d := hs (root (Wᴴ*W)-root (Lᴴ*L))
    let S := mix p ρ
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      hs (root (push R (push V S))-root S) ≤ d ∧
      ∀ i, p i * hs (root (push R (push V (ρ i))) - root (ρ i)) ≤ 2*d := by
  intro W L d S
  let P := root (Wᴴ*W)
  let Q := root (Lᴴ*L)
  obtain ⟨T,hT,he⟩ := align_to_root j W
  have hw := Matrix.posSemidef_conjTranspose_mul_self W
  have hl := Matrix.posSemidef_conjTranspose_mul_self L
  have eq : Lᴴ*L = Qᴴ*Q := by unfold Q; rw [root_star hl,root_sq hl]
  obtain ⟨D,hD,hf⟩ := align_cols x Q L eq
  let R := composeChannel D T
  have hR : TP R := compose_tp hD hT
  have hq (i : I) : push D (cols Q i * (cols Q i)ᴴ) = (p i : ℂ) • ρ i :=
    (hf i).trans (weighted_input hr hv (fun k => (hp k).le) i)
  have hpt (i : I) : push D (cols P i * (cols P i)ᴴ) = (p i : ℂ) • push R (push V (ρ i)) := by
    have e : push T (cols W i * (cols W i)ᴴ) = cols P i * (cols P i)ᴴ := he i
    unfold R
    rw [← e,show cols W i * (cols W i)ᴴ = (p i : ℂ) • push V (ρ i) from
      weighted_output V hr (fun k => (hp k).le) i,push_smul,push_smul,push_compose]
  refine ⟨R,hR,?_,?_⟩
  · have e₁ := columns_push Q D p ρ hq
    have e₂ := columns_push P D p (outputs R (outputs V ρ)) hpt
    unfold Q at e₁
    unfold P at e₂
    rw [root_star hl,root_sq hl] at e₁
    rw [root_star hw,root_sq hw,← mix_push,← mix_push] at e₂
    have e := root_distance_dpi hw hl hD
    rw [e₂,e₁] at e
    exact e
  · intro i
    have e := (root_distance_dpi (Matrix.posSemidef_self_mul_conjTranspose (cols P i))
      (Matrix.posSemidef_self_mul_conjTranspose (cols Q i)) hD).trans
      (purification_root_bound (cols P i) (cols Q i))
    rw [hpt,hq,root_scalar (push_psd R (push_psd V (hr i))) (hp i).le,
      root_scalar (hr i) (hp i).le,← smul_sub,hs_sqrt_scale _ (hp i).le] at e
    apply e.trans
    change _ ≤ 2 * hs (P-Q)
    rw [← hs_cols]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun k => hs (cols P k-cols Q k)) (fun k _ => hs_nonneg _) (mem_univ i)) (by norm_num)

theorem affinity_form {A B : Matrix X X ℂ} (ha : A.PosSemidef) :
    qOverlap (1/2) A B = ((root A)ᴴ * root B).trace.re := by
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num,root_star ha,root,root,e]

theorem affinity_variation {A B C D : Matrix X X ℂ} (ha : A.PosSemidef) (hc : C.PosSemidef)
    (hd : D.PosSemidef) (ht : A.trace = 1) (hu : D.trace = 1) :
    qOverlap (1/2) C D - qOverlap (1/2) A B ≤
      Real.sqrt (hs (root C-root A)) + Real.sqrt (hs (root D-root B)) := by
  have k : ((root C-root A)ᴴ * root D).trace.re ≤ Real.sqrt (hs (root C-root A)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [hs_root_eq hd,hu,Complex.one_re,mul_one] using hs_pair (root C-root A) (root D)
  have l : ((root A)ᴴ * (root D-root B)).trace.re ≤ Real.sqrt (hs (root D-root B)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [hs_root_eq ha,ht,Complex.one_re,one_mul] using hs_pair (root A) (root D-root B)
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] at k
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at l
  rw [affinity_form hc,affinity_form ha]
  linarith only [k,l]

theorem reference_affinity (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (i : I) :
    gain (1/2) V (ρ i) (mix p ρ) ≤ referenceKappa (referenceLoss p V ρ a) (p i) := by
  let S := mix p ρ
  let W := weigh p (blockW V ρ)
  let L := weigh p (blockL V ρ)
  let d := hs (root (Wᴴ*W)-root (Lᴴ*L))
  let d₀ := referenceLoss p V ρ a
  have hs₀ : S.PosSemidef := mix_psd hp hr
  have ht₀ : S.trace = 1 := mixture_trace ht hw
  obtain ⟨Z,hz,he⟩ := powers_stormer (Matrix.posSemidef_conjTranspose_mul_self W)
    (Matrix.posSemidef_conjTranspose_mul_self L)
  have hle : d ≤ d₀ := he.trans (weighted_gram_test hr ht hv h hp hz)
  have hd : 0 ≤ d := hs_nonneg _
  have hi : 0 < p i := hp i
  obtain ⟨R,hR,hm,hi'⟩ := mixture_root_channel x j hr hv hp
  have hu := push_psd V (hr i)
  have hv' := push_psd V hs₀
  have hr' : (push R (push V S)).trace = 1 := by rw [push_trace hR,push_trace hv,ht₀]
  apply le_min
  · have k := hs_nonneg (root (push V (ρ i)) - root (push V S))
    rw [root_distance hu hv',push_trace hv,push_trace hv,ht,ht₀,Complex.one_re] at k
    change qOverlap (1/2) (push V (ρ i)) (push V S) - qOverlap (1/2) (ρ i) S ≤ 1
    linarith only [k,qOverlap_nonneg (hr i) hs₀ (1/2)]
  · change qOverlap (1/2) (push V (ρ i)) (push V S) - qOverlap (1/2) (ρ i) S ≤
        Real.sqrt (2*d₀) * (1+(Real.sqrt (p i))⁻¹)
    apply (sub_le_sub_right (quantum_dpi hu hv' hR
      (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)) _).trans
    apply (affinity_variation (B := S) (hr i) (push_psd R hu) (push_psd R hv') (ht i) hr').trans
    rw [mul_add,mul_one,add_comm (Real.sqrt (2*d₀))]
    refine add_le_add ?_ (Real.sqrt_le_sqrt (hm.trans (by change d ≤ 2*d₀; linarith only [hd,hle])))
    rw [← div_eq_mul_inv,← Real.sqrt_div (by linarith only [hd,hle])]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hi,mul_comm]
    exact (hi' i).trans (mul_le_mul_of_nonneg_left hle (by norm_num))

end QuantumImmanantPetz
