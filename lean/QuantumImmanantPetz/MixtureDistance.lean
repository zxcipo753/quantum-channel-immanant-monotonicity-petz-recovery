module

public import QuantumImmanantPetz.PetzComparison

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I J X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] [Fintype E]

omit [DecidableEq I] [DecidableEq Y] [DecidableEq J] [Fintype J] in
theorem columns_sum (P : Matrix J (I × Y) ℂ) :
    ∑ i, cols P i * (cols P i)ᴴ = P*Pᴴ := by
  ext j k
  rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => rfl

omit [DecidableEq I] [DecidableEq Y] [DecidableEq J] [DecidableEq X] [Fintype X] in
theorem columns_push (P : Matrix J (I × Y) ℂ) (D : E → Matrix X J ℂ)
    (p : I → ℝ) (ρ : I → Matrix X X ℂ)
    (h : ∀ i, push D (cols P i * (cols P i)ᴴ) = (p i : ℂ) • ρ i) :
    push D (P*Pᴴ) = mix p ρ := by
  rw [← columns_sum,mix]
  simp_rw [← h]
  simp only [push,Matrix.mul_sum,Matrix.sum_mul]
  rw [sum_comm]

theorem root_distance {A B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    hs (root A-root B) = A.trace.re+B.trace.re-2*qOverlap (1/2) A B := by
  have e : qOverlap (1/2) A B = (root A * root B).trace.re := by
    have r : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
    rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num,root,root,r]
  rw [hs_difference,hs,hs,root_star ha,root_star hb,root_sq ha,root_sq hb,e]

theorem root_distance_dpi {A B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {D : E → Matrix X J ℂ} (hd : TP D) :
    hs (root (push D A)-root (push D B)) ≤ hs (root A-root B) := by
  rw [root_distance (push_psd D ha) (push_psd D hb),root_distance ha hb,
    push_trace hd,push_trace hd]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (quantum_dpi ha hb hd (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)) (by norm_num)) _

variable {V : E → Matrix Y X ℂ} {ρ : I → Matrix X X ℂ} {p : I → ℝ}

theorem mixture_channel (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (hp : ∀ i, 0 < p i) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    let d := hs (root (Wᴴ*W)-root (Lᴴ*L))
    let S := mix p ρ
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      hs (root (push R (push V S))-root S) ≤ d ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤ 4*d := by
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
  · change _ ≤ 4*hs (P-Q)
    rw [← hs_cols,mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact unweight_test hD (cols P i) (cols Q i) (A := push R (push V (ρ i)))
      (by rw [push_trace hR,push_trace hv,ht]) (ht i) (hp i) (hpt i) (hq i)

end QuantumImmanantPetz
