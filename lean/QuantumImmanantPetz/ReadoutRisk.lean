module

public import QuantumImmanantPetz.CoordinateReadout

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! A posterior bound for coordinate measurements. The unnormalized
mean of the target states conditional on a symbol controls every
decoder through its Hilbert–Schmidt norm. -/

variable {I X E : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype E]
  {R : E → Matrix X X ℂ}

def posteriorSum (u : I → X → ℝ) (x : X) :=
  mix (fun i => u i x ^ 2) (fun i => ray (u i))

omit [DecidableEq X] in
theorem test_mixture (p : I → ℝ) (ρ : I → Matrix X X ℂ) (A : Matrix X X ℂ) :
    (mix p ρ * A).trace.re = ∑ i, p i * (ρ i * A).trace.re := by
  simp only [mix,Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul]

theorem average_test (u : I → X → ℝ) (R : E → Matrix X X ℂ) :
    ∑ i, (push R (push readout (ray (u i))) * ray (u i)).trace.re =
      ∑ x, (push R (readout x) * posteriorSum u x).trace.re := by
  simp_rw [readout_ray,diagonal_readout,mix_push,test_mixture]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.trace_mul_comm,posteriorSum,test_mixture]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm]
  rfl

theorem average_upper (u : I → X → ℝ) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hp : ∀ x, hs (posteriorSum u x) ≤ c x ^ 2) (hr : TP R) :
    ∑ i, (push R (push readout (ray (u i))) * ray (u i)).trace.re ≤ ∑ x, c x := by
  rw [average_test]
  refine sum_le_sum fun x _ => ?_
  have h := push_psd R (readout_state x).1
  have ht := density_purity h ((push_trace hr _).trans (readout_state x).2)
  have e := hs_pair (push R (readout x)) (posteriorSum u x)
  rw [h.isHermitian.eq] at e
  apply le_of_sq_le_sq _ (hc x)
  exact e.trans ((mul_le_of_le_one_left (hs_nonneg _) ht).trans (hp x))

theorem readout_lower [Nonempty I] (u : I → X → ℝ) (hu : ∀ i, ∑ x, u i x ^ 2 = 1)
    (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) (hp : ∀ x, hs (posteriorSum u x) ≤ c x ^ 2)
    (q : ℝ) (hq : ∑ x, c x = Fintype.card I * q) (hr : TP R) :
    ∃ i, 2*(1-q) ≤ traceSize (push R (push readout (ray (u i))) - ray (u i)) := by
  have h := average_upper u c hc hp hr
  rw [hq] at h
  have hl : ∃ i, (push R (push readout (ray (u i))) * ray (u i)).trace.re ≤ q := by
    by_contra! hh
    have hh' := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hh i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh'
    exact h.not_gt hh'
  obtain ⟨i,hi⟩ := hl
  have ht := ray_trace (hu i)
  refine ⟨i,le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) (by norm_num)) ?_⟩
  exact pure_readout_test (ray_psd _) (ray_idem (hu i)) ht
    (by rw [push_trace hr,push_trace readout_tp,ht])

end QuantumImmanantPetz
