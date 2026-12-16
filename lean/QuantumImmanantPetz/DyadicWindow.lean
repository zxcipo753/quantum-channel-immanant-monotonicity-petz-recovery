module

public import QuantumImmanantPetz.WindowDecay

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open Filter Topology

theorem dyadic_sum {f : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (h₀ : f 0 ≤ s)
    (h : ∀ n : ℕ, f (n+1) - f n ≤ dyadicRatio^(n+1)*s) (n : ℕ) :
    f n ≤ s/(1-dyadicRatio) := by
  obtain ⟨hr,hl⟩ := dyadic_bounds
  have he (k : ℕ) : f k * (1-dyadicRatio) ≤ (1-dyadicRatio^(k+1))*s := by
    induction k with
    | zero => simpa only [Nat.zero_add,pow_one,mul_comm s] using
        mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hl.le)
    | succ k ih =>
      rw [pow_succ dyadicRatio (k+1)]
      linarith only [ih,mul_le_mul_of_nonneg_right (h k) (sub_nonneg.mpr hl.le)]
  rw [le_div_iff₀ (sub_pos.mpr hl)]
  exact (he n).trans (by linarith only [mul_nonneg (pow_pos hr (n+1)).le hs])

variable {J : Type} [Fintype J] [DecidableEq J] {L H : Matrix J J ℂ}

theorem dyadic_windows (hl : L.PosSemidef) (hh : H.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ P, Window P L H η →
      η*((compressBy P L).trace.re+(compressBy P H).trace.re) ≤ η^(1/8:ℝ)*s) :
    L.trace.re ≤ s/(1-dyadicRatio) := by
  let η := fun n : ℕ => ((1:ℝ)/2)^n
  choose P hp using fun n => window_exists hl hh (η n)
  let f := fun n => windowValue (P n) L H (η n)
  have he (n : ℕ) : η n*((compressBy (P n) L).trace.re+(compressBy (P n) H).trace.re) ≤
      dyadicRatio^n*s := by
    have h₁ : 0 < η n := by unfold η; positivity
    have h₂ : η n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : dyadicRatio^n = (η n)^(1/8:ℝ) := by
      unfold dyadicRatio η
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (1:ℝ)/2),
        ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1:ℝ)/2),mul_comm]
    rw [e]
    exact h _ h₁ h₂ _ (hp n)
  have h₀ : f 0 ≤ s := by
    have e := he 0
    rw [show η 0 = 1 from pow_zero _,one_mul,pow_zero,one_mul] at e
    unfold f
    rw [window_formula (hp 0).toOrthoCut,show η 0 = 1 from pow_zero _]
    linarith only [e,psd_trace_re ((hp 0).toOrthoCut.compress hh)]
  have hn (n : ℕ) : f (n+1)-f n ≤ dyadicRatio^(n+1)*s := by
    have e := (hp n).maximum (hp (n+1)).toOrthoCut
    rw [window_formula (hp (n+1)).toOrthoCut] at e
    have hη : η n = 2*η (n+1) := by unfold η; rw [pow_succ]; ring
    have h₁ := psd_trace_re ((hp (n+1)).toOrthoCut.compress hl)
    have h₂ : 0 ≤ η (n+1) := by unfold η; positivity
    change windowValue (P (n+1)) _ _ _ - f n ≤ _
    rw [window_formula (hp (n+1)).toOrthoCut]
    change _ - η n * _ ≤ f n at e
    conv at e => lhs; rhs; lhs; rw [hη]
    linarith only [e,he (n+1),mul_nonneg h₂ h₁]
  have lim : Tendsto (fun n => s/(1-dyadicRatio)+η n*H.trace.re)
      atTop (𝓝 (s/(1-dyadicRatio))) := by
    have hη : Tendsto η atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul,add_zero] using
      (hη.mul_const H.trace.re).const_add (s/(1-dyadicRatio))
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n =>
    (hp n).lower.trans (add_le_add_left (dyadic_sum hs h₀ hn n) _)

end QuantumImmanantPetz
