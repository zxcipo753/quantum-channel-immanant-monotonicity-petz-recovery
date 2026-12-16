module

public import QuantumImmanantPetz.BinaryGrams

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

theorem midpoint_product {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (a : ℝ) :
    qOverlap (1/2) A B ^ 2 ≤ qOverlap a A B * qOverlap a B A := by
  rw [qOverlap_flip a B A,qOverlap_spectral ha hb,qOverlap_spectral ha hb,
    qOverlap_spectral ha hb]
  have pos (b : ℝ) (i j : X) := mul_nonneg
    (ker_nonneg b (level_nonneg ha i) (level_nonneg hb j))
    (Complex.normSq_nonneg (((basis ha)ᴴ * basis hb) i j))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => sum_nonneg fun j _ => pos a i j)
    (fun i _ => sum_nonneg fun j _ => pos (1-a) i j) ?_
  intro i _
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => pos a i j)
    (fun j _ => pos (1-a) i j) ?_
  intro j _
  have e (b : ℝ) : ker b (levels ha i) (levels hb j) * ker (1-b) (levels ha i) (levels hb j) =
      levels ha i * levels hb j := by
    rw [ker_flip,ker_pair b (level_nonneg ha i) (level_nonneg hb j)]
  have e' := e (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at e'
  rw [mul_pow, sq, e',← e a]
  exact le_of_eq (by ring)

theorem binary_quarter_estimate {m k D c : ℝ} (hm : 0 ≤ m) (_hk : 0 ≤ k) (hc : 0 ≤ c)
    (h₁ : m^2 ≤ D) (h₂ : m*k^2 ≤ D) :
    let d := 2*c*Real.sqrt m
    5*d + 2*Real.sqrt (d*k) ≤ (10*c+2*Real.sqrt (2*c))*D^(1/4:ℝ) := by
  intro d
  have hD := (sq_nonneg m).trans h₁
  have er : Real.sqrt (Real.sqrt D) = D^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hD]
    norm_num
  have u : d ≤ 2*c*D^(1/4:ℝ) := by
    rw [← er]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le h₁)) (by positivity)
  have v : Real.sqrt (d*k) ≤ Real.sqrt (2*c)*D^(1/4:ℝ) := by
    have h : Real.sqrt m*k ≤ Real.sqrt D := by
      apply Real.le_sqrt_of_sq_le
      rwa [mul_pow, Real.sq_sqrt hm]
    rw [← er,← Real.sqrt_mul (by positivity)]
    have hv' : d * k ≤ 2 * c * Real.sqrt D := by
      unfold d
      nlinarith only [hc, h]
    exact Real.sqrt_le_sqrt hv'
  calc 5 * d + 2 * Real.sqrt (d * k)
      ≤ 5 * (2 * c * D ^ (1 / 4 : ℝ)) + 2 * (Real.sqrt (2 * c) * D ^ (1 / 4 : ℝ)) := by
        linarith only [u, v]
    _ = (10 * c + 2 * Real.sqrt (2 * c)) * D ^ (1 / 4 : ℝ) := by ring

theorem binary_recovery {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {ρ : Fin 2 → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (x : X) (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ R : BinarySpace X Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
        (10*transferConst a+2*Real.sqrt (2*transferConst a)) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/4:ℝ) := by
  let A := quantumArray a ρ
  let B := quantumArray a (outputs V ρ)
  let D := B.permanent-A.permanent
  let m := min (B 0 1-A 0 1) (B 1 0-A 1 0)
  let k := qOverlap (1/2) (push V (ρ 0)) (push V (ρ 1))
  have ha (i j : Fin 2) : 0 ≤ A i j := qOverlap_nonneg (hr i) (hr j) a
  have hab (i j : Fin 2) : A i j ≤ B i j := quantum_dpi (hr i) (hr j) hv h
  have da (i : Fin 2) : A i i = 1 := by
    change qOverlap a (ρ i) (ρ i) = 1
    rw [qOverlap_self (hr i), ht, Complex.one_re]
  have db (i : Fin 2) : B i i = 1 := by
    change qOverlap a (push V (ρ i)) (push V (ρ i)) = 1
    rw [qOverlap_self (push_psd V (hr i)),push_trace hv,ht,Complex.one_re]
  have hm : 0 ≤ m := le_min (sub_nonneg.mpr (hab 0 1)) (sub_nonneg.mpr (hab 1 0))
  have h₀ := push_psd V (hr 0)
  have h₁ := push_psd V (hr 1)
  have hk : 0 ≤ k := qOverlap_nonneg h₀ h₁ _
  have htop : B 0 1 ≤ 1 := qOverlap_le_one h₀ h₁ ((push_trace hv _).trans (ht 0))
    ((push_trace hv _).trans (ht 1)) h
  have hrev := (ha 1 0).trans (hab 1 0)
  have hprod : m * B 1 0 ≤ D :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hrev).trans
      ((gap_times_reverse ha hab 0 1).trans (pair_le_loss ha hab da db (by decide : (0:Fin 2) ≠ 1)))
  have hsq : m^2 ≤ D := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (sub_le_self _ (ha 1 0))) hm).trans hprod
  have hmid : k^2 ≤ B 1 0 := (midpoint_product h₀ h₁ a).trans
    ((mul_le_mul_of_nonneg_right htop hrev).trans_eq (one_mul _))
  obtain ⟨R,hR,he⟩ := binary_decode x hr ht hv h
  exact ⟨R,hR,fun i => (he i).trans (binary_quarter_estimate hm hk (transferConst_nonneg a)
    hsq ((mul_le_mul_of_nonneg_left hmid hm).trans hprod))⟩

end QuantumImmanantPetz
