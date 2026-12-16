module

public import QuantumImmanantPetz.GraphTheorem

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Equality for a prescribed reference. Append the mixture as a label
before aligning the block rows. On its output support the resulting
decoder is forced by the added block. -/


variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I]

def mix (p : I → ℝ) (ρ : I → Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ i, (p i : ℂ) • ρ i

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem mix_push (p : I → ℝ) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) :
    push V (mix p ρ) = mix p (outputs V ρ) := by
  unfold mix outputs push
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum]
  rw [sum_comm]

omit [Fintype X] [DecidableEq X] in
theorem mix_psd {p : I → ℝ} {ρ : I → Matrix X X ℂ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (ρ i).PosSemidef) : (mix p ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (hr i).smul (Complex.zero_le_real.mpr (hp i).le)

def invRoot (A : Matrix X X ℂ) : Matrix X X ℂ := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A

theorem inverse_root_law {A : Matrix X X ℂ} (ha : A.PosSemidef) :
    root A * invRoot A * root A = root A := by
  have h : invRoot A = spectrumMatrix (basis ha) (fun i => (Real.sqrt (levels ha i))⁻¹) :=
    ha.isHermitian.cfc_eq _
  rw [spectral_root ha, h, spectrum_mul_same ha, spectrum_mul_same ha]
  have e (r : ℝ) : r * r⁻¹ * r = r := by
    by_cases hz : r = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [mul_inv_cancel₀ hz, one_mul]
  simp only [e]

theorem invRoot_star {A : Matrix X X ℂ} (ha : A.PosSemidef) : (invRoot A)ᴴ = invRoot A := by
  have h : invRoot A = spectrumMatrix (basis ha) (fun i => (Real.sqrt (levels ha i))⁻¹) :=
    ha.isHermitian.cfc_eq _
  rw [h, spectrum_star]

theorem support_member {p : I → ℝ} {ρ : I → Matrix X X ℂ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (ρ i).PosSemidef) {J : Matrix X X ℂ} (h : J * mix p ρ = 0) (i : I) :
    J * root (ρ i) = 0 := by
  have he : (∑ k, (p k : ℂ) * (J * ρ k * Jᴴ).trace) = 0 := by
    have hz : (J * mix p ρ * Jᴴ).trace = 0 := by rw [h, Matrix.zero_mul, Matrix.trace_zero]
    simpa only [mix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] using hz
  have hn (k : I) : 0 ≤ (p k : ℂ) * (J * ρ k * Jᴴ).trace :=
    mul_nonneg (Complex.zero_le_real.mpr (hp k).le) ((hr k).mul_mul_conjTranspose_same J).trace_nonneg
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp he i (mem_univ i)
  have ht := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr (hp i).ne')
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_mul, root_star (hr i), ← Matrix.mul_assoc,
    Matrix.mul_assoc J, root_sq (hr i), ht]

theorem member_projection {p : I → ℝ} {ρ : I → Matrix X X ℂ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (ρ i).PosSemidef) (i : I) :
    root (mix p ρ) * invRoot (mix p ρ) * root (ρ i) = root (ρ i) := by
  let S := mix p ρ
  have hs := mix_psd hp hr
  have e : (root S * invRoot S - 1) * root S = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, inverse_root_law hs, sub_self]
  have h : (root S * invRoot S - 1) * S = 0 := by
    calc
      _ = (root S * invRoot S - 1) * (root S * root S) := by rw [root_sq hs]
      _ = 0 := by rw [← Matrix.mul_assoc, e, Matrix.zero_mul]
  have l := support_member hp hr h i
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at l
  exact l

def petz (V : E → Matrix Y X ℂ) (σ : Matrix X X ℂ) (B : Matrix Y Y ℂ) : Matrix X X ℂ :=
  root σ * pull V (invRoot (push V σ) * B * invRoot (push V σ)) * root σ

def petzKraus (V : E → Matrix Y X ℂ) (σ : Matrix X X ℂ) (e : E) : Matrix X Y ℂ :=
  root σ * (V e)ᴴ * invRoot (push V σ)

theorem petz_eq_push (V : E → Matrix Y X ℂ) {σ : Matrix X X ℂ} (h : σ.PosSemidef)
    (B : Matrix Y Y ℂ) : petz V σ B = push (petzKraus V σ) B := by
  unfold petz pull
  rw [Matrix.mul_sum, Matrix.sum_mul]
  conv_rhs => unfold push
  refine sum_congr rfl fun e _ => ?_
  simp only [petzKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    invRoot_star (push_psd V h), root_star h, Matrix.mul_assoc]

theorem aligned_petz {V : E → Matrix Y X ℂ} (hv : TP V)
    {A σ : Matrix X X ℂ} (ha : A.PosSemidef) (hs : σ.PosSemidef)
    (he : ∀ e, petzKraus V σ e * root (push V A) = root A * (V e)ᴴ) :
    petz V σ (push V A) = A := by
  let W := root (push V A)
  have h0 : W*Wᴴ = push V A := by
    unfold W
    rw [root_star (push_psd V ha), root_sq (push_psd V ha)]
  rw [petz_eq_push V hs, push, ← h0]
  have f (e : E) : petzKraus V σ e * (W*Wᴴ) * (petzKraus V σ e)ᴴ =
      root A * ((V e)ᴴ * V e) * root A := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (petzKraus V σ e * W), ← Matrix.conjTranspose_mul,
      show petzKraus V σ e * W = _ from he e, Matrix.conjTranspose_mul,
      root_star ha, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp_rw [f]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, show ∑ e, (V e)ᴴ * V e = 1 from hv,
    Matrix.mul_one, root_sq ha]

theorem prescribed_exact {V : E → Matrix Y X ℂ} (hv : TP V)
    {ρ : I → Matrix X X ℂ} (hr : ∀ i, (ρ i).PosSemidef)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : quantumArray a ρ = quantumArray a (outputs V ρ))
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (x : X) (i : I) :
    petz V (mix p ρ) (push V (ρ i)) = ρ i := by
  obtain ⟨R, ht, hR⟩ := quantum_decoder x hr hv ha he
  let τ : Option I → Matrix X X ℂ := fun k => Option.elim k (mix p ρ) ρ
  have htau (k : Option I) : (τ k).PosSemidef := by
    cases k with
    | none => exact mix_psd hp hr
    | some j => exact hr j
  have hτ (k : Option I) : push R (push V (τ k)) = τ k := by
    cases k with
    | some j => exact hR j
    | none =>
      change push R (push V (mix p ρ)) = mix p ρ
      have hfull : outputs R (outputs V ρ) = ρ := funext hR
      rw [mix_push, mix_push, hfull]
  have heq := quantum_converse htau hv ht hτ ha
  obtain ⟨D, hl, _, _⟩ := align_gram _ _ (block_gram htau hv ha heq)
  have hD (e : E) (k : Option I) :
      slice D e * root (push V (τ k)) = root (τ k) * (V e)ᴴ :=
    Matrix.ext fun u v => congrFun (congrFun hl (e,u)) (k,v)
  apply aligned_petz hv (hr i) (mix_psd hp hr)
  intro e
  have hnone : slice D e * root (push V (mix p ρ)) = root (mix p ρ) * (V e)ᴴ := hD e none
  have hs : root (push V (mix p ρ)) * invRoot (push V (mix p ρ)) * root (push V (ρ i)) =
      root (push V (ρ i)) := by
    rw [mix_push]
    exact member_projection hp (ρ := outputs V ρ) (fun k => push_psd V (hr k)) i
  rw [petzKraus, ← hnone, Matrix.mul_assoc (slice D e), Matrix.mul_assoc (slice D e), hs]
  exact hD e (some i)

end QuantumImmanantPetz
