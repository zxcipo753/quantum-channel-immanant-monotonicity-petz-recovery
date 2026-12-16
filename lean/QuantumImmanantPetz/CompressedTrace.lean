module

public import QuantumImmanantPetz.WindowEstimate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y E J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype J] [DecidableEq J] {V : E → Matrix Y X ℂ} {ρ : Fin 3 → Matrix X X ℂ}
  {a η : ℝ} {T : Fin 3 → Matrix Y J ℂ} {W : Fin 3 → Matrix J Y ℂ}
  {L H P : Matrix J J ℂ}

omit [DecidableEq J] [DecidableEq Y] in
theorem total_mul (σ : Fin 3 → Matrix Y Y ℂ) (T : Fin 3 → Matrix Y J ℂ) (P : Matrix J J ℂ) :
    totalColumn σ (fun i => T i*P) = totalColumn σ T*P := by
  simp only [totalColumn,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq J] [DecidableEq Y] in
theorem joint_mul (W : Fin 3 → Matrix J Y ℂ) (σ : Fin 3 → Matrix Y Y ℂ)
    (T : Fin 3 → Matrix Y J ℂ) (P : Matrix J J ℂ) :
    jointTarget W σ (fun i => T i*P) = jointTarget W σ T*P := by
  simp only [jointTarget,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq Y] in
theorem modulus_right (M : Matrix Y J ℂ) (P : Matrix J J ℂ) :
    nuclear (M*P) = nuclear (modulus M*P) := by
  rw [nuclear,nuclear,modulus,modulus]
  have e : (modulus M*P)ᴴ*(modulus M*P) = (M*P)ᴴ*(M*P) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(modulus_psd _).isHermitian.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ,modulus_sq]
    simp only [Matrix.mul_assoc]
  rw [e]

omit [DecidableEq J] [DecidableEq Y] in
theorem cut_gram {M : Matrix Y J ℂ} {N : Matrix J J ℂ}
    (hp : OrthoCut P) (hl : L.PosSemidef) (hh : H.PosSemidef)
    (hm : H*H = Mᴴ*M) (hn : N = H+L) :
    (N*P)ᴴ*(N*P)-(M*P)ᴴ*(M*P) = compressBy P (quadExcess L H) := by
  have e : Nᴴ*N-Mᴴ*M = quadExcess L H := by
    rw [hn,Matrix.conjTranspose_add,hh.isHermitian.eq,hl.isHermitian.eq,← hm,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,quadExcess]
    abel
  rw [compressBy,← e,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp.herm,
    Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem inverse_mono (Z : Matrix J J ℂ) (hz : Z.PosSemidef) {A B : Matrix J J ℂ}
    (h : (B-A).PosSemidef) :
    (invRoot Z*invRoot Z*A).trace.re ≤ (invRoot Z*invRoot Z*B).trace.re := by
  have he : (invRoot Z*invRoot Z).PosSemidef := by
    simpa only [invRoot_star hz] using Matrix.posSemidef_conjTranspose_mul_self (invRoot Z)
  have k := trace_positive_pair he h
  rwa [Matrix.mul_sub, Matrix.trace_sub,Complex.sub_re,sub_nonneg] at k

theorem quadratic_budget {b d η : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (h : ∀ u : ℝ, 0 ≤ u → u*b ≤ 6*η*d^2 + 12*u^2) :
    b ≤ 18*Real.sqrt η*d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hη]
  linarith only [h (b/24) (by positivity),mul_nonneg hη (sq_nonneg d)]

theorem local_window (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ i, shortMap (T i))
    (hc : preservesCross V ρ W) (hl : L.PosSemidef)
    (hm : H = modulus (totalColumn (outputs V ρ) T))
    (hn : jointTarget W (outputs V ρ) T = H+L)
    (hp : Window P L H η) (hη : 0 < η) (hη' : η ≤ 1) :
    η*((compressBy P L).trace.re+(compressBy P H).trace.re) ≤
      18*Real.sqrt η*localScale (transferConst a) (tripleDeficit a V ρ) (nuclear (H*P)) := by
  let σ := outputs V ρ
  let A := compressBy P L
  let B := compressBy P H
  let S := fun i => T i*P
  have hh : H.PosSemidef := hm.symm ▸ modulus_psd _
  have ha := hp.toOrthoCut.compress hl
  have hb := hp.toOrthoCut.compress hh
  have hd : 0 ≤ tripleDeficit a V ρ := sub_nonneg.mpr (quantum_permanent hr hv h)
  have hS (i : Fin 3) : shortMap (S i) := (hs i).comp hp.toOrthoCut.short
  have he : nuclear (totalColumn σ S) = nuclear (H*P) := by
    unfold S
    rw [total_mul,hm,modulus_right]
  refine quadratic_budget (mul_nonneg hη.le (add_nonneg (psd_trace_re ha) (psd_trace_re hb)))
    (by have := nuclear_nonneg (H*P); unfold localScale; positivity) hη.le ?_
  intro u hu
  let F := columnSum u σ S
  let Z := A+F
  obtain ⟨hf,hf',_⟩ := sum_budget hu (show ∀ i, (σ i).PosSemidef from
    fun i => push_psd V (hr i)) hS
  have hz : Z.PosSemidef := ha.add hf
  have hx : (Z-F).PosSemidef := by unfold Z; rw [add_sub_cancel_right]; exact ha
  have hy := local_trace hr ht hv h hS hc hz hu hx
  have hg : (jointTarget W σ S)ᴴ*jointTarget W σ S - (totalColumn σ S)ᴴ*totalColumn σ S =
      compressBy P (quadExcess L H) := by
    unfold S
    rw [joint_mul,total_mul]
    exact cut_gram hp.toOrthoCut hl hh (by rw [hm,modulus_sq]) hn
  dsimp only at hy
  rw [hg,he] at hy
  have h₁ := inverse_lower ha hb hf hη hp.dominates
  have h₂ := inverse_mono Z hz (hp.excess hl hh hη.le)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hu).trans hy
  have h₄ := mul_le_mul_of_nonneg_right (add_le_add_right hη' 1) (psd_trace_re hf)
  change η*(A.trace.re+B.trace.re) ≤
    η*(invRoot Z*invRoot Z*quadExcess A B).trace.re+(1+η)*F.trace.re at h₁
  change F.trace.re ≤ _ at hf'
  change (1+η)*F.trace.re ≤ _ at h₄
  change u*(η*(A.trace.re+B.trace.re)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₃ hη.le,
    mul_le_mul_of_nonneg_left h₄ hu, mul_le_mul_of_nonneg_left hf' hu]

end QuantumImmanantPetz
