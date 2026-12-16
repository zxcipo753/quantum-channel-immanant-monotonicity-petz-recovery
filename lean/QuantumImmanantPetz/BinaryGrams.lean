module

public import QuantumImmanantPetz.BinaryDecoder
public import QuantumImmanantPetz.OrbitCorners
public import QuantumImmanantPetz.RareLabel

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

theorem weigh_one {X I Y : Type} (A : Matrix X (I × Y) ℂ) :
    weigh (fun _ => 1) A = A := by
  ext x k
  simp [weigh]

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {ρ : Fin 2 → Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem binary_gram_cost (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    let W := blockW V ρ
    let L := blockL V ρ
    hs W = hs L ∧ traceSize (Wᴴ*W-Lᴴ*L) ≤
      2 * transferConst a * Real.sqrt (min (gain a V (ρ 0) (ρ 1)) (gain a V (ρ 1) (ρ 0))) := by
  intro W L
  have hd (i : Fin 2) : hs (cols W i) = hs (cols L i) := by
    have e := part_residue V hr (fun _ => 1) i i
    dsimp only at e
    rw [weigh_one,weigh_one,residue,root_sq (push_psd V (hr i)),root_sq (hr i),
      sub_self,smul_zero] at e
    change (cols W i)ᴴ * cols W i - (cols L i)ᴴ * cols L i = 0 at e
    exact congrArg (fun M : Matrix Y Y ℂ => M.trace.re) (sub_eq_zero.mp e)
  refine ⟨by rw [← hs_two W,← hs_two L,hd,hd],?_⟩
  have aux (S : Matrix (Fin 2 × Y) (Fin 2 × Y) ℂ) (hS : contractive S) :
      ((Wᴴ*W-Lᴴ*L)*S).trace.re ≤
        2 * transferConst a * Real.sqrt (min (gain a V (ρ 0) (ρ 1)) (gain a V (ρ 1) (ρ 0))) := by
    have e := weighted_gram_test hr ht hv h (p := fun _ => 1) (fun _ => zero_lt_one) hS
    dsimp only at e
    rw [weigh_one,weigh_one,Fin.sum_univ_two,
      show (univ.erase (0 : Fin 2)) = {1} by decide,
      show (univ.erase (1 : Fin 2)) = {0} by decide,sum_singleton,sum_singleton,
      min_comm (gain a V (ρ 1) (ρ 0)),one_mul,Real.sqrt_one,one_mul] at e
    exact e.trans_eq (by ring)
  apply traceSize_le
  intro S hS
  refine abs_le.mpr ⟨?_,aux S hS⟩
  have hn : contractive (-S) := by
    simpa only [contractive,Matrix.conjTranspose_neg,neg_mul_neg] using hS
  have e := aux (-S) hn
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at e
  linarith only [e]

abbrev BinarySpace (X Y E : Type) := E ⊕ ((E × X) ⊕ Y)

theorem binary_decode (x : X) (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    let d := 2 * transferConst a * Real.sqrt (min (gain a V (ρ 0) (ρ 1)) (gain a V (ρ 1) (ρ 0)))
    let k := qOverlap (1/2) (push V (ρ 0)) (push V (ρ 1))
    ∃ R : BinarySpace X Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤ 5*d + 2*Real.sqrt (d*k) := by
  intro d k
  let W := blockW V ρ
  let L := blockL V ρ
  obtain ⟨h₁,h₂⟩ := binary_gram_cost hr ht hv h
  obtain ⟨U,Z,S,hu,hz,hf,he,hs'⟩ := aligned_frames W L h₁ h₂
  obtain ⟨D,hD,hd⟩ := align_cols x Z L hz.symm
  obtain ⟨H,hh,hp⟩ := binary_split _ _ (push_psd V (hr 0)) (push_psd V (hr 1))
  refine ⟨fun e => D e * U, restrict_tp hD hu, fun i => ?_⟩
  have ht' : push D (cols Z i * (cols Z i)ᴴ) = ρ i := by
    rw [hd]
    have e := weighted_input hr hv (p := fun _ => 1) (fun _ => zero_le_one) i
    rwa [weigh_one,Complex.ofReal_one,one_smul] at e
  have hw : cols W i * (cols W i)ᴴ = push V (ρ i) := by
    change root (push V (ρ i)) * (root (push V (ρ i)))ᴴ = _
    rw [root_star (push_psd V (hr i)),root_sq (push_psd V (hr i))]
  have e := binary_column_error (k := k) hu he hf hs' hh hp i
  rw [← hw,push_restrict,← ht']
  exact (push_traceSize hD _ _).trans e

end QuantumImmanantPetz
