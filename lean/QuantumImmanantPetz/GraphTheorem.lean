module

public import QuantumImmanantPetz.Diagonal

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {G : I → I → Prop} {H : Subgroup (Perm I)}
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]

theorem recover_modes (x : X) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (hd : ∀ i, (ρ i).trace = 1) (hv : TP V)
    (hg : ∀ i j, i ≠ j → (0 < quantumArray a ρ i j ↔ G i j))
    (he : subper H (quantumArray a ρ) = subper H (quantumArray a (outputs V ρ)))
    (S : Finset I) (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → covered H G i j) :
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i ∈ S, push R (push V (ρ i)) = ρ i := by
  let σ := fun i : S => ρ i.val
  have ho (i : I) : (push V (ρ i)).PosSemidef := push_psd V (hr i)
  have d (i : I) : quantumArray a ρ i i = 1 := by
    change qOverlap a (ρ i) (ρ i) = 1
    rw [qOverlap_self (hr i), hd, Complex.one_re]
  have d' (i : I) : quantumArray a (outputs V ρ) i i = 1 := by
    change qOverlap a (push V (ρ i)) (push V (ρ i)) = 1
    rw [qOverlap_self (ho i), push_trace hv, hd, Complex.one_re]
  have hp (i j : I) (h : G i j) : 0 < quantumArray a ρ i j := by
    by_cases e : i = j
    · rw [e, d]
      exact one_pos
    exact (hg i j e).mpr h
  have h : quantumArray a σ = quantumArray a (outputs V σ) := by
    apply Matrix.ext
    intro i j
    change quantumArray a ρ i.val j.val = quantumArray a (outputs V ρ) i.val j.val
    by_cases e : i.val = j.val
    · rw [e, d, d']
    exact covered_entry (fun k l => qOverlap_nonneg (hr k) (hr l) a)
      (fun k l => quantum_dpi (hr k) (hr l) hv ha) d'
      (fun k l => qOverlap_reverse ha (ho k) (ho l)) hp he
      (hc i.val i.property j.val j.property e)
  obtain ⟨R, ht, hf⟩ := quantum_decoder x (ρ := σ) (fun i => hr i.val) hv ha h
  exact ⟨R, ht, fun i hi => hf ⟨i,hi⟩⟩

def detects (a : ℝ) (H : Subgroup (Perm I)) (G : I → I → Prop) (S : Finset I) : Prop :=
  ∀ (U W F : Type) [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype W] [DecidableEq W] [Fintype F]
    (ρ : I → Matrix U U ℂ) (V : F → Matrix W U ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    (∀ i j, i ≠ j → (0 < quantumArray a ρ i j ↔ G i j)) →
    subper H (quantumArray a ρ) = subper H (quantumArray a (outputs V ρ)) →
    ∃ (d : ℕ) (R : Fin d → Matrix U W ℂ), TP R ∧
      ∀ i ∈ S, push R (push V (ρ i)) = ρ i

theorem graph_iff {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (H : Subgroup (Perm I)) (hs : ∀ i j, G i j → G j i) (S : Finset I) :
    detects a H G S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → covered H G i j := by
  constructor
  · intro h i hi j hj hij
    by_contra hc
    obtain ⟨P, T, hp, ht, hg, he, hl⟩ := missing_pair hij ha.1 ha.2 hs hc
    have : Nonempty I := ⟨i⟩
    let ρ := fun k => diagonalState (P k)
    let V := stochasticKraus T
    have h₁ : quantumArray a ρ = overlaps a P := diagonal_array hp a
    have h₂ : quantumArray a (outputs V ρ) = overlaps a (P*T) := diagonal_output hp ht a
    obtain ⟨d, R, hr, hR⟩ := h _ _ _ ρ V (fun k => diagonal_psd (hp k))
      (fun k => diagonal_trace (hp k)) (stochastic_tp ht)
      (by rw [h₁]; exact hg) (by rw [h₁, h₂]; exact he)
    have hlt : qOverlap a (ρ i) (ρ j) < qOverlap a (push V (ρ i)) (push V (ρ j)) := by
      change quantumArray a ρ i j < quantumArray a (outputs V ρ) i j
      rw [h₁, h₂]
      exact hl
    have hn := quantum_dpi (push_psd V (diagonal_psd (hp i))) (push_psd V (diagonal_psd (hp j))) hr ha
    change qOverlap a (push V (ρ i)) (push V (ρ j)) ≤
      qOverlap a (push R (push V (ρ i))) (push R (push V (ρ j))) at hn
    rw [hR i hi, hR j hj] at hn
    exact hlt.not_ge hn
  · intro hc U W F _ _ hU _ _ _ ρ V hr hd hv hg he
    obtain ⟨x⟩ := hU
    obtain ⟨R, ht, hR⟩ := recover_modes x ha hr hd hv hg he S hc
    let e := (Fintype.equivFin (F ⊕ W)).symm
    refine ⟨Fintype.card (F ⊕ W), fun k => R (e k), ?_, ?_⟩
    · exact (e.sum_comp (fun k => (R k)ᴴ * R k)).trans ht
    · intro i hi
      exact (e.sum_comp (fun k => R k * push V (ρ i) * (R k)ᴴ)).trans (hR i hi)

end QuantumImmanantPetz
