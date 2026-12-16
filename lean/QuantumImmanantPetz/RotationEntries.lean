module

public import QuantumImmanantPetz.RotationDensity

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Entrywise integrability of the continuously mixed channel follows
from finite sums of bounded continuous functions. This argument works
for any input matrix. -/

open MeasureTheory

def boundedEntry (f : ℝ → ℂ) : Prop := Continuous f ∧ ∃ c : ℝ, ∀ t, ‖f t‖ ≤ c

theorem entry_const (z : ℂ) : boundedEntry (fun _ => z) :=
  ⟨continuous_const,‖z‖,fun _ => le_rfl⟩

theorem boundedEntry.mul {f g : ℝ → ℂ} (hf : boundedEntry f) (hg : boundedEntry g) :
    boundedEntry (fun t => f t * g t) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨k,d,hd⟩ := hg
  refine ⟨h.mul k,c*d,fun t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc t) (hd t) (norm_nonneg _) ((norm_nonneg _).trans (hc t))

theorem boundedEntry.starMap {f : ℝ → ℂ} (hf : boundedEntry f) :
    boundedEntry (fun t => star (f t)) := by
  obtain ⟨h,c,hc⟩ := hf
  exact ⟨h.star,c,fun t => by rw [norm_star]; exact hc t⟩

theorem entry_sum {I : Type} [Fintype I] {f : I → ℝ → ℂ} (h : ∀ i, boundedEntry (f i)) :
    boundedEntry (fun t => ∑ i, f i t) := by
  choose c hc using fun i => (h i).2
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).1),∑ i, c i,fun t => ?_⟩
  exact (norm_sum_le _ _).trans (sum_le_sum (fun i _ => hc i t))

theorem boundedEntry.weight {f : ℝ → ℂ} (hf : boundedEntry f) :
    Integrable (fun t => (rotationDensity t : ℂ) * f t) := by
  obtain ⟨h,c,hc⟩ := hf
  exact rotation_density_integrable.ofReal.mul_bdd h.aestronglyMeasurable
    (Filter.Eventually.of_forall hc)

variable {X Y J E : Type}

def boundedMatrix (F : ℝ → Matrix X Y ℂ) : Prop :=
  ∀ i j, boundedEntry (fun t => F t i j)

theorem bounded_constant (C : Matrix X Y ℂ) : boundedMatrix (fun _ => C) :=
  fun _ _ => entry_const _

theorem boundedMatrix.adjoint {F : ℝ → Matrix X Y ℂ} (h : boundedMatrix F) :
    boundedMatrix (fun t => (F t)ᴴ) := fun i j => (h j i).starMap

theorem boundedMatrix.mul [Fintype Y] {F : ℝ → Matrix X Y ℂ} {G : ℝ → Matrix Y J ℂ}
    (h : boundedMatrix F) (k : boundedMatrix G) : boundedMatrix (fun t => F t * G t) := by
  intro i j
  exact entry_sum (f := fun l t => F t i l * G t l j) fun l => (h i l).mul (k l j)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]

theorem bounded_modular {A : Matrix X X ℂ} (h : A.PosSemidef)
    {r : ℝ → ℝ} (hr : Continuous r) : boundedMatrix (fun t => modular A (r t)) := by
  simp_rw [modular_psd h]
  let D := fun t => Matrix.diagonal (fun i => phaseFactor (r t) (levels h i))
  suffices hd : boundedMatrix D from
    ((bounded_constant (basis h)).mul hd).mul (bounded_constant (basis h)ᴴ)
  unfold D
  intro i j
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact ⟨by unfold phaseFactor; fun_prop,1,fun _ => (phaseFactor_norm _ _).le⟩
  · simp only [Matrix.diagonal_apply_ne _ he]
    exact entry_const _

theorem bounded_rotated (x : X) (V : E → Matrix Y X ℂ)
    {S : Matrix X X ℂ} (h : S.PosSemidef) (B : Matrix Y Y ℂ) :
    boundedMatrix (fun t => push (rotatedChannel x V S t) B) := by
  let R := rotatedChannel x V S
  have hr (e : E ⊕ Y) : boundedMatrix (fun t => R t e) :=
    ((bounded_modular h continuous_id.neg).mul (bounded_constant (reverseChannel x V S e))).mul
      (bounded_modular (push_psd V h) continuous_id)
  intro i j
  simp only [push,Matrix.sum_apply]
  exact entry_sum (f := fun e t => (R t e * B * (R t e)ᴴ) i j)
    fun e => (((hr e).mul (bounded_constant B)).mul (hr e).adjoint) i j

end QuantumImmanantPetz
