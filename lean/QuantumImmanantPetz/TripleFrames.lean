module

public import QuantumImmanantPetz.LinearDecoder

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y E J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
  {V : E → Matrix Y X ℂ} {ρ : Fin 3 → Matrix X X ℂ}

def lifted (W : Fin 3 → Matrix J Y ℂ) (σ : Fin 3 → Matrix Y Y ℂ) := fun i => W i*σ i

def jointTarget (W : Fin 3 → Matrix J Y ℂ) (σ : Fin 3 → Matrix Y Y ℂ)
    (T : Fin 3 → Matrix Y J ℂ) := ∑ i, lifted W σ i*T i

def preservesCross (V : E → Matrix Y X ℂ) (ρ : Fin 3 → Matrix X X ℂ)
    (W : Fin 3 → Matrix J Y ℂ) : Prop :=
  ∀ i j, (W i*root (outputs V ρ i))ᴴ * (W j*root (outputs V ρ j)) =
    push V (root (ρ i)*root (ρ j))

omit [DecidableEq E] [DecidableEq Y] [Fintype Y] in
theorem target_cross (V : E → Matrix Y X ℂ) (hr : ∀ i, (ρ i).PosSemidef) (i j : Fin 3) :
    (cols (blockL V ρ) i)ᴴ * cols (blockL V ρ) j = push V (root (ρ i)*root (ρ j)) := by
  ext u v
  rw [Matrix.mul_apply,Fintype.sum_prod_type,push,Matrix.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  change ((root (ρ i) * (V e)ᴴ)ᴴ * (root (ρ j) * (V e)ᴴ)) u v = _
  rw [Matrix.conjTranspose_mul,root_star (hr i),Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem lifted_family (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V) :
    ∃ W : Fin 3 → Matrix (E × X) Y ℂ, (∀ i, shortMap (W i)) ∧ preservesCross V ρ W ∧
      ∀ i, push (discard E X) (W i*outputs V ρ i*(W i)ᴴ) = ρ i := by
  let σ := outputs V ρ
  let Q := cols (blockL V ρ)
  have hσ (i : Fin 3) : (σ i).PosSemidef := push_psd V (hr i)
  have h (i : Fin 3) : (Q i)ᴴ*Q i = (root (σ i))ᴴ*root (σ i) := by
    rw [root_star (hσ i), root_sq (hσ i)]
    unfold Q
    rw [target_cross V hr,root_sq (hr i)]
    rfl
  choose W he _hf hh using fun i => align_gram _ _ (h i)
  refine ⟨W,fun i => partial_short (hh i),?_,?_⟩
  · intro i j
    change (W i*root (σ i))ᴴ * (W j*root (σ j)) = _
    rw [he,he]
    exact target_cross V hr i j
  · intro i
    have e : W i*σ i*(W i)ᴴ = Q i*(Q i)ᴴ := by
      rw [← he,Matrix.conjTranspose_mul,root_star (hσ i)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (root (σ i)),root_sq (hσ i)]
    change push _ (W i*σ i*(W i)ᴴ) = _
    rw [e]
    have hf := discard_push (Q i) (1 : Matrix Y Y ℂ)
    rw [Matrix.mul_one] at hf
    rw [hf,push]
    simp only [Matrix.mul_one]
    have hk := weighted_input hr hv (p := fun _ => 1) (fun _ => zero_le_one) i
    rw [weigh_one,Complex.ofReal_one,one_smul] at hk
    exact hk

omit [DecidableEq E] [DecidableEq J] in
theorem frame_difference {W : Fin 3 → Matrix J Y ℂ} (hc : preservesCross V ρ W)
    (hr : ∀ i, (ρ i).PosSemidef) (T : Fin 3 → Matrix Y J ℂ) :
    let σ := outputs V ρ
    let M := fun i => root (σ i)*T i
    let X₀ := totalColumn σ T
    let Z := jointTarget W σ T
    X₀ᴴ*X₀-Zᴴ*Z = ∑ i, ∑ j, (M i)ᴴ*residue V (ρ i) (ρ j)*M j := by
  intro σ M X₀ Z
  have hp (i : Fin 3) : (σ i).PosSemidef := push_psd V (hr i)
  have e (i : Fin 3) : σ i*T i = root (σ i)*M i := by
    unfold M
    rw [← Matrix.mul_assoc,root_sq (hp i)]
  have f (i : Fin 3) : lifted W σ i*T i = W i*root (σ i)*M i := by
    rw [lifted,Matrix.mul_assoc,e,Matrix.mul_assoc]
  unfold X₀ Z totalColumn jointTarget
  simp only [e,f,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : residue V (ρ i) (ρ j) =
      (root (σ i))ᴴ*root (σ j) - (W i*root (σ i))ᴴ*(W j*root (σ j)) := by
    rw [root_star (hp i),hc]
    rfl
  rw [he,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumImmanantPetz
