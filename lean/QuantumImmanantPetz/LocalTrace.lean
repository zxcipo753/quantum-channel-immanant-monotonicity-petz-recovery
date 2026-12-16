module

public import QuantumImmanantPetz.TripleFrames

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y E J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype J] [DecidableEq J] {V : E → Matrix Y X ℂ} {ρ : Fin 3 → Matrix X X ℂ}
  {a u : ℝ} {T : Fin 3 → Matrix Y J ℂ} {W : Fin 3 → Matrix J Y ℂ} {Z : Matrix J J ℂ}

def columnSum (u : ℝ) (σ : Fin 3 → Matrix Y Y ℂ) (T : Fin 3 → Matrix Y J ℂ) :=
  ∑ i, columnWeight u (σ i) (T i)

theorem sum_budget {σ : Fin 3 → Matrix Y Y ℂ} (hu : 0 ≤ u)
    (hp : ∀ i, (σ i).PosSemidef) (ht : ∀ i, shortMap (T i)) :
    (columnSum u σ T).PosSemidef ∧ (columnSum u σ T).trace.re ≤ 6*u ∧
    ∀ i, (columnSum u σ T - columnWeight u (σ i) (T i)).PosSemidef := by
  have h (i : Fin 3) := columnWeight_psd hu (σ i) (T i)
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => h i),?_,fun i => ?_⟩
  · rw [columnSum,Matrix.trace_sum,Complex.re_sum]
    refine (sum_le_sum fun i _ => columnWeight_trace hu (hp i) (ht i)).trans ?_
    rw [Fin.sum_univ_three]
    exact le_of_eq (by ring)
  · rw [columnSum,← sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun j _ => h j

theorem six_bound (f : Fin 3 → Fin 3 → ℝ) {d : ℝ} (hf : ∀ i, f i i = 0)
    (h : ∀ i j, i ≠ j → |f i j| ≤ d) :
    -(∑ i, ∑ j, f i j) ≤ 6*d := by
  have hi (i : Fin 3) : ∑ j, -f i j ≤ 2*d := by
    rw [← add_sum_erase univ _ (mem_univ i),hf,neg_zero,zero_add]
    refine (sum_le_sum (fun j hj => (neg_le_abs _).trans
      (h i j (mem_erase.mp hj).1.symm))).trans ?_
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  simp only [← sum_neg_distrib]
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [Fin.sum_univ_three]
  exact le_of_eq (by ring)

theorem local_trace (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ i, shortMap (T i))
    (hc : preservesCross V ρ W) (hz : Z.PosSemidef) (hu : 0 ≤ u)
    (he : (Z-columnSum u (outputs V ρ) T).PosSemidef) :
    let σ := outputs V ρ
    let X₀ := totalColumn σ T
    let G := jointTarget W σ T
    u*(invRoot Z*invRoot Z*(Gᴴ*G-X₀ᴴ*X₀)).trace.re ≤
      6*(localScale (transferConst a) (tripleDeficit a V ρ) (nuclear X₀))^2 := by
  intro σ X₀ G
  have hh := sum_budget hu (fun i => push_psd V (hr i)) hs
  have hk (i : Fin 3) : (Z-columnWeight u (σ i) (T i)).PosSemidef :=
    psd_trans (hh.2.2 i) he
  let M := fun i => root (σ i)*T i
  let f := fun i j => u*(invRoot Z*invRoot Z*((M i)ᴴ*residue V (ρ i) (ρ j)*M j)).trace.re
  have hf (i : Fin 3) : f i i = 0 := by
    unfold f
    rw [residue,root_sq (push_psd V (hr i)),root_sq (hr i),sub_self,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,mul_zero]
  have e : Gᴴ*G-X₀ᴴ*X₀ = -(∑ i, ∑ j, (M i)ᴴ*residue V (ρ i) (ρ j)*M j) := by
    rw [← neg_sub]
    exact congrArg Neg.neg (frame_difference hc hr T)
  rw [e,Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re,mul_neg]
  simp only [Matrix.trace_sum,Complex.re_sum,mul_sum]
  exact six_bound f hf fun _ _ hij => compressed_edge hr ht hv h hs hz hu hk hij

end QuantumImmanantPetz
