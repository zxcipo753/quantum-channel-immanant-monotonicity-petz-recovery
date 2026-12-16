module

public import QuantumImmanantPetz.MatchingTest
public import QuantumImmanantPetz.ColumnWeight

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A binary word seen by the character supplies a nonzero fixed
matrix for its stabilizer. Averaging over the ways to add one letter
to a constant class bounds the total contribution of crossing swaps. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)} {a : ℝ}

def fullSwap (i j : I) : (⊤ : Subgroup (Perm I)) := ⟨swap i j,Subgroup.mem_top _⟩

omit [Fintype I] in
theorem fullSwap_square (i j : I) : fullSwap i j * fullSwap i j = 1 :=
  Subtype.ext (Equiv.swap_mul_self i j)

omit [Fintype I] in
theorem fullSwap_comm (i j : I) : fullSwap i j = fullSwap j i := Subtype.ext (swap_comm i j)

omit [Fintype I] in
theorem fullSwap_self (i : I) : fullSwap i i = 1 := Subtype.ext (Equiv.swap_eq_one_iff.mpr rfl)

omit [Fintype I] in
theorem move_fullSwap (g : (⊤ : Subgroup (Perm I))) (i j : I) :
    g * fullSwap i j = fullSwap (g.val i) (g.val j) * g :=
  Subtype.ext (Equiv.mul_swap_eq_swap_mul g.val i j)

theorem stabilizer_matrix {v : I → I} (hv : seen U v) :
    ∃ M : Matrix D D ℂ, 0 < hs M ∧
      ∀ i j, v i = v j → (U (fullSwap i j)).val * M = M := by
  let F := fun g : (⊤ : Subgroup (Perm I)) => if v ∘ g.val = v then (U g).val else 0
  let M := ∑ g, F g
  refine ⟨M,?_,?_⟩
  · apply lt_of_le_of_ne (hs_nonneg _)
    intro hz
    have hm := hs_zero hz.symm
    apply hv
    unfold sector
    apply mul_eq_zero_of_right
    calc
      _ = M.trace / (Fintype.card D : ℂ) := by
        rw [show M = ∑ g, F g from rfl,Matrix.trace_sum,sum_div]
        refine sum_congr rfl fun g _ => ?_
        rw [basisWord_move]
        unfold F
        split
        · rw [mul_one,character]
        · rw [mul_zero,Matrix.trace_zero,zero_div]
      _ = 0 := by rw [hm,Matrix.trace_zero,zero_div]
  · intro i j e
    let k := fullSwap i j
    have he (x : I) : v (k.val x) = v x := by
      change v (swap i j x) = _
      rw [swap_apply_def]
      split_ifs <;> grind
    have hk (g : (⊤ : Subgroup (Perm I))) : v ∘ (k*g).val = v ∘ g.val :=
      funext fun x => he (g.val x)
    change (U k).val * ∑ g, F g = ∑ g, F g
    rw [Matrix.mul_sum]
    refine Eq.trans (b := ∑ g, F (k*g)) ?_ ((Group.mulLeft_bijective k).sum_comp F)
    refine sum_congr rfl fun g _ => ?_
    unfold F
    rw [hk]
    split
    · rw [map_mul]; rfl
    · rw [Matrix.mul_zero]

def swapEntry (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ))
    (M : Matrix D D ℂ) (i j : I) := (Mᴴ * ((U (fullSwap i j)).val * M)).trace.re

variable {M : Matrix D D ℂ} {s : Finset I} {i : I}

omit [Fintype I] in
theorem insert_average (hf : ∀ j ∈ s, ∀ k ∈ s, (U (fullSwap j k)).val * M = M)
    (hi : i ∉ s) (k : I) (hk : k ∈ s) :
    let P := M + ∑ j ∈ s, (U (fullSwap i j)).val * M
    (U (fullSwap i k)).val * P = P := by
  let F := fun j => (U (fullSwap i j)).val * M
  have h₁ : (U (fullSwap i k)).val * F k = M := by
    rw [show F k = (U (fullSwap i k)).val * M from rfl,← Matrix.mul_assoc]
    change (U (fullSwap i k) * U (fullSwap i k)).val * M = M
    rw [← map_mul,fullSwap_square,map_one]
    exact Matrix.one_mul _
  have h₂ (j : I) (hj : j ∈ s.erase k) : (U (fullSwap i k)).val * F j = F j := by
    obtain ⟨hjk,hj'⟩ := mem_erase.mp hj
    have hki : k ≠ i := by rintro rfl; contradiction
    have he : fullSwap i k * fullSwap i j = fullSwap i j * fullSwap j k := by
      rw [move_fullSwap (fullSwap i j) j k]
      change _ = fullSwap (swap i j j) (swap i j k) * _
      rw [swap_apply_right,swap_apply_of_ne_of_ne hki hjk.symm]
    unfold F
    rw [← Matrix.mul_assoc]
    change (U (fullSwap i k) * U (fullSwap i j)).val * M = _
    rw [← map_mul,he,map_mul]
    change ((U (fullSwap i j)).val * (U (fullSwap j k)).val) * M = _
    rw [Matrix.mul_assoc,hf _ hj' _ hk]
  change (U (fullSwap i k)).val * (M + ∑ j ∈ s, F j) = M + ∑ j ∈ s, F j
  rw [← sum_erase_add s F hk,Matrix.mul_add,Matrix.mul_add,h₁,Matrix.mul_sum,
    sum_congr rfl h₂]
  change F k + _ = _
  abel

omit [Fintype I] in
theorem cross_swap_bound (hf : ∀ j ∈ s, ∀ k ∈ s, (U (fullSwap j k)).val * M = M)
    (hi : i ∉ s) : -hs M ≤ ∑ j ∈ s, swapEntry U M i j := by
  let P := M + ∑ j ∈ s, (U (fullSwap i j)).val * M
  have e (j : I) (hj : j ∈ s) : ((U (fullSwap i j)).val * M)ᴴ * P = Mᴴ * P := by
    have hd : (U (fullSwap i j)).valᴴ = (U (fullSwap i j)).val := by
      change ((U (fullSwap i j))⁻¹).val = _
      rw [← map_inv,inv_eq_of_mul_eq_one_right (fullSwap_square i j)]
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hd]
    exact congrArg (Mᴴ * ·) (insert_average hf hi j hj)
  have h : hs P = (1 + (s.card : ℝ)) * (Mᴴ * P).trace.re := by
    change ((M + ∑ j ∈ s, (U (fullSwap i j)).val * M)ᴴ * P).trace.re = _
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Matrix.add_mul,Matrix.sum_mul,
      sum_congr rfl e,Matrix.trace_add,Matrix.trace_sum,Complex.add_re,Complex.re_sum,
      sum_const,nsmul_eq_mul,add_mul,one_mul]
  have hp : 0 ≤ (Mᴴ * P).trace.re :=
    nonneg_of_mul_nonneg_right (h ▸ hs_nonneg P) (by positivity : 0 < 1 + (s.card : ℝ))
  unfold P at hp
  rw [Matrix.mul_add,Matrix.mul_sum,Matrix.trace_add,Matrix.trace_sum,Complex.add_re,
    Complex.re_sum] at hp
  exact neg_le_iff_add_nonneg'.mpr hp

end QuantumImmanantPetz
