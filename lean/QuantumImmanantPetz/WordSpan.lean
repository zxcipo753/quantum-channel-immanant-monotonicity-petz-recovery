module

public import QuantumImmanantPetz.MatchActions

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A nonzero word projection supplies a matrix fixed by its stabilizer.
For an irreducible representation the translates of its columns span
the representation space. -/

section Orbit

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
    {U : G →* unitary (Matrix D D ℂ)} {M A : Matrix D D ℂ}

theorem rep_mul (U : G →* unitary (Matrix D D ℂ)) (g h : G) :
    (U g).val * (U h).val = (U (g*h)).val := by rw [map_mul]; rfl

theorem rep_one (U : G →* unitary (Matrix D D ℂ)) :
    (U 1).val = 1 := by rw [map_one]; rfl

theorem translate_span (hu : irreducible U) (hp : 0 < hs M)
    (hz : ∀ g, A * ((U g).val * M) = 0) : A = 0 := by
  let W : Submodule ℂ (D → ℂ) :=
    { carrier := {v | ∀ g, (A * (U g).val) *ᵥ v = 0}
      add_mem' := by
        intro v w hv hw g
        rw [Matrix.mulVec_add,hv g,hw g,add_zero]
      zero_mem' := fun _ => Matrix.mulVec_zero _
      smul_mem' := by
        intro c v hv g
        rw [Matrix.mulVec_smul,hv g,smul_zero] }
  have hi (g : G) (v : D → ℂ) (hv : v ∈ W) : (U g).val *ᵥ v ∈ W := by
    intro k
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,rep_mul]
    exact hv (k*g)
  rcases hu W hi with h|h
  · have he : M = 0 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      have hv : M *ᵥ v ∈ W := by
        intro g
        rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hz,Matrix.zero_mulVec]
      rw [h,Submodule.mem_bot] at hv
      rw [hv,Matrix.zero_mulVec]
    simp [he,hs] at hp
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    have hv : v ∈ W := by rw [h]; exact Submodule.mem_top
    have he := hv 1
    rw [rep_one,Matrix.mul_one] at he
    rw [he,Matrix.zero_mulVec]

theorem char_conj (U : G →* unitary (Matrix D D ℂ)) (x y : G) :
    charReal U (x*y*x⁻¹) = charReal U y := by
  rw [charReal,character_cycle U (x*y),inv_mul_cancel_left]
  rfl

theorem char_order_three (U : G →* unitary (Matrix D D ℂ)) [Nonempty D]
    (g : G) (hg : g*g*g = 1) : 0 ≤ 1 + 2 * charReal U g := by
  let P := (1 : Matrix D D ℂ) + (U g).val + (U g⁻¹).val
  have he : Pᴴ = P := by
    have e (k : G) : (U k).valᴴ = (U k⁻¹).val := by rw [map_inv]; rfl
    rw [show P = 1 + (U g).val + (U g⁻¹).val from rfl,
      Matrix.conjTranspose_add,Matrix.conjTranspose_add,Matrix.conjTranspose_one,e,e,inv_inv]
    abel
  have h₁ : g*g = g⁻¹ := (inv_eq_of_mul_eq_one_left hg).symm
  have h₂ : g⁻¹*g⁻¹ = g := by rw [← mul_inv_rev g g,h₁,inv_inv]
  have hf : P * P = P + P + P := by
    unfold P
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,rep_mul,h₁,h₂,
      mul_inv_cancel,inv_mul_cancel,rep_one]
    abel
  have hn := hs_nonneg P
  rw [hs,he,hf,Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re] at hn
  have h : 0 ≤ P.trace.re := by linarith
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  have ht : P.trace.re / Fintype.card D = 1 + 2 * charReal U g := by
    unfold P
    rw [Matrix.trace_add,Matrix.trace_add,Matrix.trace_one,Complex.add_re,Complex.add_re,
      Complex.natCast_re,add_div,add_div,div_self hd.ne',
      ← character_re,← character_re,show (character U g⁻¹).re = (character U g).re from
        charReal_inv U g,charReal]
    ring
  exact ht ▸ div_nonneg h hd.le

end Orbit

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

theorem word_matrix {v : I → I} (hv : seen U v) :
    ∃ M : Matrix D D ℂ, 0 < hs M ∧
      ∀ k : H, (∀ i, v (k.val i) = v i) → (U k).val * M = M := by
  let F := fun g : H => if v ∘ g.val = v then (U g).val else 0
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
  · intro k he
    have hk (g : H) : v ∘ (k*g).val = v ∘ g.val :=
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

theorem binary_repetition {v : I → I} (hv : (letters v).card ≤ 2) (i j k : I) :
    v i = v j ∨ v j = v k ∨ v i = v k := by
  by_contra! h
  have he : ({v i,v j,v k} : Finset I).card = 3 :=
    card_triple_eq_three_iff.mpr ⟨h.1,h.2.2,h.2.1⟩
  have hm (x : I) : v x ∈ letters v := mem_image_of_mem _ (mem_univ _)
  have hs : ({v i,v j,v k} : Finset I) ⊆ letters v := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact hm _
  have := card_le_card hs
  omega

end QuantumImmanantPetz
