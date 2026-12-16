module

public import QuantumImmanantPetz.WordSpan

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A negative transposition must be isolated in the graph of
transpositions. Three incident transpositions would give an alternating
sum killing every translate of the binary word. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}


omit [Fintype I] [DecidableEq I] in
theorem triangle_trace [Nonempty D] (hu : irreducible U) (x y z : H)
    (hx : x*x = 1) (hy : y*y = 1) (hz : z*z = 1)
    (he : x*y*x = z) (hf : y*x*y = z)
    {M : Matrix D D ℂ} (hp : 0 < hs M)
    (hm : ∀ g : H, ∃ r : H, (r = x ∨ r = y ∨ r = z) ∧
      (U r).val * ((U g).val * M) = (U g).val * M) :
    0 ≤ charReal U x := by
  let P := (1 : Matrix D D ℂ) + (U (x*y)).val + (U (y*x)).val
  let B := (U x).val + (U y).val + (U z).val
  have h₁ : x*y*z = y := by rw [← hf,← mul_assoc,← mul_assoc,mul_assoc x y,hy,mul_one,hx,one_mul]
  have h₂ : y*x*z = x := by rw [← he,← mul_assoc,← mul_assoc,mul_assoc y x,hx,mul_one,hy,one_mul]
  have hr (r : H) (h : r = x ∨ r = y ∨ r = z) : P * (U r).val = B := by
    unfold P B
    have h₃ : y*x*x = y := by rw [mul_assoc,hx,mul_one]
    have h₄ : x*y*y = x := by rw [mul_assoc,hy,mul_one]
    rcases h with rfl|rfl|rfl <;>
      simp only [Matrix.add_mul,Matrix.one_mul,rep_mul,he,hf,h₁,h₂,h₃,h₄] <;> abel
  have hpb : P = B := by
    apply sub_eq_zero.mp
    apply translate_span hu hp
    intro g
    obtain ⟨r,h,e⟩ := hm g
    rw [Matrix.sub_mul,← hr r h,Matrix.mul_assoc,e,sub_self]
  have e₁ : charReal U z = charReal U y := by
    simpa only [inv_eq_of_mul_eq_one_right hx,he] using char_conj U x y
  have e₂ : charReal U z = charReal U x := by
    simpa only [inv_eq_of_mul_eq_one_right hy,hf] using char_conj U y x
  have e₃ : charReal U (y*x) = charReal U (x*y) := congrArg Complex.re (character_cycle U y x)
  have h := congrArg (fun A : Matrix D D ℂ => A.trace.re / Fintype.card D) hpb
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp only [P,B,Matrix.trace_add,Matrix.trace_one,Complex.add_re,Complex.natCast_re,
    add_div,div_self hd,← character_re] at h
  have hc : x*y*(x*y)*(x*y) = 1 := by
    calc
      _ = (x*y*x)*(y*x*y) := by simp only [mul_assoc]
      _ = 1 := by rw [he,hf,hz]
  have hp' := char_order_three U _ hc
  unfold charReal at e₁ e₂ e₃ hp' ⊢
  linarith

omit [Fintype I] in
theorem conjugate_swap {x : H} {i j : I} (hx : x.val = swap i j) (g : H) :
    (g*x*g⁻¹).val = swap (g.val i) (g.val j) := by
  change g.val*x.val*g.val⁻¹ = _
  rw [hx,Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right]

omit [Fintype I] in
theorem swap_square_in {x : H} {i j : I} (hx : x.val = swap i j) : x*x = 1 :=
  Subtype.ext (show x.val*x.val = 1 by rw [hx,Equiv.swap_mul_self])

theorem incident_trace [Nonempty D] (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y : H} (ex : x.val = swap i j) (ey : y.val = swap j k) :
    0 ≤ charReal U x := by
  obtain ⟨v,hv,hc⟩ := binary_support hu ha hd
  obtain ⟨M,hp,hm⟩ := word_matrix hv
  let z := x*y*x
  have hx := swap_square_in ex
  have hy := swap_square_in ey
  have ez : z.val = swap i k := by
    simpa only [inv_eq_of_mul_eq_one_right hx,ex,swap_apply_right,
      swap_apply_of_ne_of_ne hik.symm hjk.symm] using conjugate_swap ey x
  have hf : y*x*y = z := by
    apply Subtype.ext
    rw [ez]
    simpa only [inv_eq_of_mul_eq_one_right hy,ey,swap_apply_left,
      swap_apply_of_ne_of_ne hij hik] using conjugate_swap ex y
  apply triangle_trace hu x y z hx hy (swap_square_in ez) rfl hf hp
  intro g
  have h {r : H} {p q : I} (er : r.val = swap p q)
      (e : v ((g⁻¹).val p) = v ((g⁻¹).val q)) :
      (U r).val * ((U g).val * M) = (U g).val * M := by
    have hs : ∀ i, v ((g⁻¹*r*g).val i) = v i := by
      have et := conjugate_swap er g⁻¹
      rw [inv_inv] at et
      rw [et]
      exact apply_swap_eq_self e
    have ht := congrArg ((U g).val * ·) (hm (g⁻¹*r*g) hs)
    rwa [← Matrix.mul_assoc,rep_mul,← mul_assoc,mul_inv_cancel_left,← rep_mul,Matrix.mul_assoc] at ht
  rcases binary_repetition hc ((g⁻¹).val i) ((g⁻¹).val j) ((g⁻¹).val k) with e|e|e
  · exact ⟨x,Or.inl rfl,h ex e⟩
  · exact ⟨y,Or.inr (Or.inl rfl),h ey e⟩
  · exact ⟨z,Or.inr (Or.inr rfl),h ez e⟩

end QuantumImmanantPetz
