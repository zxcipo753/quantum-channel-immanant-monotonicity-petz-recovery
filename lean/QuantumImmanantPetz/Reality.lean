module

public import QuantumImmanantPetz.Interpolation
public import QuantumImmanantPetz.DirectedGrid

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem grid_coefficient {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℂ)
    (h : ∀ P : Matrix I ((I × I) ⊕ I) ℝ, Stoch P → (statistic c (overlaps a P)).im = 0)
    {M : Matrix I I ℝ} (hm : onGrid a M) :
    ∑ g : H, (c g).im * term M g.val = 0 := by
  obtain ⟨P, hp, d, hd, e⟩ := grid_lift ha hm
  have hv := h P hp
  rw [statistic_im] at hv
  have ht (g : H) : term (overlaps a P) g.val = (∏ i, d i) * term M g.val := by
    have hd' : ∏ i, ker a (d i) (d (g.val i)) = ∏ i, d i := by
      simp only [ker, prod_mul_distrib]
      rw [Equiv.prod_comp g.val (fun i => d i ^ (1-a)), ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => ker_diag a (hd i).le
    simp only [term, e, prod_mul_distrib, hd']
  apply mul_left_cancel₀ (prod_pos (s := univ) (f := d) (fun i _ => hd i)).ne'
  rw [mul_zero, mul_sum]
  refine Eq.trans (sum_congr rfl fun g _ => ?_) hv
  rw [ht, mul_left_comm]

theorem directed_reality {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) (c : H → ℂ) :
    (∀ P : Matrix I ((I × I) ⊕ I) ℝ, Stoch P → (statistic c (overlaps a P)).im = 0) ↔
    ∀ g, (c g).im = 0 := by
  constructor
  · intro h g
    let f := fun k : H => fun x : I × I → ℝ => ∏ i, x (i,k.val i)
    have hf (k : H) : separateLinear (f k) :=
      separate_product univ (fun i => (i,k.val i)) (fun _ _ e => congrArg Prod.fst e)
    have hz (x : I × I → ℝ) (hx : ∀ i, x i = gridLo I a i ∨ x i = gridHi I a i) :
        ∑ k : H, (c k).im * f k x = 0 :=
      grid_coefficient ha c h (M := Matrix.of fun i j => x (i,j)) hx
    let v := fun p : I × I => if p.2 = g.val p.1 then (1:ℝ) else 0
    have hv := interpolate_grid (separate_sum f (fun k => (c k).im) hf) _ _
      (grid_distinct hne) hz v
    have hg : f g v = 1 := prod_eq_one fun _ _ => ite_eq_left rfl
    have ek (k : H) (_ : k ∈ univ) (hk : k ≠ g) : (c k).im * f k v = 0 := by
      have hn : ¬ ∀ i, k.val i = g.val i := fun he => hk (Subtype.ext (Equiv.ext he))
      obtain ⟨i,hi⟩ := not_forall.mp hn
      have e : f k v = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [e, mul_zero]
    rw [sum_eq_single_of_mem g (mem_univ g) ek, hg, mul_one] at hv
    exact hv
  · intro h P _
    rw [statistic_im]
    exact sum_eq_zero fun g _ => by rw [h, zero_mul]

theorem quantum_reality {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) (c : H → ℂ) :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
      (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) →
      (statistic c (quantumArray a ρ)).im = 0) ↔ ∀ g, (c g).im = 0 := by
  constructor
  · intro h
    apply (directed_reality ha hne c).mp
    intro P hp
    rw [← diagonal_array hp]
    exact h _ _ (fun i => diagonal_psd (hp i)) fun i => diagonal_trace (hp i)
  · intro h X _ _ ρ _ _
    rw [statistic_im]
    exact sum_eq_zero fun g _ => by rw [h, zero_mul]

end QuantumImmanantPetz
