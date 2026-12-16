module

public import QuantumImmanantPetz.SwapAverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The transposition sum is central. Its trace computes the scalar
by which it acts on the entire irreducible representation. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)} {a : ℝ}

def swapScalar (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)) :=
  ∑ i, ∑ j, charReal U (fullSwap i j)

theorem swap_scalar_identity [Nonempty D] (hu : irreducible U) :
    (∑ i, ∑ j, (U (fullSwap i j)).val) =
      (swapScalar U : ℂ) • (1 : Matrix D D ℂ) := by
  let A := ∑ i, ∑ j, (U (fullSwap i j)).val
  have hc (g : (⊤ : Subgroup (Perm I))) : A * (U g).val = (U g).val * A := by
    unfold A
    simp only [Matrix.sum_mul,Matrix.mul_sum]
    rw [← Equiv.sum_comp g.val (fun i => ∑ j, (U (fullSwap i j)).val * (U g).val)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp g.val (fun j => (U (fullSwap (g.val i) j)).val * (U g).val)]
    refine sum_congr rfl fun j _ => ?_
    change (U (fullSwap _ _) * U g).val = (U g * U (fullSwap i j)).val
    rw [← map_mul,← map_mul,move_fullSwap]
  obtain ⟨z,hz⟩ := scalar_commutant hu hc
  have he : ∑ i, ∑ j, character U (fullSwap i j) = z := by
    have hn : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold character
    simp_rw [← sum_div,← Matrix.trace_sum]
    rw [show (∑ i, ∑ j, (U (fullSwap i j)).val) = _ from hz,Matrix.trace_smul,smul_eq_mul,
      Matrix.trace_one,mul_div_cancel_right₀ _ hn]
  have hr (i j : I) : (charReal U (fullSwap i j) : ℂ) = character U (fullSwap i j) := by
    have hi := character_inv U (fullSwap i j)
    rw [inv_eq_of_mul_eq_one_right (fullSwap_square i j),Complex.star_def] at hi
    have h := congrArg Complex.im hi
    rw [Complex.conj_im] at h
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  rw [← he] at hz
  simpa only [swapScalar,Complex.ofReal_sum,hr] using hz

theorem swap_scalar_test [Nonempty D] (hu : irreducible U) (M : Matrix D D ℂ) :
    ∑ i, ∑ j, swapEntry U M i j = swapScalar U * hs M := by
  have he := congrArg (fun A : Matrix D D ℂ => (Mᴴ * (A * M)).trace.re)
    (swap_scalar_identity hu)
  simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    swapEntry,hs] using he

theorem binary_partition {v : I → I} (h : (letters v).card ≤ 2) :
    ∃ s t : Finset I, Disjoint s t ∧ s ∪ t = univ ∧
      (∀ i ∈ s, ∀ j ∈ s, v i = v j) ∧ (∀ i ∈ t, ∀ j ∈ t, v i = v j) := by
  have hv (i : I) : v i ∈ letters v := mem_image_of_mem _ (mem_univ _)
  by_cases e : (letters v).card = 2
  · obtain ⟨x,y,_,he⟩ := card_eq_two.mp e
    let s := univ.filter fun i => v i = x
    refine ⟨s,sᶜ,disjoint_compl_right,sup_compl_eq_top,?_,?_⟩
    · intro i hi j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    · have hy (i : I) (hi : i ∈ sᶜ) : v i = y := by
        have hv' := hv i
        rw [he,mem_insert,mem_singleton] at hv'
        exact hv'.resolve_left fun hx => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hx⟩)
      exact fun i hi j hj => (hy i hi).trans (hy j hj).symm
  refine ⟨∅,univ,disjoint_empty_left _,empty_union _,?_,?_⟩
  · simp
  exact fun i _ j _ => card_le_one.mp (by omega : (letters v).card ≤ 1) _ (hv i) _ (hv j)

omit [Fintype I] in
theorem same_class_sum {s : Finset I} {M : Matrix D D ℂ}
    (hf : ∀ j ∈ s, ∀ k ∈ s, (U (fullSwap j k)).val * M = M) :
    ∑ i ∈ s, ∑ j ∈ s, swapEntry U M i j = (s.card : ℝ)^2 * hs M := by
  have h (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) : swapEntry U M i j = hs M := by
    rw [swapEntry,hf i hi j hj,hs]
  calc
    _ = ∑ _i ∈ s, ∑ _j ∈ s, hs M :=
      sum_congr rfl fun i hi => sum_congr rfl (h i hi)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem two_class_bound [Nonempty D] (hu : irreducible U)
    {s t : Finset I} {M : Matrix D D ℂ} (hp : 0 < hs M)
    (h₁ : Disjoint s t) (h₂ : s ∪ t = univ)
    (hf : ∀ j ∈ s, ∀ k ∈ s, (U (fullSwap j k)).val * M = M)
    (hg : ∀ j ∈ t, ∀ k ∈ t, (U (fullSwap j k)).val * M = M) :
    (s.card : ℝ)^2 + (t.card : ℝ)^2 - 2*s.card ≤ swapScalar U := by
  have e : ∑ i ∈ t, ∑ j ∈ s, swapEntry U M i j =
      ∑ i ∈ s, ∑ j ∈ t, swapEntry U M i j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [swapEntry,swapEntry,fullSwap_comm i j]
  have h : (s.card : ℝ) * (-hs M) ≤ ∑ i ∈ s, ∑ j ∈ t, swapEntry U M i j := by
    rw [← nsmul_eq_mul,← sum_const (s := s)]
    exact sum_le_sum fun _ hi => cross_swap_bound hg (disjoint_left.mp h₁ hi)
  have h' := swap_scalar_test hu M
  rw [← h₂,sum_union h₁] at h'
  simp only [sum_union h₁,sum_add_distrib,same_class_sum hf,same_class_sum hg,e] at h'
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,h']

end QuantumImmanantPetz
