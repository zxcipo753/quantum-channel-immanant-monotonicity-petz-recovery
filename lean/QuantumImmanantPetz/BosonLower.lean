module

public import QuantumImmanantPetz.BosonCosets
public import QuantumImmanantPetz.SectorOptics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A swap between distinct ports gives a Gram form after summing
over the stabilizer. This proves the lower bound without choosing
coordinates for the incoming unit vectors. -/

open Equiv.Perm

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {i j : I} {s : Finset I}

def otherPorts (i j : I) := (univ.erase i).erase j

def contractedWord (v : I → X → ℂ) (i j : I) (g : Perm I) (w : ↥(otherPorts i j) → X) :=
  innerArray v v i (g⁻¹ j) * ∏ k : ↥(otherPorts i j), v (g⁻¹ k) (w k)

omit [Fintype I] [DecidableEq I] in
theorem inner_swap (v : I → X → ℂ) (i j : I) :
    star (innerArray v v i j) = innerArray v v j i := by
  simp only [innerArray,Matrix.of_apply,star_sum,star_mul,star_star]

theorem port_pair (v : I → X → ℂ) (hij : j ≠ i) {g h : Perm I} (hg : g i = i) (hh : h i = i) :
    term (innerArray v v) (g⁻¹ * swap i j * h) =
      ∑ w, star (contractedWord v i j h w) * contractedWord v i j g w := by
  let M := innerArray v v
  have e : term M (g⁻¹ * swap i j * h) =
      M i (g⁻¹ j) * (M (h⁻¹ j) i * ∏ k ∈ otherPorts i j, M (h⁻¹ k) (g⁻¹ k)) := by
    have z := relative_product M h⁻¹ (g⁻¹ * swap i j)
    rw [inv_inv] at z
    have he : g⁻¹ i = i := by rw [Perm.inv_def,symm_apply_eq,hg]
    have hf : h⁻¹ i = i := by rw [Perm.inv_def,symm_apply_eq,hh]
    rw [← z,← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij,mem_univ j⟩),hf,Perm.mul_apply,
      swap_apply_left,Perm.mul_apply,swap_apply_right,he]
    refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl ?_))
    intro k hk
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1
      (mem_erase.mp hk).1]
  rw [e,prod_subtype (otherPorts i j) (p := fun k => k ∈ otherPorts i j) (fun _ => Iff.rfl)]
  have ep : (∏ k : ↥(otherPorts i j), M (h⁻¹ k) (g⁻¹ k)) =
      ∑ w : ↥(otherPorts i j) → X, ∏ k, star (v (h⁻¹ k.val) (w k))*v (g⁻¹ k.val) (w k) :=
    Fintype.prod_sum (fun (k : ↥(otherPorts i j)) x => star (v (h⁻¹ k.val) x)*v (g⁻¹ k.val) x)
  rw [ep,mul_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [prod_mul_distrib,contractedWord,contractedWord,star_mul,inner_swap,star_prod]
  unfold M
  ring

theorem moving_mass (v : I → X → ℂ) (hi : i ∈ s) :
    0 ≤ (∑ k ∈ movingPort s i, term (innerArray v v) k).re := by
  let K := pinnedPerms (s.erase i)
  let f := term (innerArray v v)
  have hK : K.Nonempty := ⟨1,pinned_iff.mpr (by simp)⟩
  have e : (K.card : ℂ) * (∑ k ∈ movingPort s i, f k) =
      ∑ j ∈ s.erase i, ∑ g ∈ K, ∑ h ∈ K, f (g⁻¹ * swap i j * h) := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hg => port_cosets hi hg f
  apply le_of_mul_le_mul_left _ (show 0 < (K.card : ℝ) from by exact_mod_cast card_pos.mpr hK)
  rw [mul_zero,← Complex.re_ofReal_mul,Complex.ofReal_natCast]
  rw [e,Complex.re_sum]
  apply sum_nonneg
  intro j hj
  let a := contractedWord v i j
  have ev : (∑ g ∈ K, ∑ h ∈ K, f (g⁻¹ * swap i j * h)) =
      ∑ w, star (∑ h ∈ K, a h w) * (∑ g ∈ K, a g w) := by
    simp only [star_sum,mul_sum]
    rw [sum_comm (s := univ) (t := K)]
    apply sum_congr rfl
    intro g hg
    simp_rw [sum_mul]
    rw [sum_comm (s := univ) (t := K)]
    exact sum_congr rfl fun h hh => port_pair v (mem_erase.mp hj).1
      (pinned_erase.mp hg).2 (pinned_erase.mp hh).2
  rw [ev,Complex.re_sum]
  apply sum_nonneg
  intro w _
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem pinned_lower (v : I → X → ℂ) (s : Finset I) :
    (term (innerArray v v) 1).re ≤ (∑ g ∈ pinnedPerms s, term (innerArray v v) g).re := by
  induction s using Finset.induction_on with
  | empty =>
    have h : pinnedPerms (∅ : Finset I) = {1} := by
      ext g
      rw [pinned_iff,subset_empty,mem_singleton,support_eq_empty_iff]
    rw [h,sum_singleton]
  | @insert i s hi ih =>
    have k := moving_mass v (mem_insert_self i s)
    rw [port_decomposition _ i,erase_insert hi,Complex.add_re]
    exact ih.trans (le_add_of_nonneg_right k)

theorem gram_permanent_lower (v : I → X → ℂ) :
    (term (innerArray v v) 1).re ≤ (innerArray v v).permanent.re := by
  have h : pinnedPerms (univ : Finset I) = univ := by
    ext g
    rw [pinned_iff]
    exact iff_of_true (subset_univ _) (mem_univ _)
  rw [permanent_sum,← h]
  exact pinned_lower v univ

end QuantumImmanantPetz
