module

public import QuantumImmanantPetz.CharacterDegree

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)} {N : Subgroup G}

def indicatorN (N : Subgroup G) (g : G) : ℝ := if g ∈ N then 1 else 0

theorem indicatorN_sum (N : Subgroup G) :
    ∑ g, indicatorN N g = (Fintype.card N : ℝ) := by
  have e : ∑ g, indicatorN N g = ∑ _ : N, (1:ℝ) := by
    apply Finset.sum_congr_set (N : Set G)
    · intro g hg
      exact ite_eq_left hg
    · intro g hg
      exact ite_eq_right hg
  rw [e, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem normal_mean_zero (h : irreducible U) (hN : N.Normal) (hn : ∃ g ∈ N, U g ≠ 1) :
    ∑ g, charReal U g * indicatorN N g = 0 := by
  let f := fun g => (indicatorN N g : ℂ)
  have hc (g k : G) : f (g*k) = f (k*g) := by
    unfold f indicatorN
    rw [hN.mem_comm_iff]
  let A := ∑ g, f g • (U g).val
  obtain ⟨z,hz⟩ := scalar_commutant h (central_commutes U f hc)
  change A = z • (1 : Matrix D D ℂ) at hz
  obtain ⟨a,ha,hu⟩ := hn
  have he : (U a).val * A = A := by
    unfold A
    rw [Matrix.mul_sum, ← (Group.mulLeft_bijective a).sum_comp (fun g => f g • (U g).val)]
    refine sum_congr rfl fun g _ => ?_
    have e : f (a*g) = f g := by
      unfold f indicatorN
      rw [N.mul_mem_cancel_left ha]
    rw [Matrix.mul_smul, e, map_mul]
    rfl
  rw [hz, Matrix.mul_smul, Matrix.mul_one] at he
  have e : z = 0 := by
    by_contra hne
    exact hu (Subtype.ext (smul_right_injective _ hne he))
  have hs : (∑ g, f g * character U g) = 0 := by
    have ht := congrArg Matrix.trace hz
    unfold A at ht
    rw [e,zero_smul,Matrix.trace_sum,Matrix.trace_zero] at ht
    simp only [Matrix.trace_smul,smul_eq_mul] at ht
    simp only [character, ← mul_div_assoc, ← sum_div, ht, zero_div]
  have hr := congrArg Complex.re hs
  simp only [Complex.re_sum, f, Complex.re_ofReal_mul, Complex.zero_re] at hr
  simpa only [charReal,mul_comm] using hr

omit [Nonempty D] in
theorem normal_card_pos (hn : ∃ g ∈ N, U g ≠ 1) : 0 < (Fintype.card N : ℝ) - 1 := by
  obtain ⟨g,hg,hu⟩ := hn
  have he : (⟨g,hg⟩ : N) ≠ 1 := by
    intro h
    have e : g = 1 := congrArg Subtype.val h
    exact hu (by rw [e,map_one])
  have ht : 1 < Fintype.card N := Fintype.one_lt_card_iff.mpr ⟨_,_,he⟩
  exact sub_pos.mpr (by exact_mod_cast ht)

def normalVector (N : Subgroup G) (g : G) : ℝ :=
  (if g = 1 then (Fintype.card N : ℝ) else 0) - indicatorN N g

theorem normal_vector_sq (N : Subgroup G) :
    ∑ g, normalVector N g ^ 2 = (Fintype.card N : ℝ) * (Fintype.card N - 1 : ℝ) := by
  let n : ℝ := Fintype.card N
  have e (g : G) : normalVector N g ^ 2 =
      (if g = 1 then n^2-2*n else 0) + indicatorN N g := by
    unfold normalVector
    by_cases h : g = 1
    · subst g
      simp only [↓reduceIte,indicatorN,ite_eq_left N.one_mem]
      unfold n
      ring
    · rw [ite_eq_right h,ite_eq_right h]
      unfold indicatorN
      split <;> norm_num
  simp_rw [e]
  rw [sum_add_distrib, indicatorN_sum]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  unfold n
  ring

theorem normal_vector_inner (h : irreducible U) (hN : N.Normal) (hn : ∃ g ∈ N, U g ≠ 1) :
    ∑ g, charReal U g * normalVector N g = (Fintype.card N : ℝ) := by
  simp only [normalVector, mul_sub, sum_sub_distrib, normal_mean_zero h hN hn, sub_zero]
  simp [mul_ite,charReal_one]

theorem normal_vector_of_degree (h : irreducible U) (hN : N.Normal) (hn : ∃ g ∈ N, U g ≠ 1)
    (he : (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2)) (g : G) :
    ((Fintype.card N : ℝ)-1) * charReal U g = normalVector N g := by
  let n : ℝ := Fintype.card N
  let c := realMultiplicity U * (Fintype.card D : ℝ)^2
  have hc : 0 < c := by unfold c realMultiplicity; split <;> positivity
  have eq : (n-1) * ∑ k, charReal U k ^ 2 = n := by
    apply mul_right_cancel₀ hc.ne'
    unfold c
    rw [mul_assoc,degree_identity h,mul_comm]
    exact he
  let d := fun k => (n-1) * charReal U k - normalVector N k
  have hs : ∑ k, d k ^ 2 = 0 := by
    have ed (k : G) : d k ^ 2 = (n-1)^2 * charReal U k ^ 2 -
        (2*(n-1))*(charReal U k * normalVector N k) + normalVector N k ^ 2 := by
      unfold d
      ring
    simp_rw [ed]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, normal_vector_inner h hN hn,
      normal_vector_sq]
    change (n-1)^2 * _ - 2*(n-1)*n + n*(n-1) = 0
    rw [sq, mul_assoc, eq]
    ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d k))).mp hs g (mem_univ _)))

end QuantumImmanantPetz
