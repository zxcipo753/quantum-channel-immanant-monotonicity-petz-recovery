module

public import QuantumImmanantPetz.PrimeSteps

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Four consecutive powers suffice. If the first two real parts
are nonpositive then the third is at least the negative of the first.
Equality forces the fourth power to have real part one. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem four_powers (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x) (g : H) :
    ¬∀ j : ℕ, j ≠ 0 → j ≤ 4 → charReal U (g^j) ≤ 0 := by
  intro h
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  have h₄ := h 4 (by decide) (by decide)
  rw [pow_one] at h₁
  have e : 2*charReal U g*charReal U (g^2) = charReal U (g^3) + charReal U g := by
    have he : g⁻¹*g^2 = g := by rw [pow_two,inv_mul_cancel_left]
    have h' := commuting_character hu hc g⁻¹ (g^2)
    rw [he,character_inv,Complex.star_def] at h'
    have h'' := congrArg Complex.re h'
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im] at h''
    rw [charReal,charReal,charReal,show g^3 = g*g^2 from pow_succ' g 2,commuting_character hu hc,
      Complex.mul_re]
    linarith
  have hz : charReal U g = 0 := by
    linarith only [h₁,h₃,e,mul_nonneg_of_nonpos_of_nonpos h₁ h₂]
  have hi : character U g⁻¹ = -character U g := by
    rw [character_inv,Complex.star_def]
    apply Complex.ext
    · rw [Complex.conj_re,Complex.neg_re,show (character U g).re = 0 from hz,neg_zero]
    · rw [Complex.conj_im,Complex.neg_im]
  have ht := commuting_character hu hc g⁻¹ g
  rw [hi,inv_mul_cancel,character_one,neg_mul] at ht
  have eq : character U (g^2) = -1 := by
    rw [pow_two,commuting_character hu hc]
    exact (neg_eq_iff_eq_neg.mp ht.symm)
  rw [charReal,show g^4 = (g^2)*(g^2) by rw [← pow_add],commuting_character hu hc,eq] at h₄
  norm_num at h₄

theorem abelian_prime_bound (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (p : ℕ) (hp : p.Prime) (hdiv : p ∣ Fintype.card H) : p ≤ 3 := by
  by_contra! hl
  have hp' : 4 < p := by
    have he : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card p hdiv
  let S := univ.filter fun g : H => g^p = 1 ∧ g ≠ 1
  have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,orderOf_eq_prime_iff.mp hx⟩⟩
  obtain ⟨g,hg,hmin⟩ := exists_min_image S (fun u => u.val.support.card) hs
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
  have hm : shortPrime p g := ⟨h₁,h₂,fun k hk hk' =>
    hmin k (mem_filter.mpr ⟨mem_univ _,hk,hk'⟩)⟩
  apply four_powers hu hc g
  exact fun n hn hn' => (hm.power hn (hn'.trans_lt hp')).nonpositive (by omega) hc ha hd

end QuantumImmanantPetz
