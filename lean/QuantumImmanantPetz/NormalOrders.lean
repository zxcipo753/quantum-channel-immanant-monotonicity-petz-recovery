module

public import QuantumImmanantPetz.Exceptional

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The function assigning an element its order is central and
invariant under inversion. Convolution with the real character turns
its restriction to the support into an affine function of that same
character. In particular it is constant away from the identity. -/

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)} {N : Subgroup G}

theorem real_character_translate (hu : irreducible U) (f : G → ℝ)
    (hf : ∀ g k, f (g*k) = f (k*g)) (hi : ∀ g, f g⁻¹ = f g) (x : G) :
    ∑ g, f g * charReal U (g*x) = (∑ g, f g * charReal U g) * charReal U x := by
  let z := ∑ g, (f g : ℂ) * character U g
  have ez : z = star z := by
    calc
      _ = ∑ g, (f g : ℂ) * character U g⁻¹ := by
        unfold z
        rw [← Equiv.sum_comp (Equiv.inv G) (fun g => (f g : ℂ) * character U g)]
        exact sum_congr rfl fun g _ => by rw [Equiv.inv_apply,hi]
      _ = _ := by
        simp only [z,character_inv,Complex.star_def,map_sum,map_mul,Complex.conj_ofReal]
  have him : z.im = 0 := by
    have p := congrArg Complex.im ez
    rw [Complex.star_def,Complex.conj_im] at p
    linarith
  have e := congrArg Complex.re (character_translate hu (fun g => (f g : ℂ))
    (fun g k => congrArg Complex.ofReal (hf g k)) x)
  change (∑ g, (f g : ℂ) * character U (g*x)).re = (z * character U x).re at e
  rw [Complex.mul_re,him,zero_mul,sub_zero] at e
  simpa only [z,Complex.re_sum,Complex.re_ofReal_mul,charReal] using e

theorem order_on_support (hu : irreducible U) (hN : N.Normal)
    (hmem : ∀ g, g ∈ N ↔ charReal U g ≠ 0)
    {m : ℝ} (hm : m < 0)
    (hv : ∀ g, g ≠ 1 → charReal U g = 0 ∨ charReal U g = m)
    {x y : G} (hx : x ∈ N) (hy : y ∈ N) (hx' : x ≠ 1) (hy' : y ≠ 1) :
    orderOf x = orderOf y := by
  let f := fun g : G => if g ∈ N then (orderOf g : ℝ) else 0
  have hf (g k : G) : f (g*k) = f (k*g) := by
    have e : orderOf (g*k) = orderOf (k*g) := SemiconjBy.orderOf_eq k (mul_assoc k g k).symm
    unfold f
    rw [hN.mem_comm_iff,e]
  have hi (g : G) : f g⁻¹ = f g := by
    unfold f
    rw [N.inv_mem_iff,orderOf_inv]
  have hd {a : G} (ha : a ∈ N) (hn : a ≠ 1) : charReal U a = m :=
    (hv a hn).resolve_left ((hmem a).mp ha)
  have he {a : G} (ha : a ∈ N) (hn : a ≠ 1) :
      (1-m) * (orderOf a : ℝ) + m * (∑ g, f g) =
        (∑ g, f g * charReal U g) * m := by
    have e (g : G) : f g * charReal U (g*a) =
        (if g = a⁻¹ then (1-m)*f a⁻¹ else 0) + m*f g := by
      by_cases h : g = a⁻¹
      · subst g
        rw [ite_eq_left rfl,inv_mul_cancel,charReal_one]
        ring
      rw [ite_eq_right h,zero_add]
      by_cases hg : g ∈ N
      · rw [hd (N.mul_mem hg ha) (mt mul_eq_one_iff_eq_inv.mp h),mul_comm]
      · rw [show f g = 0 from ite_eq_right hg,zero_mul,mul_zero]
    have z := real_character_translate hu f hf hi a
    simp_rw [e] at z
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _),hi,
      show f a = _ from (ite_eq_left ha : f a = (orderOf a : ℝ)),hd ha hn] at z
    exact z
  have z := add_right_cancel ((he hx hx').trans (he hy hy').symm)
  have p : (orderOf x : ℝ) = orderOf y := mul_left_cancel₀ (by linarith : 1-m ≠ 0) z
  exact_mod_cast p

theorem elementary_support (hu : irreducible U) (hn : ¬∀ g, U g = 1)
    (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) :
    ∃ (N : Subgroup G) (p : ℕ), N.Normal ∧ p.Prime ∧ (∃ x ∈ N, x ≠ 1) ∧
      (∀ x, x ∈ N ↔ charReal U x ≠ 0) ∧ (∀ x : N, x^p = 1) ∧
      (∀ x y : N, x*y = y*x) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K := by
  obtain ⟨N,hN,hnt,hmem,hmin⟩ := least_normal hu hn hs
  obtain ⟨m,hm,_,hv⟩ := flat_support hu hn hs
  have : N.Normal := hN
  have : Nontrivial N := by
    obtain ⟨x,hx,hx'⟩ := hnt
    exact ⟨⟨⟨x,hx⟩,1,fun e => hx' (congrArg Subtype.val e)⟩⟩
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α := N)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card p hdiv
  have he (x : N) : x^p = 1 := by
    by_cases hx : x = 1
    · rw [hx,one_pow]
    have h₁ : (x:G) ≠ 1 := fun e => hx (Subtype.ext e)
    have h₂ : (a:G) ≠ 1 := fun e => hp.ne_one (ha.symm.trans
      (orderOf_eq_one_iff.mpr (Subtype.ext e)))
    have eq := order_on_support hu hN hmem hm hv x.property a.property h₁ h₂
    have hsub (k : N) : orderOf (k:G) = orderOf k :=
      orderOf_injective N.subtype Subtype.val_injective k
    rw [hsub,hsub,ha] at eq
    rw [← eq,pow_orderOf_eq_one]
  have hpg : IsPGroup p N := fun x => ⟨1,by rw [pow_one,he]⟩
  have : Nontrivial (Subgroup.center N) := hpg.center_nontrivial
  let Z := (Subgroup.center N).map N.subtype
  have hz : ∃ k ∈ Z, k ≠ 1 := by
    obtain ⟨a,ha⟩ := exists_ne (1 : Subgroup.center N)
    exact ⟨(a.val:G),⟨a.val,a.property,rfl⟩,fun h => ha (Subtype.ext (Subtype.ext h))⟩
  have hz' : N ≤ Z := hmin Z inferInstance hz
  refine ⟨N,p,hN,hp,hnt,hmem,he,?_,hmin⟩
  intro x y
  obtain ⟨v,hv,he⟩ := hz' y.property
  have eq : v = y := Subtype.ext he
  subst v
  exact Subgroup.mem_center_iff.mp hv x

end QuantumImmanantPetz
