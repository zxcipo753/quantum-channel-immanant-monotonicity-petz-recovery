module

public import QuantumImmanantPetz.RegularCharacters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Complex class functions are detected by irreducible characters.
The two Hermitian parts are handled by the regular representation. -/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def complexRegular (f : G → ℂ) := ∑ g, f g • regularBlock g

theorem complex_at_unit (f : G → ℂ) (k : G) : complexRegular f k 1 = f k := by
  simp [complexRegular,Matrix.sum_apply,regularBlock]

theorem complex_regular_hermitian (f : G → ℂ) (hi : ∀ g, f g⁻¹ = star (f g)) :
    (complexRegular f).IsHermitian := by
  change (complexRegular f)ᴴ = complexRegular f
  rw [complexRegular,Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,regular_star]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => f g • regularBlock g)]
  exact sum_congr rfl fun g _ => by rw [Equiv.inv_apply,hi]

theorem detect_complex_eigen (f : G → ℂ) (hf : ∀ g k, f (g*k) = f (k*g))
    (hi : ∀ g, f g⁻¹ = star (f g)) (hn : complexRegular f ≠ 0) :
    ∃ (r : ℝ), r ≠ 0 ∧ ∃ W : Submodule ℂ (G → ℂ), W ≠ ⊥ ∧ stableSpace regularUnitary W ∧
      ∀ v ∈ W, complexRegular f *ᵥ v = (r : ℂ) • v := by
  have h := complex_regular_hermitian f hi
  have he : ∃ i, h.eigenvalues i ≠ 0 := by
    by_contra! he'
    exact hn (h.eigenvalues_eq_zero_iff.mp (funext he'))
  obtain ⟨i,hi'⟩ := he
  let r := h.eigenvalues i
  let T : Module.End ℂ (G → ℂ) := Matrix.toLin' (complexRegular f)
  have hs : (r:ℂ) ∈ spectrum ℂ T := by
    unfold T
    rw [Matrix.spectrum_toLin']
    exact spectrum.algebraMap_mem ℂ (h.eigenvalues_mem_spectrum_real i)
  let W := T.eigenspace (r:ℂ)
  have hw : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs)
  have hm (v : G → ℂ) : v ∈ W ↔ complexRegular f *ᵥ v = (r:ℂ) • v :=
    Module.End.mem_eigenspace_iff
  refine ⟨r,hi',W,hw,?_,fun v hv => (hm v).mp hv⟩
  intro g v hv
  have hc : complexRegular f * (regularUnitary g).val = (regularUnitary g).val * complexRegular f :=
    central_commutes regularUnitary f hf g
  rw [hm,Matrix.mulVec_mulVec,hc,← Matrix.mulVec_mulVec,(hm v).mp hv,Matrix.mulVec_smul]

omit [DecidableEq G] in
theorem hermitian_separation (f : G → ℂ) (hf : ∀ g k, f (g*k) = f (k*g))
    (hi : ∀ g, f g⁻¹ = star (f g))
    (he : ∀ n : ℕ, 0 < n → ∀ V : G →* unitary (Matrix (Fin n) (Fin n) ℂ),
      irreducible V → ∑ g, f g * character V g = 0) :
    ∀ g, f g = 0 := by
  intro g
  by_contra h
  have hn : complexRegular f ≠ 0 := by
    intro e
    have t := complex_at_unit f g
    rw [e,Matrix.zero_apply] at t
    exact h t.symm
  obtain ⟨r,hr,W,hw,hs,hv⟩ := detect_complex_eigen f hf hi hn
  obtain ⟨n,hp,V,Q,hV,hQ,hle,hc⟩ := irreducible_part hw hs
  have : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  let R := ∑ k, f k • (V k).val
  have hd : Q*R = complexRegular f * Q := by
    unfold R complexRegular
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun k _ => by rw [Matrix.mul_smul,Matrix.smul_mul,hc]; rfl
  have ht : complexRegular f * Q = (r:ℂ) • Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
    exact hv _ (hle ⟨x,rfl⟩)
  have hz : R = (r:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have e := congrArg (fun B => Qᴴ * B) (hd.trans ht)
    rwa [← Matrix.mul_assoc,hQ,Matrix.one_mul,Matrix.mul_smul,hQ] at e
  have hx := congrArg Matrix.trace hz
  simp only [R,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one] at hx
  have hn' : (Fintype.card (Fin n) : ℂ) ≠ 0 := by positivity
  have hz' : ∑ g, f g * character V g = (r:ℂ) := by
    simp only [character,← mul_div_assoc,← sum_div,hx,mul_div_cancel_right₀ _ hn']
  exact Complex.ofReal_ne_zero.mpr hr (hz'.symm.trans (he n hp V hV))


omit [DecidableEq G] in
theorem central_complex_separation (f : G → ℂ) (hf : ∀ g k, f (g*k) = f (k*g))
    (he : ∀ n : ℕ, 0 < n → ∀ V : G →* unitary (Matrix (Fin n) (Fin n) ℂ),
      irreducible V → ∑ g, f g * character V g = 0) :
    ∀ g, f g = 0 := by
  let F := fun g : G => star (f g⁻¹)
  have hF (g k : G) : F (g*k) = F (k*g) := by
    rw [show F (g*k) = star (f (g*k)⁻¹) from rfl,mul_inv_rev,hf]
    simp only [F,mul_inv_rev]
  have hz (n : ℕ) (hn : 0 < n) (V : G →* unitary (Matrix (Fin n) (Fin n) ℂ))
      (h : irreducible V) : ∑ g, F g * character V g = 0 := by
    have e := congrArg star (he n hn V h)
    rw [star_zero,star_sum] at e
    rw [← Equiv.sum_comp (Equiv.inv G) (fun g => F g * character V g)]
    simpa only [F,Equiv.inv_apply,inv_inv,character_inv,star_mul'] using e
  have ha := hermitian_separation (fun g => f g + F g)
    (fun g k => by rw [hf,hF])
    (fun g => by simp only [F,inv_inv,star_add,star_star,add_comm])
    (fun n hn V h => by simp only [add_mul,sum_add_distrib,he n hn V h,hz n hn V h,add_zero])
  have hb := hermitian_separation (fun g => Complex.I * (f g - F g))
    (fun g k => by rw [hf,hF])
    (fun g => by
      simp only [F,inv_inv,star_mul',star_sub,star_star,show star Complex.I = -Complex.I from
        Complex.conj_I]
      ring)
    (fun n hn V h => by
      simp only [mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,he n hn V h,hz n hn V h,sub_zero,
        mul_zero])
  intro g
  have e := (mul_eq_zero.mp (hb g)).resolve_left Complex.I_ne_zero
  linear_combination (ha g + e) / 2

end QuantumImmanantPetz
