module

public import QuantumImmanantPetz.IrreduciblePart

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A central, inverse-invariant real function is determined by its
pairings with the real parts of the normalized irreducible characters.
Use a nonzero eigenvalue of its regular convolution operator. -/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def regularBlock (g : G) : Matrix G G ℂ :=
  Matrix.of fun i j => if i = g*j then 1 else 0

theorem regular_one (G : Type) [Group G] [DecidableEq G] :
    regularBlock (1:G) = 1 := by
  ext i j
  simp [regularBlock,Matrix.one_apply]

theorem regular_mul (g h : G) : regularBlock (g*h) = regularBlock g * regularBlock h := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single_of_mem (h*j) (mem_univ _)]
  · simp [regularBlock,mul_assoc]
  · intro k _ hk
    rw [show regularBlock h k j = 0 from ite_eq_right hk,mul_zero]

omit [Fintype G] in
theorem regular_star (g : G) : (regularBlock g)ᴴ = regularBlock g⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply,regularBlock,regularBlock,Matrix.of_apply,Matrix.of_apply]
  by_cases h : j = g*i
  · rw [ite_eq_left h,ite_eq_left (show i = g⁻¹*j by rw [h,inv_mul_cancel_left]),star_one]
  · rw [ite_eq_right h,ite_eq_right (show i ≠ g⁻¹*j from fun e =>
      h (by rw [e,mul_inv_cancel_left])),star_zero]

def regularUnitary : G →* unitary (Matrix G G ℂ) where
  toFun g := ⟨regularBlock g,by
    change (regularBlock g)ᴴ * regularBlock g = 1 ∧ regularBlock g * (regularBlock g)ᴴ = 1
    rw [regular_star,← regular_mul,← regular_mul,inv_mul_cancel,mul_inv_cancel,regular_one]
    exact ⟨rfl,rfl⟩⟩
  map_one' := Subtype.ext (regular_one G)
  map_mul' g h := Subtype.ext (regular_mul g h)

def regularSum (f : G → ℝ) := ∑ g, (f g : ℂ) • regularBlock g

theorem regular_at_unit (f : G → ℝ) (k : G) : regularSum f k 1 = (f k : ℂ) := by
  simp [regularSum,Matrix.sum_apply,regularBlock]

theorem regular_hermitian (f : G → ℝ) (hi : ∀ g, f g⁻¹ = f g) :
    (regularSum f).IsHermitian := by
  change (regularSum f)ᴴ = regularSum f
  rw [regularSum,Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,regular_star]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => (f g : ℂ) • regularBlock g)]
  exact sum_congr rfl fun g _ => by rw [Equiv.inv_apply,hi]

theorem detect_eigenvalue (f : G → ℝ) (hf : ∀ g k, f (g*k) = f (k*g))
    (hi : ∀ g, f g⁻¹ = f g) (hn : regularSum f ≠ 0) :
    ∃ (r : ℝ), r ≠ 0 ∧ ∃ W : Submodule ℂ (G → ℂ), W ≠ ⊥ ∧ stableSpace regularUnitary W ∧
      ∀ v ∈ W, regularSum f *ᵥ v = (r : ℂ) • v := by
  have h := regular_hermitian f hi
  have he : ∃ i, h.eigenvalues i ≠ 0 := by
    by_contra! he'
    exact hn (h.eigenvalues_eq_zero_iff.mp (funext he'))
  obtain ⟨i,hi'⟩ := he
  let r := h.eigenvalues i
  let T : Module.End ℂ (G → ℂ) := Matrix.toLin' (regularSum f)
  have hs : (r:ℂ) ∈ spectrum ℂ T := by
    unfold T
    rw [Matrix.spectrum_toLin']
    exact spectrum.algebraMap_mem ℂ (h.eigenvalues_mem_spectrum_real i)
  let W := T.eigenspace (r:ℂ)
  have hw : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs)
  have hm (v : G → ℂ) : v ∈ W ↔ regularSum f *ᵥ v = (r:ℂ) • v :=
    Module.End.mem_eigenspace_iff
  refine ⟨r,hi',W,hw,?_,fun v hv => (hm v).mp hv⟩
  intro g v hv
  have hc : regularSum f * (regularUnitary g).val = (regularUnitary g).val * regularSum f :=
    central_commutes regularUnitary (fun g => (f g : ℂ))
      (fun g k => congrArg Complex.ofReal (hf g k)) g
  rw [hm,Matrix.mulVec_mulVec,hc,← Matrix.mulVec_mulVec,(hm v).mp hv,Matrix.mulVec_smul]

omit [DecidableEq G] in
theorem trace_scalar_average {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (V : G →* unitary (Matrix D D ℂ)) (f : G → ℝ) (r : ℝ)
    (h : (∑ g, (f g : ℂ) • (V g).val) = (r:ℂ) • (1 : Matrix D D ℂ)) :
    ∑ g, f g * charReal V g = r := by
  have he := congrArg Matrix.trace h
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one] at he
  have hn : (Fintype.card D : ℂ) ≠ 0 := by positivity
  have hz : (∑ g, (f g : ℂ) * character V g) = (r:ℂ) := by
    simp only [character,← mul_div_assoc,← sum_div,he,mul_div_cancel_right₀ _ hn]
  simpa only [Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re,charReal] using
    congrArg Complex.re hz

omit [DecidableEq G] in
theorem central_separation (f : G → ℝ) (hf : ∀ g k, f (g*k) = f (k*g))
    (hi : ∀ g, f g⁻¹ = f g)
    (he : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
      (V : G →* unitary (Matrix D D ℂ)), irreducible V → ∑ g, f g * charReal V g = 0) :
    ∀ g, f g = 0 := by
  intro g
  by_contra h
  have hn : regularSum f ≠ 0 := by
    intro e
    have t := regular_at_unit f g
    rw [e,Matrix.zero_apply] at t
    exact Complex.ofReal_ne_zero.mpr h t.symm
  obtain ⟨r,hr,W,hw,hs,hv⟩ := detect_eigenvalue f hf hi hn
  obtain ⟨n,hp,V,Q,hV,hQ,hle,hc⟩ := irreducible_part hw hs
  have : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  let R := ∑ k, (f k : ℂ) • (V k).val
  have hd : Q*R = regularSum f * Q := by
    unfold R regularSum
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun k _ => by rw [Matrix.mul_smul,Matrix.smul_mul,hc]; rfl
  have ht : regularSum f * Q = (r:ℂ) • Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
    exact hv _ (hle ⟨x,rfl⟩)
  have hz : R = (r:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have e := congrArg (fun B => Qᴴ * B) (hd.trans ht)
    rwa [← Matrix.mul_assoc,hQ,Matrix.one_mul,Matrix.mul_smul,hQ] at e
  exact hr ((trace_scalar_average V f r hz).symm.trans (he _ V hV))

end QuantumImmanantPetz
