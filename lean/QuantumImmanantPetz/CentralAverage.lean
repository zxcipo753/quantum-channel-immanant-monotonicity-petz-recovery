module

public import QuantumImmanantPetz.Characters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Schur's argument for the convolution of the real part of a
normalized unitary character. No classification of finite groups is needed. -/

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

theorem scalar_commutant (hir : irreducible U) {A : Matrix D D ℂ}
    (h : ∀ g, A * (U g).val = (U g).val * A) : ∃ z : ℂ, A = z • (1 : Matrix D D ℂ) := by
  let T : Module.End ℂ (D → ℂ) := Matrix.toLin' A
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  have he (v : D → ℂ) : v ∈ T.eigenspace z ↔ A *ᵥ v = z • v :=
    Module.End.mem_eigenspace_iff
  have ht : T.eigenspace z = ⊤ := by
    refine (hir _ ?_).resolve_left ((Module.End.hasEigenvalue_iff).mp hz)
    intro g v hv
    rw [he, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, (he v).mp hv, Matrix.mulVec_smul]
  refine ⟨z, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (he v).mp (by rw [ht]; exact Submodule.mem_top)

def charReal (U : G →* unitary (Matrix D D ℂ)) (g : G) := (character U g).re

theorem charReal_one (U : G →* unitary (Matrix D D ℂ)) : charReal U 1 = 1 := by
  rw [charReal,character_one,Complex.one_re]

omit [Nonempty D] in
theorem charReal_inv (U : G →* unitary (Matrix D D ℂ)) (g : G) : charReal U g⁻¹ = charReal U g := by
  rw [charReal,charReal,character_inv,Complex.star_def,Complex.conj_re]

omit [Nonempty D] in
theorem character_cycle (U : G →* unitary (Matrix D D ℂ)) (g h : G) :
    character U (g*h) = character U (h*g) := by
  rw [character,character,map_mul,map_mul]
  change ((U g).val * (U h).val).trace / _ = ((U h).val * (U g).val).trace / _
  rw [Matrix.trace_mul_comm]

variable [Fintype G]

omit [Nonempty D] in
theorem charReal_sum (hir : irreducible U) (hn : ¬∀ g, U g = 1) :
    ∑ g, charReal U g = 0 := by
  unfold charReal
  rw [← Complex.re_sum,character_sum_zero U hir hn,Complex.zero_re]

omit [Nonempty D] in
theorem central_commutes (U : G →* unitary (Matrix D D ℂ)) (f : G → ℂ)
    (hc : ∀ g h, f (g*h) = f (h*g)) (h : G) :
    (∑ g, (f g : ℂ) • (U g).val) * (U h).val =
    (U h).val * ∑ g, (f g : ℂ) • (U g).val := by
  let L := fun g => (f g : ℂ) • (U (g*h)).val
  let R := fun g => (f g : ℂ) • (U (h*g)).val
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  change ∑ g, (f g : ℂ) • (U g * U h).val = ∑ g, (f g : ℂ) • (U h * U g).val
  simp_rw [← map_mul]
  change ∑ g, L g = ∑ g, R g
  rw [← (Group.mulLeft_bijective h).sum_comp L, ← (Group.mulRight_bijective h).sum_comp R]
  exact sum_congr rfl fun g _ => by unfold L R; rw [hc, mul_assoc]

theorem charReal_autocorrelation (hir : irreducible U) (h : G) :
    ∑ g, charReal U g * charReal U (g*h) = (∑ g, charReal U g ^ 2) * charReal U h := by
  let f := charReal U
  have hc (g k : G) : f (g*k) = f (k*g) := congrArg Complex.re (character_cycle U g k)
  obtain ⟨z,hz⟩ := scalar_commutant hir (central_commutes U (fun g => (f g : ℂ)) (fun g k => congrArg Complex.ofReal (hc g k)))
  have e (k : G) : ∑ g, (f g : ℂ) * character U (g*k) = z * character U k := by
    have h' := congrArg (fun M : Matrix D D ℂ => (M * (U k).val).trace / (Fintype.card D : ℂ)) hz
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, sum_mul] at h'
    unfold character
    simp only [map_mul, Submonoid.coe_mul, div_eq_mul_inv]
    simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv,
      mul_assoc] using h'
  have ez : z = star z := by
    have he : ∑ g, (f g : ℂ) * character U g = z := by
      simpa only [mul_one, character_one] using e 1
    calc
      z = ∑ g, (f g : ℂ) * character U g⁻¹ := by
        rw [← he, ← Equiv.sum_comp (Equiv.inv G) (fun g => (f g : ℂ) * character U g)]
        exact sum_congr rfl fun g _ => by rw [Equiv.inv_apply, show f g⁻¹ = f g from charReal_inv U g]
      _ = star (∑ g, (f g : ℂ) * character U g) := by
        simp only [character_inv,Complex.star_def,map_sum,map_mul,Complex.conj_ofReal]
      _ = star z := congrArg star he
  have hi : z.im = 0 := by
    have p := congrArg Complex.im ez
    rw [Complex.star_def,Complex.conj_im] at p
    linarith
  have r (k : G) : ∑ g, f g * f (g*k) = z.re * f k := by
    have p := congrArg Complex.re (e k)
    rw [Complex.re_sum,Complex.mul_re,hi,zero_mul,sub_zero] at p
    simp only [Complex.re_ofReal_mul] at p
    exact p
  have hm : (∑ g, f g ^ 2) = z.re := by
    have h1 : f 1 = 1 := charReal_one U
    simpa only [mul_one,h1,pow_two] using r 1
  exact (r h).trans (congrArg (· * f h) hm.symm)

end QuantumImmanantPetz
