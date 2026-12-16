module

public import QuantumImmanantPetz.InverseSign

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I] {u : Matrix I I ℂ} {s : I → ℝ}

theorem inverse_necessary (hu : u.IsHermitian) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (h : universalInverse s u) : phaseCondition (-1) u := by
  intro c hc hn
  by_contra! hneg
  let g : (⊤ : Subgroup (Perm I)) := ⟨c,Subgroup.mem_top c⟩
  obtain ⟨i,hi⟩ := hc.nonempty_support
  have hi' := Perm.mem_support.mp hi
  obtain ⟨P,hp,hm,hg⟩ := tiny_path (safe_open u) (safe_atom u) c i
  apply inverse_pair_exclusion hu hs h hp hm i (c i)
  intro z hz
  let w := inverseCoeff u z
  have hw : 0 < w g := inverseCoeff_pos hz hc hneg
  have hd (x : I) : overlaps (1/2) P x x = 1 := overlap_self _ (hp x)
  have hpos (x y : I) : 0 ≤ overlaps (1/2) P x y := overlap_nonneg _ (hp x) (hp y)
  obtain ⟨r,hr,er⟩ := path_derivative w hc hn g.property hi' hd hpos hg
  have hx : c⁻¹ (c i) = i := c.symm_apply_apply i
  have hi'' : c⁻¹ (c i) ≠ c i := by rw [hx]; exact hi'.symm
  have hn' : 3 ≤ (c⁻¹).support.card := by rwa [Perm.support_inv]
  have hg' : hasGraph (1/2) P (openPath c⁻¹ (c i) (c⁻¹ (c i))) := by
    rw [hx]
    exact fun x y he => (hg x y he).trans (openPath_reverse _ _ _ _ _).symm
  obtain ⟨v,hv,ev⟩ := path_derivative w hc.inv hn' (Subgroup.mem_top _) hi'' hd hpos hg'
  rw [hx] at ev
  rw [move_direction (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
    (Set.right_mem_Icc.mpr zero_le_one) hi'.symm,Real.one_rpow,Real.one_rpow,mul_one,mul_one,er,ev]
  change 0 < w g * r + w g⁻¹ * v
  have he : w g⁻¹ = w g := inverseCoeff_inv hu z g
  rw [he]
  exact add_pos (mul_pos hw hr) (mul_pos hw hv)

theorem inverse_phase_iff (hu : u.IsHermitian) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1) :
    universalInverse s u ↔ phaseCondition (-1) u := by
  refine ⟨inverse_necessary hu hs,?_⟩
  intro h X Y E _ _ _ _ _ ρ V hr _ hv A B hc hd
  have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
  have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
  exact (inverse_growth hu h hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) hc hd (fun i => (hs i).1)).1

theorem inverse_exact {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype E] {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (hu : u.IsHermitian) (hp : phaseCondition (-1) u) (hs : ∀ i, 0 < s i)
    (hc : (covariance u (quantumArray (1/2) ρ)).PosSemidef)
    (hd : (covariance u (quantumArray (1/2) (outputs V ρ))).PosSemidef)
    (ho : ∀ i j, u i j = 0 → quantumArray (1/2) ρ i j = quantumArray (1/2) (outputs V ρ) i j)
    (hf : inverseMoment s u (quantumArray (1/2) ρ) ≠ ∞) :
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    inverseMoment s u A ≤ inverseMoment s u B ∧
    (inverseMoment s u A = inverseMoment s u B ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  intro A B
  have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
  have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
  have hm : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have e := inverse_growth hu hp hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv hm) hc hd hs
  refine ⟨e.1,?_⟩
  constructor
  · intro he
    apply quantum_decoder x hr hv hm
    ext i j
    by_cases hij : i = j
    · subst j
      change qOverlap (1/2) (ρ i) (ρ i) = qOverlap (1/2) (push V (ρ i)) (push V (ρ i))
      rw [qOverlap_self (hr i),qOverlap_self (push_psd V (hr i)),push_trace hv]
    by_cases hk : u i j = 0
    · exact ho i j hk
    exact (quantum_dpi (hr i) (hr j) hv hm).eq_or_lt.resolve_right
      (fun hl => (e.2 hf i j hij hk hl).ne he)
  · rintro ⟨R,hR,he⟩
    exact congrArg (inverseMoment s u) (quantum_converse hr hv hR he hm)

end QuantumImmanantPetz
