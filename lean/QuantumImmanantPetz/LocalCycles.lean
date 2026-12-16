module

public import QuantumImmanantPetz.PathDirection

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open Filter Topology

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    {H : Subgroup (Perm I)} {U : Set (Matrix I I ℝ)} {w : H → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem segment_continuous (A B : Matrix I I ℝ) :
    Continuous (segmentArray A B) := by
  apply continuous_matrix
  intro i j
  exact continuous_iff_continuousAt.mpr fun t => (segment_derivative A B i j t).continuousAt

omit [Fintype I] [DecidableEq I] in
theorem segment_event (hU : IsOpen U) {M : Matrix I I ℝ} (hM : M ∈ U) (B : Matrix I I ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), segmentArray M B t ∈ U := by
  exact ((segment_continuous M B).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (hU.mem_nhds (by rwa [segment_start]))

theorem local_derivative_compare (w : H → ℝ) (M A B : Matrix I I ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), polynomial w (segmentArray M B t) ≤
        polynomial w (segmentArray M A t)) :
    direction w M (B-A) ≤ 0 := by
  have d := (polynomial_derivative w M B 0).sub (polynomial_derivative w M A 0)
  rw [segment_start,segment_start] at d
  have hd : direction w M (B-A) = direction w M (B-M) - direction w M (A-M) := by
    simp only [direction, ← sum_sub_distrib, ← mul_sub, Matrix.sub_apply, sub_sub_sub_cancel_right]
  rw [hd]
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,h] with t ht he
  simp only [Pi.sub_apply,zero_add,segment_start,sub_self,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr he)

def localClassical (w : H → ℝ) (U : Set (Matrix I I ℝ)) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix I X ℝ) (T : Matrix X X ℝ),
    Stoch P → Stoch T → overlaps (1/2) P ∈ U → overlaps (1/2) (P*T) ∈ U →
    polynomial w (overlaps (1/2) (P*T)) ≤ polynomial w (overlaps (1/2) P)

theorem local_half_sign [DecidableEq X] (hU : IsOpen U) (hl : localClassical w U)
    {P : Matrix I X ℝ} (hp : Stoch P) (hm : overlaps (1/2) P ∈ U) :
    localSigns (1/2) w (overlaps (1/2) P) := by
  have ha : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  apply signs_of_moves ha
  intro i j _ u hu
  have hv := move_stoch i j hu
  have h₀ : Stoch (Matrix.of (atom (I := I))) := fun k => atom_law k
  have e₀ : overlaps (1/2) (Matrix.of (atom (I := I))) = Matrix.of atom :=
    Matrix.ext fun k l => atom_overlap ha.1 ha.2 k l
  apply local_derivative_compare
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    segment_event hU hm (Matrix.of atom),segment_event hU hm (overlaps (1/2) (pairMove i j u))]
    with t ht h₁ h₂
  obtain ⟨R,hR,e⟩ := split_move P hv t
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have z := hl _ _ R (split_stoch hp h₀ ht') hR
  rw [e,split_overlaps hp hv ht',split_overlaps hp h₀ ht',e₀] at z
  exact z h₁ h₂

theorem tiny_path (hU : IsOpen U) (h₀ : Matrix.of (atom (I := I)) ∈ U)
    (c : Perm I) (i : I) :
    ∃ P : Matrix I (I ⊕ (I × I)) ℝ, Stoch P ∧ overlaps (1/2) P ∈ U ∧
      hasGraph (1/2) P (openPath c i (c i)) := by
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨Q,hq,hg⟩ := realize_graph h.1 h.2 (openPath_symm c i (c i))
  have hp : Stoch (Matrix.of (atom (I := I))) := fun k => atom_law k
  have e : overlaps (1/2) (Matrix.of (atom (I := I))) = Matrix.of atom :=
    Matrix.ext fun k l => atom_overlap h.1 h.2 k l
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨t, ht, he⟩ := (h1.and (segment_event hU h₀ (overlaps (1/2) Q))).exists
  have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  refine ⟨_,split_stoch hp hq hu,by rwa [split_overlaps hp hq hu,e],?_⟩
  intro x y hxy
  rw [split_overlaps hp hq hu,e,segmentArray,Matrix.of_apply,Matrix.of_apply,
    show atom x y = 0 from ite_eq_right hxy,mul_zero,zero_add, mul_pos_iff_of_pos_left ht.1]
  exact hg x y hxy

theorem symmetric_cycle_sign (hU : IsOpen U) (h₀ : Matrix.of (atom (I := I)) ∈ U)
    (hl : localClassical w U) (hs : ∀ g, w g⁻¹ = w g)
    (c : H) (hc : c.val.IsCycle) (hn : 3 ≤ c.val.support.card) : w c ≤ 0 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show c.val.support ≠ ∅ from fun e => hc.ne_one (Perm.support_eq_empty_iff.mp e))
  have hi' := Perm.mem_support.mp hi
  obtain ⟨P,hp,hm,hg⟩ := tiny_path hU h₀ c.val i
  have hd (x : I) : overlaps (1/2) P x x = 1 := overlap_self _ (hp x)
  have hpos (x y : I) : 0 ≤ overlaps (1/2) P x y := overlap_nonneg _ (hp x) (hp y)
  obtain ⟨r,hr,er⟩ := path_derivative w hc hn c.property hi' hd hpos hg
  have hx : c.val⁻¹ (c.val i) = i := c.val.symm_apply_apply i
  have hi'' : c.val⁻¹ (c.val i) ≠ c.val i := by rw [hx]; exact hi'.symm
  have hn' : 3 ≤ (c.val⁻¹).support.card := by rwa [Perm.support_inv]
  have hg' : hasGraph (1/2) P (openPath c.val⁻¹ (c.val i) (c.val⁻¹ (c.val i))) := by
    rw [hx]
    exact fun x y he => (hg x y he).trans (openPath_reverse _ _ _ _ _).symm
  obtain ⟨s,hs',es⟩ := path_derivative w hc.inv hn' (H.inv_mem c.property) hi'' hd hpos hg'
  rw [hx] at es
  have e := local_half_sign hU hl hp hm i (c.val i) hi'.symm
  rw [ite_eq_left rfl,er,es] at e
  change w c * r + w c⁻¹ * s ≤ 0 at e
  rw [hs,← mul_add] at e
  exact nonpos_of_mul_nonpos_left e (add_pos hr hs')

end QuantumImmanantPetz
