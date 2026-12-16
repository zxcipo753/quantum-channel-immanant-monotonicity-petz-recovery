module

public import QuantumImmanantPetz.CharacterArithmetic

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Orbit reduction for the coefficient inequalities. Relabeling a
point of the cube changes only the tested edge. The pointwise form
of the weighted tests avoids any choice of ordering on the cube. -/

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype X] [DecidableEq X] {H : Subgroup (Perm I)} {c : H → ℝ}

theorem derivative_transport (k : H) (hc : ∀ g, c (k*g*k⁻¹) = c g)
    (M : Matrix I I ℝ) (i j : I) :
    arrowDerivative c (M.submatrix k.val k.val) i j =
      arrowDerivative c M (k.val i) (k.val j) := by
  let e := MulAut.conj k
  have he (g : H) (x : I) : (e g).val (k.val x) = k.val (g.val x) := by
    change (k.val * g.val * k.val⁻¹) (k.val x) = _
    rw [Perm.mul_apply,Perm.inv_def,symm_apply_apply,Perm.mul_apply]
  rw [arrowDerivative,arrowDerivative,← e.toEquiv.sum_comp (fun g : H =>
    if g.val (k.val i) = k.val j then c g * ∏ x ∈ univ.erase (k.val i), M x (g.val x) else 0)]
  refine sum_congr rfl fun g _ => ?_
  have eq : c (e.toEquiv g) = c g := hc g
  have h : (e.toEquiv g).val (k.val i) = k.val j ↔ g.val i = j :=
    by change (e g).val (k.val i) = _ ↔ _; rw [he,k.val.injective.eq_iff]
  simp only [h,eq]
  split
  next =>
    apply congrArg (c g * ·)
    refine prod_bij' (fun x _ => k.val x) (fun y _ => k.val.symm y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_erase.mpr ⟨k.val.injective.ne (mem_erase.mp hx).1,mem_univ _⟩
    · intro y hy
      exact mem_erase.mpr ⟨fun h' => (mem_erase.mp hy).1 (k.val.symm_apply_eq.mp h'),mem_univ _⟩
    · exact fun x _ => k.val.symm_apply_apply x
    · exact fun y _ => k.val.apply_symm_apply y
    · intro x _
      exact congrArg (M (k.val x)) (he g x).symm
  next => rfl

theorem edge_transport (a : ℝ) (k : H) (hc : ∀ g, c (k*g*k⁻¹) = c g)
    (M : Matrix I I ℝ) (i j : I) :
    edgeRow a c i j (M.submatrix k.val k.val) = edgeRow a c (k.val i) (k.val j) M := by
  rw [edgeRow,edgeRow,derivative_transport k hc,derivative_transport k hc]

def orbitCover (a : ℝ) (c : H → ℝ) (R : I → I → Prop) :=
  ∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
    (R (k.val i) (k.val j) ∨ (a = 1/2 ∧ R (k.val j) (k.val i)))

def orbitRows (R : I → I → Prop) (a : ℝ) (c : H → ℝ) (b : ℝ) (δ : ℕ → ℝ)
    (Z : ℕ → (J → ℝ) → Matrix I I ℝ) :=
  ∀ m : ℕ, 1 ≤ m → ∀ (u v : J → ℕ) (i j : I), i ≠ j → R i j →
    cubeRow u v (fun x => edgeRow a c i j (Z m x)) ≤ 2*Fintype.card I*b*δ m

def shiftCube (k : Perm I) (x : I × J → ℝ) := fun p : I × J => x (k p.1,p.2)

theorem orbit_restrict {R : I → I → Prop} {a : ℝ} (hR : orbitCover a c R)
    (b : ℝ) (δ : ℕ → ℝ) (Z : ℕ → (I × J → ℝ) → Matrix I I ℝ)
    (hz : ∀ m, Continuous (Z m))
    (he : ∀ m k x, Z m (shiftCube k x) = (Z m x).submatrix k k) :
    arithmeticTest a c b δ Z ↔ orbitRows R a c b δ Z := by
  refine ⟨fun h m hm u v i j hij _ => h m hm u v i j hij,?_⟩
  intro h m hm u v i j hij
  obtain ⟨k,hc,hr⟩ := hR i j hij
  refine (cube_row_iff ((row_continuous a c i j).comp (hz m)) _).mpr ?_ u v
  intro x hx
  let y := shiftCube k.val.symm x
  have hy : y ∈ rowCube (I × J) := ⟨fun _ => hx.1 _,fun _ => hx.2 _⟩
  have ey : shiftCube k.val y = x := by
    funext p
    change x (k.val.symm (k.val p.1),p.2) = x p
    rw [symm_apply_apply]
  have e : Z m x = (Z m y).submatrix k.val k.val := ey ▸ he m k.val y
  change edgeRow a c i j (Z m x) ≤ _
  rw [e,edge_transport a k hc]
  have f (p q : I) (hn : p ≠ q) (ht : R p q) :
      edgeRow a c p q (Z m y) ≤ 2*Fintype.card I*b*δ m :=
    (cube_row_iff ((row_continuous a c p q).comp (hz m)) _).mp
      (fun u v => h m hm u v p q hn ht) y hy
  have hn := k.val.injective.ne hij
  rcases hr with hr|⟨ha,hr⟩
  · exact f _ _ hn hr
  · have e' := f _ _ hn.symm hr
    rw [edgeRow,ite_eq_left ha] at e' ⊢
    rwa [add_comm]

omit [Fintype I] in
theorem unit_diagonal_shift (k : Perm I) (B : Matrix I I ℝ) :
    unitDiagonal (B.submatrix k k) = (unitDiagonal B).submatrix k k := by
  ext i j
  simp only [unitDiagonal,Matrix.of_apply,Matrix.submatrix_apply,k.injective.eq_iff]

theorem orbit_B {a : ℝ} {R : I → I → Prop} (hR : orbitCover a c R)
    (b : ℝ) (l : ℕ) :
    arithmeticTest a c b (overlapAllowance X a) (fun m (x : I × X × X × Bool → ℝ) =>
      approxB a m (cubeBlocks l x)) ↔
    orbitRows R a c b (overlapAllowance X a) (fun m (x : I × X × X × Bool → ℝ) =>
      approxB a m (cubeBlocks l x)) := by
  apply orbit_restrict hR _ _ _ (fun m => approxB_continuous (cubeBlocks_continuous l) a m)
  intro m k x
  exact unit_diagonal_shift k (Matrix.of fun i j =>
    overlapApprox a m (cubeBlocks l x i) (cubeBlocks l x j))

theorem orbit_F {R : I → I → Prop} (hR : orbitCover (1/2) c R)
    (b : ℝ) (l : ℕ) :
    arithmeticTest (1/2) c b (fidelityAllowance X) (fun m (x : I × X × X × Bool → ℝ) =>
      approxF m (cubeBlocks l x)) ↔
    orbitRows R (1/2) c b (fidelityAllowance X) (fun m (x : I × X × X × Bool → ℝ) =>
      approxF m (cubeBlocks l x)) := by
  apply orbit_restrict hR _ _ _ (fun m => approxF_continuous (cubeBlocks_continuous l) m)
  intro m k x
  exact unit_diagonal_shift k (Matrix.of fun i j =>
    fidelityApprox m (cubeBlocks l x i) (cubeBlocks l x j))

theorem orbit_classical {a : ℝ} {R : I → I → Prop} (hR : orbitCover a c R)
    (b : ℝ) (l : ℕ) :
    arithmeticTest a c b (overlapAllowance X a) (fun m (x : I × X × Bool → ℝ) =>
      approxB a m (cubeBlocks l (insertDiagonal x))) ↔
    orbitRows R a c b (overlapAllowance X a) (fun m (x : I × X × Bool → ℝ) =>
      approxB a m (cubeBlocks l (insertDiagonal x))) := by
  have hc (i : I) : Continuous fun x : I × X × Bool → ℝ =>
      cubeBlocks l (insertDiagonal x) i := (cubeBlocks_continuous l i).comp insertDiagonal_continuous
  apply orbit_restrict hR _ _ _ (fun m => approxB_continuous hc a m)
  intro m k x
  exact unit_diagonal_shift k (Matrix.of fun i j =>
    overlapApprox a m (cubeBlocks l (insertDiagonal x) i) (cubeBlocks l (insertDiagonal x) j))

omit [Fintype I] [DecidableEq I] in
theorem character_coefficient_symmetry {D : Type} [Fintype D] [DecidableEq D]
    (U : H →* unitary (Matrix D D ℂ)) (k g : H) :
    charReal U (k*g*k⁻¹) = charReal U g := by
  unfold charReal
  rw [character_cycle U (k*g),inv_mul_cancel_left]

end QuantumImmanantPetz
