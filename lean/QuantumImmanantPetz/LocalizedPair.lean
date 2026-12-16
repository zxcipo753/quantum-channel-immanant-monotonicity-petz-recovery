module

public import QuantumImmanantPetz.ColumnWeight

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y E J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    {Z : Matrix J J ℂ} {S T : Matrix Y J ℂ} {u : ℝ}

def localizedTest (Z : Matrix J J ℂ) (A B : Matrix Y Y ℂ) (S T : Matrix Y J ℂ) :=
  (root B*T)*(invRoot Z*invRoot Z)*(root A*S)ᴴ

theorem localized_star (hz : Z.PosSemidef) (A B : Matrix Y Y ℂ) :
    (localizedTest Z A B S T)ᴴ = localizedTest Z B A T S := by
  simp only [localizedTest,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    invRoot_star hz,Matrix.mul_assoc]

theorem localized_charge {A B : Matrix Y Y ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : shortMap T) (hz : Z.PosSemidef) (hu : 0 ≤ u)
    (hA : (Z-columnWeight u A S).PosSemidef) (hB : (Z-columnWeight u B T).PosSemidef) :
    u^2 * charge A (localizedTest Z A B S T) ≤ nuclear (B*T) * nuclear (A*S)^2 := by
  let U := localizedTest Z A B S T
  have h : hs (U*root A) = charge A U := by
    rw [hs,Matrix.trace_mul_comm,Matrix.conjTranspose_mul,root_star ha,
      ← Matrix.mul_assoc, Matrix.mul_assoc U,root_sq ha,Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm]
    rfl
  have he : U*root A = root B*T*invRoot Z*(invRoot Z*(A*S)ᴴ) := by
    unfold U localizedTest
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star ha,ha.isHermitian.eq]
    simp only [Matrix.mul_assoc,root_sq ha]
  rw [← h,he,sq,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (weighted_column_left hu hb ht hz hB _) hu).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weighted_column_right hu hz hA) (nuclear_nonneg _)

theorem localized_cycle (M : Matrix Y Y ℂ) (A B : Matrix Y Y ℂ) (Z : Matrix J J ℂ)
    (S T : Matrix Y J ℂ) :
    (invRoot Z*invRoot Z*((root A*S)ᴴ*M*(root B*T))).trace.re =
      (M*localizedTest Z A B S T).trace.re := by
  rw [localizedTest,← Matrix.mul_assoc _ _ (root B*T),Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm _ M]

variable [Fintype X] [DecidableEq X] [Fintype E]
    {A B : Matrix X X ℂ} {a : ℝ} {V : E → Matrix Y X ℂ}

theorem localized_pair_four (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : shortMap S) (ht : shortMap T)
    (hz : Z.PosSemidef) (hu : 0 ≤ u)
    (hA : (Z-columnWeight u (push V A) S).PosSemidef)
    (hB : (Z-columnWeight u (push V B) T).PosSemidef) :
    let M := root (push V A)*S
    let N := root (push V B)*T
    (u * (invRoot Z*invRoot Z*(Mᴴ*residue V A B*N)).trace.re)^4 ≤
      transferConst a^4 * (gain a V A B * gain a V B A) *
      (nuclear (push V A*S) * nuclear (push V B*T))^3 := by
  intro M N
  let U := localizedTest Z (push V A) (push V B) S T
  have hl := localized_charge (push_psd V ha) (push_psd V hb) ht hz hu hA hB
  have hr := localized_charge (push_psd V hb) (push_psd V ha) hs hz hu hB hA
  rw [← localized_star hz] at hr
  have e := mul_le_mul hl hr (mul_nonneg (sq_nonneg _) (charge_nonneg (push_psd V hb) _))
    (mul_nonneg (nuclear_nonneg _) (sq_nonneg _))
  have hp : 0 ≤ transferConst a^4 * (gain a V A B * gain a V B A) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (quantum_dpi ha hb hv h))
      (sub_nonneg.mpr (quantum_dpi hb ha hv h)))
  unfold M N
  rw [localized_cycle,mul_pow]
  refine (mul_le_mul_of_nonneg_left (charged_transfer hv ha hb h U) (by positivity : 0 ≤ u^4)).trans ?_
  change u^4 * (_ * (charge (push V A) U * charge (push V B) Uᴴ)) ≤ _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp
  unfold U
  convert e using 1 <;> ring

theorem localized_pair (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : shortMap S) (ht : shortMap T)
    (hz : Z.PosSemidef) (hu : 0 ≤ u)
    (hA : (Z-columnWeight u (push V A) S).PosSemidef)
    (hB : (Z-columnWeight u (push V B) T).PosSemidef)
    {d : ℝ} (hd : transferConst a^4 * (gain a V A B * gain a V B A) *
        (nuclear (push V A*S)*nuclear (push V B*T))^3 ≤ d^8) :
    let M := root (push V A)*S
    let N := root (push V B)*T
    |u * (invRoot Z*invRoot Z*(Mᴴ*residue V A B*N)).trace.re| ≤ d^2 := by
  intro M N
  have p := (localized_pair_four ha hb hv h hs ht hz hu hA hB).trans hd
  by_contra! h'
  have e := pow_lt_pow_left₀ h' (sq_nonneg _) (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul,Even.pow_abs (by decide : Even 4)] at e
  exact e.not_ge p

end QuantumImmanantPetz
