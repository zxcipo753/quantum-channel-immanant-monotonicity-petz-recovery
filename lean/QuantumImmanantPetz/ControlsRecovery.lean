module

public import Mathlib

@[expose] public section

namespace QuantumImmanantPetz

/-! Rational identities and rejected variations, numbered as in the companion program. -/

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private def permsAux2_recovery {α β : Type _} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let p := permsAux2_recovery t ts r ys (fun x => f (y :: x))
    (y :: p.1, f (t :: y :: p.1) :: p.2)

private theorem permsAux2_recovery_eq_recovery {α β : Type _} (t : α) (ts : List α) (r : List β) :
    ∀ (ys : List α) (f : List α → β), List.permutationsAux2 t ts r ys f = permsAux2_recovery t ts r ys f
  | [], _ => by simp [List.permutationsAux2, permsAux2_recovery]
  | y :: ys, f => by
    simp only [List.permutationsAux2, permsAux2_recovery, permsAux2_recovery_eq_recovery t ts r ys (fun x => f (y :: x))]

private def permsAuxFuel_recovery {α : Type _} : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, t :: ts, is =>
    List.foldr (fun y r => (permsAux2_recovery t ts r y id).2)
      (permsAuxFuel_recovery n ts (t :: is)) (is :: permsAuxFuel_recovery n is [])

private theorem permsAux_eq_fuel_recovery {α : Type _} (l₁ l₂ : List α) :
    ∀ n, (l₁.length + l₂.length) * (l₁.length + l₂.length + 1) + l₁.length < n →
      List.permutationsAux l₁ l₂ = permsAuxFuel_recovery n l₁ l₂ := by
  induction l₁, l₂ using List.permutationsAux.rec with
  | H0 is =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => simp [List.permutationsAux_nil, permsAuxFuel_recovery]
  | H1 t ts is ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.permutationsAux_cons, List.permutations, permsAuxFuel_recovery]
      have h1 : (ts.length + (t :: is).length) * (ts.length + (t :: is).length + 1) + ts.length < n := by
        simp only [List.length_cons] at hn ⊢; nlinarith
      have h2 : (is.length + ([] : List α).length) * (is.length + ([] : List α).length + 1) + is.length < n := by
        simp only [List.length_cons, List.length_nil, add_zero] at hn ⊢; nlinarith
      rw [ih1 n h1, ih2 n h2]
      congr 1
      funext y r
      rw [permsAux2_recovery_eq_recovery]

private theorem permutations_eq_fuel_recovery {α : Type _} (l : List α) :
    l.permutations = l :: permsAuxFuel_recovery (l.length * (l.length + 1) + l.length + 1) l [] := by
  rw [List.permutations, permsAux_eq_fuel_recovery l [] (l.length * (l.length + 1) + l.length + 1) (by simp)]


/-! NC-01 discard right kernel column
NC-02 swap Sylvester factors
NC-03 drop right residual penalty
NC-04 replace minimum by affine interpolation -/

def control_sylvester : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qSquare (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => qSum n fun j => (A i j)^2
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let A := qOuter [1,0]
    let B := qOuter [3/5,4/5]
    let xopt := fun r : ℚ => qPlus A (-(r/(1+r))) (qTimes 2 A B)
    let U := qTable [[1/7,-2/9],[3/4,1/8]]
    let resid := fun (C X : ℕ → ℕ → ℚ) (r : ℚ) => qPlus (qTimes 2 A (qPlus qId (-1) X)) (-r) (qTimes 2 X C)
    let value := fun (X : ℕ → ℕ → ℚ) (r : ℚ) =>
      let Y := qPlus qId (-1) X
      qEyeSum 2 (qTimes 2 (qTranspose Y) (qTimes 2 A Y)) + r * qEyeSum 2 (qTimes 2 (qTimes 2 X B) (qTranspose X))
    let increaseQ := fun r : ℚ => value (qPlus (xopt r) 1 U) r - value (xopt r) r
    let penaltyQ := qSquare 2 (qTimes 2 A U)
    let Z := fun _ _ : ℕ => (0:ℚ)
    let z : ℚ := 7/2
    let baselineQ : List Bool :=
      [(qEq 2 2 (qPlus B 1 (qOuter [4/5,-3/5])) qId),
       (([1/3,1,7/2] : List ℚ).all fun r => qEq 2 2 (resid B (xopt r) r) Z && (increaseQ r == penaltyQ + r * qSquare 2 (qTimes 2 U B)) && (value (xopt r) r == 9*r/(25*(1+r))))]
    let mutationsQ : List Bool :=
      [(qEq 2 2 (resid (qOuter [0,1]) Z 1) Z),
       (qEq 2 2 (resid B (qTranspose (xopt z)) z) Z),
       (increaseQ z == penaltyQ),
       (value (xopt z) z == 9*z/25)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true

private def syl_qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
private def syl_qId (i j : ℕ) : ℚ := if i = j then 1 else 0
private def syl_qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
private def syl_qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
private def syl_qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := syl_qSum n fun i => A i i
private def syl_qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
private def syl_qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
private def syl_qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := syl_qSum n fun k => A i k * B k j
private def syl_qSquare (n : ℕ) (A : ℕ → ℕ → ℚ) := syl_qSum n fun i => syl_qSum n fun j => (A i j)^2
private def syl_qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := syl_qAll n m fun i j => A i j == B i j
private def syl_qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
private def syl_A := syl_qOuter [1,0]
private def syl_B := syl_qOuter [3/5,4/5]
private def syl_xopt := fun r : ℚ => syl_qPlus syl_A (-(r/(1+r))) (syl_qTimes 2 syl_A syl_B)
private def syl_U := syl_qTable [[1/7,-2/9],[3/4,1/8]]
private def syl_resid := fun (C X : ℕ → ℕ → ℚ) (r : ℚ) =>
  syl_qPlus (syl_qTimes 2 syl_A (syl_qPlus syl_qId (-1) X)) (-r) (syl_qTimes 2 X C)
private def syl_value := fun (X : ℕ → ℕ → ℚ) (r : ℚ) =>
  let Y := syl_qPlus syl_qId (-1) X
  syl_qEyeSum 2 (syl_qTimes 2 (syl_qTranspose Y) (syl_qTimes 2 syl_A Y)) +
    r * syl_qEyeSum 2 (syl_qTimes 2 (syl_qTimes 2 X syl_B) (syl_qTranspose X))
private def syl_increaseQ := fun r : ℚ => syl_value (syl_qPlus (syl_xopt r) 1 syl_U) r - syl_value (syl_xopt r) r
private def syl_penaltyQ := syl_qSquare 2 (syl_qTimes 2 syl_A syl_U)
private def syl_Z := fun _ _ : ℕ => (0:ℚ)
private def syl_z : ℚ := 7/2
private def syl_baselineQ : List Bool :=
  [(syl_qEq 2 2 (syl_qPlus syl_B 1 (syl_qOuter [4/5,-3/5])) syl_qId),
   (([1/3,1,7/2] : List ℚ).all fun r =>
     syl_qEq 2 2 (syl_resid syl_B (syl_xopt r) r) syl_Z &&
       (syl_increaseQ r == syl_penaltyQ + r * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B)) &&
       (syl_value (syl_xopt r) r == 9*r/(25*(1+r))))]
private def syl_mutationsQ : List Bool :=
  [(syl_qEq 2 2 (syl_resid (syl_qOuter [0,1]) syl_Z 1) syl_Z),
   (syl_qEq 2 2 (syl_resid syl_B (syl_qTranspose (syl_xopt syl_z)) syl_z) syl_Z),
   (syl_increaseQ syl_z == syl_penaltyQ),
   (syl_value (syl_xopt syl_z) syl_z == 9*syl_z/25)]

private theorem syl_qSum_two (f : ℕ → ℚ) : syl_qSum 2 f = f 0 + f 1 := by
  simp [syl_qSum, List.range_succ]

private theorem syl_qTimes_two (M N : ℕ → ℕ → ℚ) (i j : ℕ) :
    syl_qTimes 2 M N i j = M i 0 * N 0 j + M i 1 * N 1 j :=
  syl_qSum_two _

private theorem syl_qEyeSum_two (M : ℕ → ℕ → ℚ) : syl_qEyeSum 2 M = M 0 0 + M 1 1 :=
  syl_qSum_two _

private theorem syl_qSquare_two (M : ℕ → ℕ → ℚ) :
    syl_qSquare 2 M = (M 0 0)^2 + (M 0 1)^2 + ((M 1 0)^2 + (M 1 1)^2) := by
  simp only [syl_qSquare, syl_qSum_two]

private theorem syl_qEq_two (M N : ℕ → ℕ → ℚ) :
    syl_qEq 2 2 M N = ((M 0 0 == N 0 0) && (M 0 1 == N 0 1) && ((M 1 0 == N 1 0) && (M 1 1 == N 1 1))) := by
  simp [syl_qEq, syl_qAll, List.range_succ, Bool.and_assoc]

private theorem syl_A00 : syl_A 0 0 = 1 := by simp [syl_A, syl_qOuter]
private theorem syl_A01 : syl_A 0 1 = 0 := by simp [syl_A, syl_qOuter]
private theorem syl_A10 : syl_A 1 0 = 0 := by simp [syl_A, syl_qOuter]
private theorem syl_A11 : syl_A 1 1 = 0 := by simp [syl_A, syl_qOuter]
private theorem syl_B00 : syl_B 0 0 = 9/25 := by simp [syl_B, syl_qOuter]; norm_num
private theorem syl_B01 : syl_B 0 1 = 12/25 := by simp [syl_B, syl_qOuter]; norm_num
private theorem syl_B10 : syl_B 1 0 = 12/25 := by simp [syl_B, syl_qOuter]; norm_num
private theorem syl_B11 : syl_B 1 1 = 16/25 := by simp [syl_B, syl_qOuter]; norm_num
private theorem syl_U00 : syl_U 0 0 = 1/7 := by simp [syl_U, syl_qTable]
private theorem syl_U01 : syl_U 0 1 = -2/9 := by simp [syl_U, syl_qTable]
private theorem syl_U10 : syl_U 1 0 = 3/4 := by simp [syl_U, syl_qTable]
private theorem syl_U11 : syl_U 1 1 = 1/8 := by simp [syl_U, syl_qTable]

private theorem syl_x00 (r : ℚ) : syl_xopt r 0 0 = 1 - r / (1 + r) * (9 / 25) := by
  simp only [syl_xopt, syl_qPlus, syl_qTimes_two, syl_A00, syl_A01, syl_B00, syl_B10]; ring

private theorem syl_x01 (r : ℚ) : syl_xopt r 0 1 = -(r / (1 + r)) * (12 / 25) := by
  simp only [syl_xopt, syl_qPlus, syl_qTimes_two, syl_A00, syl_A01, syl_B01, syl_B11]; ring

private theorem syl_x10 (r : ℚ) : syl_xopt r 1 0 = 0 := by
  simp only [syl_xopt, syl_qPlus, syl_qTimes_two, syl_A10, syl_A11]; ring

private theorem syl_x11 (r : ℚ) : syl_xopt r 1 1 = 0 := by
  simp only [syl_xopt, syl_qPlus, syl_qTimes_two, syl_A10, syl_A11]; ring

private theorem syl_value_eq (X : ℕ → ℕ → ℚ) (r : ℚ) :
    syl_value X r = (1 - X 0 0)^2 + (X 0 1)^2 +
      r * (((X 0 0 * (9/25) + X 0 1 * (12/25)) * X 0 0 + (X 0 0 * (12/25) + X 0 1 * (16/25)) * X 0 1) +
           ((X 1 0 * (9/25) + X 1 1 * (12/25)) * X 1 0 + (X 1 0 * (12/25) + X 1 1 * (16/25)) * X 1 1)) := by
  simp only [syl_value, syl_qEyeSum_two, syl_qTimes_two, syl_qTranspose, syl_qPlus, syl_qId,
    syl_A00, syl_A01, syl_A10, syl_A11, syl_B00, syl_B01, syl_B10, syl_B11]
  norm_num
  ring

private theorem syl_penaltyQ_eq : syl_penaltyQ = 1/49 + 4/81 := by
  simp only [syl_penaltyQ, syl_qSquare_two, syl_qTimes_two, syl_A00, syl_A01, syl_A10, syl_A11,
    syl_U00, syl_U01, syl_U10, syl_U11]
  norm_num

private theorem syl_UBsq_eq : syl_qSquare 2 (syl_qTimes 2 syl_U syl_B) = 98741 / 317520 := by
  simp only [syl_qSquare_two, syl_qTimes_two, syl_B00, syl_B01, syl_B10, syl_B11,
    syl_U00, syl_U01, syl_U10, syl_U11]
  norm_num

private theorem syl_inc_eq (r : ℚ) (hr : 1 + r ≠ 0) :
    syl_increaseQ r = syl_penaltyQ + r * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B) := by
  simp only [syl_increaseQ, syl_value_eq, syl_qPlus, syl_x00, syl_x01, syl_x10, syl_x11,
    syl_U00, syl_U01, syl_U10, syl_U11, syl_penaltyQ_eq, syl_UBsq_eq]
  field_simp [hr]
  ring

private theorem syl_vx_eq (r : ℚ) (hr : 1 + r ≠ 0) :
    syl_value (syl_xopt r) r = 9 * r / (25 * (1 + r)) := by
  simp only [syl_value_eq, syl_x00, syl_x01, syl_x10, syl_x11]
  field_simp [hr]
  ring

private theorem syl_resB_eq (r : ℚ) (hr : 1 + r ≠ 0) :
    syl_qEq 2 2 (syl_resid syl_B (syl_xopt r) r) syl_Z = true := by
  simp only [syl_qEq_two, syl_resid, syl_qPlus, syl_qTimes_two, syl_qId,
    syl_A00, syl_A01, syl_A10, syl_A11, syl_B00, syl_B01, syl_B10, syl_B11,
    syl_x00, syl_x01, syl_x10, syl_x11, syl_Z, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [↓reduceIte]; field_simp [hr]; ring
  · simp only [↓reduceIte, zero_ne_one]; field_simp [hr]; ring
  · simp only [↓reduceIte, one_ne_zero]; ring
  · simp only [↓reduceIte, zero_ne_one]; ring

private theorem syl_base0 :
    syl_qEq 2 2 (syl_qPlus syl_B 1 (syl_qOuter [4/5,-3/5])) syl_qId = true := by
  simp only [syl_qEq_two, syl_qPlus, syl_qOuter, syl_qId, syl_B00, syl_B01, syl_B10, syl_B11,
    Bool.and_eq_true, beq_iff_eq]
  norm_num

private theorem syl_mut0 :
    syl_qEq 2 2 (syl_resid (syl_qOuter [0,1]) syl_Z 1) syl_Z = false := by
  rw [syl_qEq_two]
  have h00 : (syl_resid (syl_qOuter [0,1]) syl_Z 1 0 0 == syl_Z 0 0) = false := by
    rw [beq_eq_false_iff_ne]
    simp only [syl_resid, syl_qPlus, syl_qTimes_two, syl_qId, syl_A00, syl_A01, syl_Z]
    norm_num
  simp [h00]

private theorem syl_mut1 :
    syl_qEq 2 2 (syl_resid syl_B (syl_qTranspose (syl_xopt syl_z)) syl_z) syl_Z = false := by
  rw [syl_qEq_two]
  have h01 : (syl_resid syl_B (syl_qTranspose (syl_xopt syl_z)) syl_z 0 1 == syl_Z 0 1) = false := by
    rw [beq_eq_false_iff_ne]
    simp only [syl_resid, syl_qPlus, syl_qTimes_two, syl_qTranspose, syl_qId,
      syl_A00, syl_A01, syl_B01, syl_B11, syl_x00, syl_x10, syl_x11, syl_Z, syl_z]
    norm_num
  simp [h01]

private theorem syl_mut2 : (syl_increaseQ syl_z == syl_penaltyQ) = false := by
  rw [beq_eq_false_iff_ne, syl_inc_eq syl_z (by norm_num [syl_z]), syl_UBsq_eq]
  norm_num [syl_z]

private theorem syl_mut3 : (syl_value (syl_xopt syl_z) syl_z == 9 * syl_z / 25) = false := by
  rw [beq_eq_false_iff_ne, syl_vx_eq syl_z (by norm_num [syl_z])]
  norm_num [syl_z]

private theorem syl_r_ok (r : ℚ) (hr : 1 + r ≠ 0) :
    (syl_qEq 2 2 (syl_resid syl_B (syl_xopt r) r) syl_Z &&
      (syl_increaseQ r == syl_penaltyQ + r * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B)) &&
      (syl_value (syl_xopt r) r == 9*r/(25*(1+r)))) = true := by
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  exact ⟨⟨syl_resB_eq r hr, syl_inc_eq r hr⟩, syl_vx_eq r hr⟩

private theorem syl_r_third :
    (syl_qEq 2 2 (syl_resid syl_B (syl_xopt (1/3)) (1/3)) syl_Z &&
      (syl_increaseQ (1/3) == syl_penaltyQ + (1/3) * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B)) &&
      (syl_value (syl_xopt (1/3)) (1/3) == 9*(1/3)/(25*(1+(1/3))))) = true :=
  syl_r_ok (1/3) (by norm_num)

private theorem syl_r_one :
    (syl_qEq 2 2 (syl_resid syl_B (syl_xopt 1) 1) syl_Z &&
      (syl_increaseQ 1 == syl_penaltyQ + 1 * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B)) &&
      (syl_value (syl_xopt 1) 1 == 9*1/(25*(1+1)))) = true :=
  syl_r_ok 1 (by norm_num)

private theorem syl_r_seven_halves :
    (syl_qEq 2 2 (syl_resid syl_B (syl_xopt (7/2)) (7/2)) syl_Z &&
      (syl_increaseQ (7/2) == syl_penaltyQ + (7/2) * syl_qSquare 2 (syl_qTimes 2 syl_U syl_B)) &&
      (syl_value (syl_xopt (7/2)) (7/2) == 9*(7/2)/(25*(1+(7/2))))) = true :=
  syl_r_ok (7/2) (by norm_num)

private theorem syl_base_ok : syl_baselineQ.all id = true := by
  rw [syl_baselineQ, List.all_cons, List.all_cons, List.all_nil, id_eq, id_eq,
      syl_base0, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
      syl_r_third, syl_r_one, syl_r_seven_halves]
  rfl

private theorem syl_mut_ok : syl_mutationsQ.all Bool.not = true := by
  rw [syl_mutationsQ, List.all_cons, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
      syl_mut0, syl_mut1, syl_mut2, syl_mut3]
  rfl

private theorem syl_main :
    syl_baselineQ.all id = true ∧ syl_mutationsQ.length = 4 ∧ syl_mutationsQ.all Bool.not = true :=
  ⟨syl_base_ok, rfl, syl_mut_ok⟩

theorem control_sylvester_verified : control_sylvester :=
  syl_main

/-! NC-05 omit marginal whitening
NC-06 forget tensor factor in marginal
NC-07 assume whitened commutation
NC-08 negative channel entry
NC-09 lost output trace -/

def control_whitening : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qTensor (m : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := A (i/m) (j/m) * B (i%m) (j%m)
    let qMarg (m : ℕ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := qSum m fun k => A (m*i+k) (m*j+k)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let jointQ := qOuter [3/5,0,0,4/5]
    let small := qMarg 2 jointQ
    let invQ := qTable [[5/3,0],[0,5/4]]
    let whitenQ := qTensor 2 qId invQ
    let sourceQ := qTensor 4 qId jointQ
    let liftQ := fun C : ℕ → ℕ → ℚ => qTimes 8 sourceQ (qTimes 8 (qTensor 2 C qId) sourceQ)
    let lastQ := qTensor 4 (qOuter [4/5,-3/5]) jointQ
    let reducedQ := qMarg 2 lastQ
    let W := qOuter [1,0,0,1]
    let T := qTensor 2 small qId
    let baselineQ : List Bool :=
      [(qEq 2 2 (qTimes 2 invQ (qTimes 2 small invQ)) qId),
       (([[1,0],[0,1],[3/5,4/5],[4/5,-3/5]] : List (List ℚ)).all fun v => let A := qTensor 4 (qOuter v) jointQ; qEq 8 8 (liftQ (qTimes 4 whitenQ (qTimes 4 (qMarg 2 A) whitenQ))) A)]
    let mutationsQ : List Bool :=
      [(qEq 8 8 (liftQ reducedQ) lastQ),
       (qEyeSum 4 (qTensor 2 reducedQ qId) == 1),
       (qEq 4 4 (qTimes 4 W T) (qTimes 4 T W)),
       (qChannel 2 2 (qTable [[2,-1],[0,1]])),
       (qChannel 2 2 (qTable [[1/2,0],[0,1]]))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true

theorem control_whitening_verified : control_whitening := by
  unfold control_whitening
  try simp_rw [permutations_eq_fuel_recovery]
  decide +kernel

/-! NC-10 squared classical deficit as error
NC-11 midpoint with missing factor two
NC-12 linear small collision estimate
NC-13 classical symmetry at one third
NC-14 square just one arrow
NC-15 individual arrow bounded by square root -/

def control_collision : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let R := qTable [[3/5,4/5],[4/5,3/5]]
    let h := qDot 2 R 0 1
    let tv := qSum 2 fun i => |R 0 i ^ 2 - R 1 i ^ 2|
    let epsQ : ℚ := 1/17
    let eraseQ := qEdge qId 0 1 epsQ
    let asym := qTable [[1,1/16],[1/4,1]]
    let diff := qPer 2 asym - 1
    let baselineQ : List Bool :=
      [(h == 24/25),
       ((tv/2)^2 == 1-h*h),
       (qPer 2 eraseQ - 1 == epsQ^2),
       (diff == 1/64)]
    let mutationsQ : List Bool :=
      [(tv/2 == (1-h*h)^2),
       (tv/2 == tv),
       (epsQ == qPer 2 eraseQ - 1),
       (asym 0 1 == asym 1 0),
       (diff == (asym 1 0)^2),
       (decide ((asym 1 0)^2 ≤ diff))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true

theorem control_collision_verified : control_collision := by
  unfold control_collision
  try simp_rw [permutations_eq_fuel_recovery]
  decide +kernel

/-! NC-16 four label fourth power bound with unit constant
NC-17 count only two cycles
NC-18 assign both twists independent output directions
NC-19 flag removal preserves cross affinity -/

def control_flag : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let t : ℚ := 20/101
    let c : ℚ := 99/101
    let vectorsQ := qTable [[c,0,t],[c,0,-t],[0,c,t],[0,c,-t]]
    let afterQ := fun i j => (qDot 3 vectorsQ i j)^2
    let beforeQ := fun i j : ℕ => if i/2 = j/2 then afterQ i j else 0
    let gapQ := qPer 4 afterQ - qPer 4 beforeQ
    let baselineQ : List Bool :=
      [(t^2+c^2 == 1),
       (decide (4*t^8 ≤ gapQ ∧ gapQ ≤ 24*t^8)),
       (afterQ 0 1 == (1-2*t*t)^2),
       (afterQ 0 2 == t^4),
       (decide ((2:ℚ) < (3/2)^2))]
    let mutationsQ : List Bool :=
      [(decide ((c*t/2)^4 ≤ gapQ)),
       (gapQ == 4*t^8),
       (32*c*c*t*t == (8*c*t)^2),
       (beforeQ 1 3 == afterQ 1 3)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true

theorem control_flag_verified : control_flag := by
  unfold control_flag
  try simp_rw [permutations_eq_fuel_recovery]
  decide +kernel

/-! NC-20 lose normalization of eigenprojections
NC-21 binary leading permanent coefficient
NC-22 binary flags give exact preservation
NC-23 three state exponent four in tilt
NC-24 permit free use of rare direction -/

def control_small_state : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let evenQ := fun k : ℕ => ((List.range (2*k)).map fun j => (1 - 2*((j:ℚ)+1))/(2*((j:ℚ)+1))).prod
    let x : ℚ := 7/25
    let sqQ := (1/(1+x)+1/(1-x)+50/24)/4
    let t : ℚ := 1/16
    let A := qEdge qId 0 1 (1-t*t)
    let B := qEdge A 0 2 (t^2/4)
    let lossQ := qPer 3 B - qPer 3 A
    let baselineQ : List Bool :=
      [(evenQ 1 == 3/8),
       (evenQ 2 == 35/128),
       ([1,2,3,4].all fun i => decide (0 < evenQ i)),
       (sqQ == 1225/1152),
       (lossQ == t^5),
       (decide (2*(t/16)+2*t*t+t/2 < 2*t))]
    let mutationsQ : List Bool :=
      [(evenQ 1 == -1/8),
       (2*evenQ 1 == evenQ 1),
       ((1-x)^2 * sqQ == (1-x)^2),
       (lossQ == t^4),
       (decide (t/16 ≥ t))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true

theorem control_small_state_verified : control_small_state := by
  unfold control_small_state
  try simp_rw [permutations_eq_fuel_recovery]
  decide +kernel

/-! NC-25 neglect disjoint path matchings
NC-26 recover label from unordered pair
NC-27 uniform unit pair-gap bound independent of size
NC-28 identify affinity with root fidelity
NC-29 root permanent detects lost coherence
NC-30 rank one posterior after first outcome
NC-31 fixed one unit recovery ceiling -/

def control_posterior : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let etaQ : ℚ := 1/17
    let pathQ := fun n : ℕ => ((List.range (n-1)).foldl (fun p _ => (p.2,p.2+etaQ^4*p.1)) ((1,1) : ℚ × ℚ)).2
    let pairList := (List.range 9).flatMap fun i => ((List.range 9).filter fun j => decide (i < j)).map fun j => (i,j)
    let entryQ := fun (i : ℕ) (e : ℕ × ℕ) => if i = e.1 ∨ i = e.2 then (1:ℚ)/8 else 0
    let successQ := (pairList.map fun e => ((List.range 9).map fun i => entryQ i e).foldl max 0).sum / 9
    let affQ : ℚ := 9/25
    let fidQ : ℚ := 3/5
    let posteriorQ := qScale (1/34) (qPlus (qScale 25 (qOuter [1,0])) 9 (qOuter [3/5,4/5]))
    let detQ := qDet 2 posteriorQ
    let lowerQ := 2*(1-(1-17/25*detQ)^80)
    let baselineQ : List Bool :=
      [([2,3,4,5,6,7].all fun n => pathQ n == qSum (n/2+1) (fun k => ((n-k).choose k : ℚ)*etaQ^(4*k))),
       ((List.range 9).all fun i => ((pairList.map (entryQ i)).sum == 1) && pairList.all fun e => decide (0 ≤ entryQ i e)),
       (successQ == 1/2),
       (fidQ^2 - affQ^2 == 144/625),
       (detQ == 144/1156),
       (qEyeSum 2 posteriorQ == 1),
       (decide (199/100 < lowerQ))]
    let mutationsQ : List Bool :=
      [(pathQ 7 == 1+6*etaQ^4),
       (successQ == 1),
       (decide ((2-2*successQ)^4 ≤ 1/8)),
       (affQ == fidQ),
       (qPer 2 (qEdge qId 0 1 fidQ) - qPer 2 (qEdge qId 0 1 (3/5)) == 144/625),
       (detQ == 0),
       (decide (lowerQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true

theorem control_posterior_verified : control_posterior := by
  unfold control_posterior
  try simp_rw [permutations_eq_fuel_recovery]
  decide +kernel

end QuantumImmanantPetz
