module

public import Mathlib

@[expose] public section

namespace QuantumImmanantPetz

/-! Rational identities and rejected variations, numbered as in the companion program. -/

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private def permsAux2_estimates {α β : Type _} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let p := permsAux2_estimates t ts r ys (fun x => f (y :: x))
    (y :: p.1, f (t :: y :: p.1) :: p.2)

private theorem permsAux2_estimates_eq_estimates {α β : Type _} (t : α) (ts : List α) (r : List β) :
    ∀ (ys : List α) (f : List α → β), List.permutationsAux2 t ts r ys f = permsAux2_estimates t ts r ys f
  | [], _ => by simp [List.permutationsAux2, permsAux2_estimates]
  | y :: ys, f => by
    simp only [List.permutationsAux2, permsAux2_estimates, permsAux2_estimates_eq_estimates t ts r ys (fun x => f (y :: x))]

private def permsAuxFuel_estimates {α : Type _} : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, t :: ts, is =>
    List.foldr (fun y r => (permsAux2_estimates t ts r y id).2)
      (permsAuxFuel_estimates n ts (t :: is)) (is :: permsAuxFuel_estimates n is [])

private theorem permsAux_eq_fuel_estimates {α : Type _} (l₁ l₂ : List α) :
    ∀ n, (l₁.length + l₂.length) * (l₁.length + l₂.length + 1) + l₁.length < n →
      List.permutationsAux l₁ l₂ = permsAuxFuel_estimates n l₁ l₂ := by
  induction l₁, l₂ using List.permutationsAux.rec with
  | H0 is =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => simp [List.permutationsAux_nil, permsAuxFuel_estimates]
  | H1 t ts is ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.permutationsAux_cons, List.permutations, permsAuxFuel_estimates]
      have h1 : (ts.length + (t :: is).length) * (ts.length + (t :: is).length + 1) + ts.length < n := by
        simp only [List.length_cons] at hn ⊢; nlinarith
      have h2 : (is.length + ([] : List α).length) * (is.length + ([] : List α).length + 1) + is.length < n := by
        simp only [List.length_cons, List.length_nil, add_zero] at hn ⊢; nlinarith
      rw [ih1 n h1, ih2 n h2]
      congr 1
      funext y r
      rw [permsAux2_estimates_eq_estimates]

private theorem permutations_eq_fuel_estimates {α : Type _} (l : List α) :
    l.permutations = l :: permsAuxFuel_estimates (l.length * (l.length + 1) + l.length + 1) l [] := by
  rw [List.permutations, permsAux_eq_fuel_estimates l [] (l.length * (l.length + 1) + l.length + 1) (by simp)]


/-! NC-103 delete localization remainder
NC-104 replace operator square difference by square of difference
NC-105 use same directed exponent on both sides
NC-106 suppress dyadic loss of three eighths
NC-107 use transposition loss alone in incident bound
NC-108 identify the two polynomial substitutions
NC-109 preserve column norms but change the shared Gram -/

def control_cut : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let H := qTable [[2,1],[1,4]]
    let L := fun e : ℚ => qTable [[1+2*e,e],[e,2*e]]
    let G := fun e => let K := qPlus H 1 (L e); qPlus (qTimes 2 K K) (-1) (qTimes 2 H H)
    let cutQ := fun e => (L e 0 0)^2+2*L e 0 0*H 0 0
    let epsQ : ℚ := 1/16
    let powersQ := fun b : ℚ => (1+(b-1)/2,1/2-(b-1)/2)
    let dualQ := fun b : ℚ => ((2-b)/2,(1+b)/2)
    let d : ℚ := 1/4096
    let rareQ := fun z => qPer 3 (qTriangle (1/8) (1/8) z)
    let firstQ : ℚ := 2/(3*4)
    let U := qTable [[3/5,0],[4/5,0],[0,1]]
    let W := qTable [[1,0,3/5],[0,1,4/5]]
    let Y := qTimes 2 U W
    let wrongQ := fun i j => if i = 0 ∧ j = 2 then -Y i j else Y i j
    let baselineQ : List Bool :=
      [(([1,1/4,1/16] : List ℚ).all fun e => decide (0 < qDet 2 H ∧ 0 < qDet 2 (L e)) && qEq 2 2 (qPlus (L e) (-e) H) (qTable [[1,0],[0,-2*e]]) && (G e 0 0 - cutQ e == (1+2/e)*e^2) && decide (e*(L e 0 0+H 0 0)^2 ≤ 9*G e 0 0) && !(qEq 2 2 (qTimes 2 H (L e)) (qTimes 2 (L e) H))),
       (([1/3,1/2,2/5,4/5] : List ℚ).all fun b => (powersQ b == (1/2+b/2,1-b/2)) && ((powersQ b).1+(dualQ b).1 == 3/2) && ((powersQ b).2+(dualQ b).2 == 3/2)),
       ((1/10:ℚ)*(1/2)+3/20 == 1/5),
       ((1/8:ℚ) == (1/5:ℚ)*(1-3/8)),
       (decide (3^8*2^3 < (4:ℕ)^8 ∧ 12^5 < (24:ℕ)^4)),
       (rareQ d - rareQ 0 == d*d+2*d/64),
       (2*(1/4:ℚ)*firstQ^2 == 1/72),
       (2*(1/2:ℚ)*firstQ^2 == 1/36),
       (qEq 2 2 (qTimes 3 (qTranspose U) U) qId),
       (qEq 3 3 (qTimes 3 (qTranspose Y) Y) (qTimes 2 (qTranspose W) W)),
       (qEq 3 2 (qTimes 3 Y (qTranspose W)) (qTimes 2 U (qDot 3 W))),
       (decide (0 < qDet 2 (qDot 3 W)))]
    let mutationsQ : List Bool :=
      [(G epsQ 0 0 == cutQ epsQ),
       (qEq 2 2 (G epsQ) (qTimes 2 (L epsQ) (L epsQ))),
       (powersQ (4/5) == dualQ (4/5)),
       ((1/8:ℚ) == 1/5),
       (decide (d^4 ≥ d^2*(1/64)^2)),
       ((1/4:ℚ)*firstQ^2 == (1/2:ℚ)*firstQ^2),
       (qEq 3 3 (qTimes 3 (qTranspose wrongQ) wrongQ) (qTimes 2 (qTranspose W) W))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true

theorem control_cut_verified : control_cut := by
  unfold control_cut
  try simp_rw [permutations_eq_fuel_estimates]
  decide +kernel

/-! NC-110 every Petz reference attains binary minimax
NC-111 remove the reference weight from tail
NC-112 replace tail by a first inverse power at cutoff
NC-113 rotation normalization stays constant
NC-114 one non-midpoint overlap equals the root fidelity -/

def control_prior : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let P := qTable [[1/4,3/4]]
    let t : ℚ := 1/17
    let T := qTable [[1-t,0,t],[0,1-t,t]]
    let O := qTimes 2 P T
    let B := fun j i => P 0 i * T i j / O 0 j
    let errQ := fun i => qSum 2 fun j => |qTimes 3 T B i j - qId i j|
    let tailQ := fun (m : ℕ) (i : ℕ) (R S : ℕ → ℕ → ℚ) =>
      let up := qSum m fun k => (R i k)^2/S 0 k
      decide (up ≤ 1/P 0 i) && (([1/8,1,23] : List ℚ).all fun v =>
        decide (v*v*qSum m (fun k => S 0 k * (R i k/(R i k+v*S 0 k))^2) ≤ up))
    let a : ℚ := 1/8
    let b : ℚ := 8
    let c : ℚ := 4
    let ratioQ := fun (s : ℚ) (m : ℕ) => ((List.range m).map fun j =>
      let z := ((j:ℚ)*2+1)/2; z*z/(z*z+s*s)).prod
    let rare : ℚ := 1/23
    let amp : ℚ := (3/5)^3
    let forwardQ : ℚ := (3/5)^2
    let weakQ : ℚ := 20/101
    let baselineQ : List Bool :=
      [(qChannel 3 2 B),
       (qEq 1 2 (qTimes 3 O B) P),
       (errQ 0 == 3*t/2),
       (errQ 1 == t/2),
       ([0,1].all fun i => tailQ 2 i qId P && tailQ 3 i T O),
       (a*c == b/c^2),
       ((1/4:ℚ)*(1/2)*(1/3) == 1/24),
       (([0,1/3,2] : List ℚ).all fun s => (List.range 8).all fun m => let v := ratioQ s (m+1); decide (0 < v ∧ v ≤ 1/(1+4*s*s)) && ((v == 1) == (s == 0))),
       ((rare*3/5)^2-(rare*9/25)^2 == 144/625*rare^2),
       ((8/5:ℚ)*rare-(32/25:ℚ)*rare == (8/25:ℚ)*rare),
       (forwardQ * (3/5)^4 == amp^2),
       (weakQ^4-weakQ^8 == (weakQ^2-weakQ^4)*(weakQ^2+weakQ^4))]
    let mutationsQ : List Bool :=
      [(max (errQ 0) (errQ 1) == t),
       (decide (1/P 0 0 ≤ 1)),
       (a*c == b/c^4),
       (ratioQ 2 8 == 1),
       (forwardQ == amp)]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true

theorem control_prior_verified : control_prior := by
  unfold control_prior
  try simp_rw [permutations_eq_fuel_estimates]
  decide +kernel

/-! NC-115 pure-to-pure bunching never decreases without a phase restriction -/

def control_seven_port : Prop :=
    let inputQ : ℚ := (6185/128) / 7^7
    let outputQ : ℚ := 45 / 7^7
    let baselineQ : List Bool :=
      [(inputQ - outputQ == 425/(128*7^7))]
    let mutationsQ : List Bool :=
      [(decide (outputQ ≥ inputQ))]
    baselineQ.all id = true ∧ mutationsQ.length = 1 ∧ mutationsQ.all Bool.not = true

theorem control_seven_port_verified : control_seven_port := by
  unfold control_seven_port
  try simp_rw [permutations_eq_fuel_estimates]
  decide +kernel

end QuantumImmanantPetz
