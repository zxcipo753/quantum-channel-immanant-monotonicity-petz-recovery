module

public import Mathlib

@[expose] public section

namespace QuantumImmanantPetz

/-! Rational identities and rejected variations, numbered as in the companion program. -/

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private def permsAux2_actions {α β : Type _} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let p := permsAux2_actions t ts r ys (fun x => f (y :: x))
    (y :: p.1, f (t :: y :: p.1) :: p.2)

private theorem permsAux2_actions_eq_actions {α β : Type _} (t : α) (ts : List α) (r : List β) :
    ∀ (ys : List α) (f : List α → β), List.permutationsAux2 t ts r ys f = permsAux2_actions t ts r ys f
  | [], _ => by simp [List.permutationsAux2, permsAux2_actions]
  | y :: ys, f => by
    simp only [List.permutationsAux2, permsAux2_actions, permsAux2_actions_eq_actions t ts r ys (fun x => f (y :: x))]

private def permsAuxFuel_actions {α : Type _} : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, t :: ts, is =>
    List.foldr (fun y r => (permsAux2_actions t ts r y id).2)
      (permsAuxFuel_actions n ts (t :: is)) (is :: permsAuxFuel_actions n is [])

private theorem permsAux_eq_fuel_actions {α : Type _} (l₁ l₂ : List α) :
    ∀ n, (l₁.length + l₂.length) * (l₁.length + l₂.length + 1) + l₁.length < n →
      List.permutationsAux l₁ l₂ = permsAuxFuel_actions n l₁ l₂ := by
  induction l₁, l₂ using List.permutationsAux.rec with
  | H0 is =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => simp [List.permutationsAux_nil, permsAuxFuel_actions]
  | H1 t ts is ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.permutationsAux_cons, List.permutations, permsAuxFuel_actions]
      have h1 : (ts.length + (t :: is).length) * (ts.length + (t :: is).length + 1) + ts.length < n := by
        simp only [List.length_cons] at hn ⊢; nlinarith
      have h2 : (is.length + ([] : List α).length) * (is.length + ([] : List α).length + 1) + is.length < n := by
        simp only [List.length_cons, List.length_nil, add_zero] at hn ⊢; nlinarith
      rw [ih1 n h1, ih2 n h2]
      congr 1
      funext y r
      rw [permsAux2_actions_eq_actions]

private theorem permutations_eq_fuel_actions {α : Type _} (l : List α) :
    l.permutations = l :: permsAuxFuel_actions (l.length * (l.length + 1) + l.length + 1) l [] := by
  rw [List.permutations, permsAux_eq_fuel_actions l [] (l.length * (l.length + 1) + l.length + 1) (by simp)]


/-! NC-32 trivial decreases after pair merge
NC-33 alternating increases under erasure
NC-34 standard is increasing
NC-35 pair merge strictly lowers standard sector
NC-36 unnormalized standard character statistic
NC-37 constant term absent from trivial statistic
NC-38 alter a transposition trace
NC-39 sign universally decreases
NC-40 binary alphabet keeps rank under randomization -/

def control_three_letters : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let symQ := qPerms 3
    let onesQ := fun _ _ : ℕ => (1:ℚ)
    let mergeQ := qEdge qId 0 1 1
    let pathQ := qTriangle (1/8) (1/8) 0
    let closedQ := qEdge pathQ 0 2 (1/128)
    let affQ := qPlus (qScale (1/100) (qDot 2 (qTable [[7,1],[5,5],[1,7]]))) (1/2) onesQ
    let baselineQ : List Bool :=
      [(qMoments symQ qStd),
       (decide (qDet 3 pathQ < qDet 3 closedQ)),
       (qChannel 2 3 (qTable [[49/100,1/2,1/100],[1/100,1/2,49/100]])),
       (qDet 3 affQ == 9/1250)]
    let mutationsQ : List Bool :=
      [(decide (qPer 3 mergeQ ≤ qPer 3 qId)),
       (decide (qDet 3 onesQ ≥ qDet 3 qId)),
       (decide (qStat onesQ symQ qStd ≥ qStat qId symQ qStd)),
       (decide (qStat mergeQ symQ qStd < 2)),
       (qStat qId symQ qStd == 1),
       (qStat qId symQ (fun _ => 1) == 0),
       (qMoments symQ (fun g => if g = [1,0,2] then 1 else qStd g)),
       (decide (qStat closedQ symQ qSign ≤ qStat pathQ symQ qSign)),
       (qDet 3 affQ == 0)]
    baselineQ.all id = true ∧ mutationsQ.length = 9 ∧ mutationsQ.all Bool.not = true

theorem control_three_letters_verified : control_three_letters := by
  unfold control_three_letters
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

/-! NC-41 transitive group certifies orthogonal pair
NC-42 missing transposition destroys dense guarantee
NC-43 require the closing edge already present
NC-44 intransitive dense recovery
NC-45 erase different positive orbits changes statistic
NC-46 complex cyclic cancellation on directed arrays
NC-47 symmetric orientation doubles imaginary part
NC-48 arbitrary diagonal range -/

def control_coverage : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let rotQ := (List.range 3).map (qRot 3)
    let pairQ : List (List ℕ) := [[0,1,2],[1,0,2]]
    let graphQ := fun (G : List (List ℕ)) (m : ℕ) => (List.range 3).filter fun i =>
      G.any fun g => ((qIdx g i == (i+1)%3) || (qIdx g ((i+1)%3) == i)) && (List.range 3).all fun k =>
        let j := qIdx g k
        let e := if j = (k+1)%3 then k else j
        (j == k) || (e == i) || ((m >>> e) % 2 == 1)
    let denseQ := qTriangle 1 (3/5) (3/5)
    let orientedQ := fun i j : ℕ => if i = j then (1:ℚ) else if j = (i+1)%3 then 1/32 else 1/16
    let closedQ := qTriangle (1/8) (1/8) (1/128)
    let directionQ := qMono orientedQ (qRot 3 1) - qMono orientedQ (qRot 3 2)
    let offQ := qTable [[0,1],[1,0]]
    let baselineQ : List Bool :=
      [((graphQ rotQ 0).isEmpty),
       (graphQ rotQ 7 == [0,1,2]),
       (directionQ != 0),
       (qDet 2 offQ == -1)]
    let mutationsQ : List Bool :=
      [(decide (qStat (qEdge qId 0 1 1) rotQ (fun _ => 1) > 1)),
       (graphQ rotQ 7 == graphQ rotQ 0),
       (!((graphQ rotQ 3).contains 2)),
       (graphQ pairQ 7 == [0,1,2]),
       (qStat denseQ pairQ (fun _ => 1) != qStat (fun _ _ => 1) pairQ (fun _ => 1)),
       (directionQ == 0),
       (qMono closedQ (qRot 3 1) == -qMono closedQ (qRot 3 2)),
       (decide (qDet 2 offQ ≥ 0))]
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true

theorem control_coverage_verified : control_coverage := by
  unfold control_coverage
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

/-! NC-49 all nonidentity affine values strictly negative
NC-50 zero transposition trace suffices
NC-51 standard degree four decreases
NC-52 positive double move forbids decrease
NC-53 replace product by sum of losses
NC-54 dihedral rotations all give zero
NC-55 dihedral line decreases on paired merge -/

def control_four_letters : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let symQ := qPerms 4
    let altQ := symQ.filter fun g => qSign g == 1
    let flipQ := qWords 4 [1,1]
    let bothQ := qEdge (qEdge qId 0 1 1) 2 3 1
    let pairCount := fun g : List ℕ =>
      qSum 4 (fun i => qSum 4 (fun j => if i < j then
        qId (qIdx g i) i * qId (qIdx g j) j + qId (qIdx g i) j * qId (qIdx g j) i else 0)) - qFixed g
    let prodQ := [[0,0],[0,1],[1,0],[1,1]].map (qWords 4)
    let trailQ := qEdge (qEdge qId 0 1 (2/5)) 2 3 (1/3)
    let S := qStat trailQ prodQ qSign
    let dihed := (List.range 4).flatMap fun k => [qRot 4 k,qComp (qRot 4 k) [2,1,0,3]]
    let planeQ := fun g : List ℕ => if g = qRot 4 0 then (2:ℚ) else if g = qRot 4 2 then -2 else 0
    let lineQ := fun g : List ℕ => (-1:ℚ)^((qIdx g 0)+(if qIdx g 1 = (qIdx g 0+1)%4 then 0 else 1))
    let baselineQ : List Bool :=
      [(qMoments altQ qStd),
       (qMoments symQ pairCount),
       (pairCount flipQ == 2),
       (S == (1-4/25)*(1-1/9)),
       (qMoments dihed planeQ),
       (qMoments dihed lineQ)]
    let mutationsQ : List Bool :=
      [(altQ.all fun g => (g == qRot 4 0) || decide (qStd g < 0)),
       (decide (qStat bothQ symQ pairCount ≤ 2)),
       (decide (qStd [0,2,1,3] ≤ 0)),
       (decide (qSign flipQ ≤ 0)),
       (S == (1:ℚ)-4/25-1/9),
       (planeQ (qRot 4 2) == 0),
       (decide (qStat bothQ dihed lineQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true

theorem control_four_letters_verified : control_four_letters := by
  unfold control_four_letters
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

/-! NC-56 tail vanishes at finite cutoff
NC-57 drop odd part of localizing weight
NC-58 symmetric derivative counts arrow only once -/

def control_binomial : Prop :=
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let tailQ := fun (b : ℚ) (n : ℕ) => ((List.range n).map fun j => 1-b/((j:ℚ)+1)).prod
    let massQ := fun (b : ℚ) (n : ℕ) => qSum n fun j => tailQ b j * b / ((j:ℚ)+1)
    let momentQ := fun j : ℕ => if j%2 = 0 then (1:ℚ)/((j:ℚ)+1) else 0
    let weightedQ := 2*(momentQ 1 + momentQ 2)/(momentQ 0 + momentQ 1)
    let baselineQ : List Bool :=
      [(([1/2,1/3,2/3,3/5] : List ℚ).all fun b => (List.range 12).all fun k => (massQ b (k+1) + tailQ b (k+1) == 1) && decide (0 < tailQ b (k+1))),
       (weightedQ == 2/3)]
    let mutationsQ : List Bool :=
      [(tailQ (3/5) 12 == 0),
       (weightedQ == 2*momentQ 1),
       (weightedQ == 1/3)]
    baselineQ.all id = true ∧ mutationsQ.length = 3 ∧ mutationsQ.all Bool.not = true

theorem control_binomial_verified : control_binomial := by
  unfold control_binomial
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

/-! NC-59 affine exceptional degree equals orbit size
NC-60 translation subgroup order from character degree alone
NC-61 exchange lies in direct product
NC-62 two three-cycles have negative tensor trace
NC-63 diagonal action contains separate rotations
NC-64 intersecting minimal words with negative signs suffice -/

def control_extensions : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let affQ := fun p : ℕ => (List.range (p-1)).flatMap fun a =>
      (List.range p).map fun b => (List.range p).map fun x => ((a+1)*x+b)%p
    let triQ := qPerms 3
    let baseQ := triQ.flatMap fun g => triQ.map (qBlock g)
    let diagQ := triQ.map fun g => qBlock g g
    let exchangeQ := qRot 6 3
    let extQ := baseQ ++ baseQ.map (qComp exchangeQ)
    let tensorQ := fun g : List ℕ => qStd (g.take 3) * qStd ((g.drop 3).map fun i => i-3)
    let cQ := qRot 3 1
    let binQ := [[0,0,0],[1,1,0],[0,1,1],[1,0,1]].map (qWords 6)
    let signsQ := fun g : List ℕ => if qIdx g 2 = 2 then (1:ℚ) else -1
    let matchedQ := qEdge (qEdge qId 0 1 1) 4 5 1
    let baselineQ : List Bool :=
      [([2,3,5,7].all fun p => ((affQ p).length == p*(p-1)) && qMoments (affQ p) qStd && (((affQ p).filter fun g => qStd g == -1).length == p-1)),
       (baseQ.length == 36),
       (extQ.length == 72),
       (decide extQ.Nodup),
       (diagQ.length == 6),
       (qMoments baseQ tensorQ),
       (qMoments binQ signsQ)]
    let mutationsQ : List Bool :=
      [(((affQ 7).map qStd).foldl max 0 == 7),
       ((affQ 7).length - 6^2 == 7),
       (baseQ.contains exchangeQ),
       (decide (tensorQ (qBlock cQ cQ) < 0)),
       (diagQ.contains (qBlock cQ (qRot 3 0))),
       (decide (qStat matchedQ binQ signsQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true

theorem control_extensions_verified : control_extensions := by
  unfold control_extensions
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

/-! NC-65 commuting quaternion generators
NC-66 faithful quaternion linear sign on central square
NC-67 real character makes both domains equivalent
NC-68 four nonzero oriented terms survive folding
NC-69 orbit projections force product group
NC-70 all exponent two actions decrease -/

def control_eight_letters : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let genA : List ℕ := [2,3,1,0,6,7,5,4]
    let genB : List ℕ := [4,5,7,6,1,0,2,3]
    let cenQ := qComp genA genA
    let basisQ := [List.range 8,genA,genB,qComp genA genB]
    let quatQ := basisQ ++ basisQ.map (qComp cenQ)
    let charQ := fun g : List ℕ => if g = List.range 8 then (2:ℚ) else if g = cenQ then -2 else 0
    let subQ := (List.range 4).flatMap fun i =>
      ((List.range 4).filter fun j => i%2 == j%2).map fun j => qBlock (qRot 4 i) (qRot 4 j)
    let subChar := fun g : List ℕ => (-1:ℚ)^((qIdx g 0+qIdx g 4-4)/2)
    let arcQ := fun (x y : ℚ) (i j : ℕ) =>
      if i = j then 1 else if i/4 ≠ j/4 then 0 else
      if (i+(if i < 4 then 1 else 3))%4 = j%4 then x else
      if (j+(if j < 4 then 1 else 3))%4 = i%4 then y else 0
    let foldedQ := qStat (arcQ (1/8) (1/8)) subQ subChar
    let asymQ := qStat (arcQ (1/16) (1/32)) subQ subChar
    let codeQ := (List.range 8).map fun k => (List.range 8).map fun i => i ^^^ k
    let signQ := fun g : List ℕ => (-1:ℚ)^(qIdx g 0 % 2)
    let testQ := qStat (fun i j => qId i j + qId (i ^^^ 2) j) codeQ signQ
    let baselineQ : List Bool :=
      [(decide quatQ.Nodup),
       (quatQ.length == 8),
       (cenQ == qComp genB genB),
       (qComp genB genA == qComp cenQ (qComp genA genB)),
       (qMoments quatQ charQ),
       (qMoments subQ subChar),
       (subQ.length == 8),
       (foldedQ == 1),
       (asymQ == 1+((1/16)^4-(1/32)^4)^2),
       (qMoments codeQ signQ),
       (testQ == 2)]
    let mutationsQ : List Bool :=
      [(qComp genA genB == qComp genB genA),
       (([1,-1] : List ℚ).all fun v => v*v == -1),
       (decide (asymQ ≤ 1)),
       (decide (foldedQ > 1)),
       (subQ.length == 16),
       (decide (testQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true

theorem control_eight_letters_verified : control_eight_letters := by
  unfold control_eight_letters
  try simp_rw [permutations_eq_fuel_actions]
  decide +kernel

end QuantumImmanantPetz
