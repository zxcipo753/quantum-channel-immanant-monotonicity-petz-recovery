module

public import QuantumImmanantPetz.CensusArithmetic

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Each row stores the degree, reflection test, category, witness,
eigenvalue, field character, two coordinates of four times its real
part, and the multiplicities of the cyclic restrictions. The checks
use distinct eigenlines, convolution idempotence, regular degree,
character orthogonality, and Fourier inversion modulo 601.

The five categories in order are constant, nonpositive, disjoint
product, positive cycle, and positive marked partition. -/

def ccDegAt (r : ℕ) : ℕ :=
  r % 16

def ccRealAt (r : ℕ) : Bool :=
  (ccMarked) r 4

def ccKindAt (r : ℕ) : ℕ :=
  (r >>> 5) % 8

def ccWitnessAt (r : ℕ) : ℕ :=
  (r >>> 8) % (1 <<< 21)

def ccEigenAt (r : ℕ) : ℕ :=
  (r >>> 29) % 1024

def ccResidue (r i : ℕ) : ℕ :=
  (ccChunk) (r >>> 39) i 10

def ccRationalAt (r i : ℕ) : ℤ :=
  (↑((ccChunk) (r >>> 1239) (2*i) 6) : ℤ) - 32

def ccIrrationalAt (r i : ℕ) : ℤ :=
  (↑((ccChunk) (r >>> 1239) (2*i+1) 6) : ℤ) - 32

def ccClassAt (colour : ℕ → ℕ) (s i : ℕ) : ℕ :=
  (ccChunk) (colour s) i 3

def ccMultAt (r i j : ℕ) : ℕ :=
  (ccChunk) (r >>> 2679) (6*i+j) 4

def ccBigger (x y : ℤ) : Bool :=
  if 0 < y then decide (0 ≤ x ∨ x*x < 5*y*y)
  else decide (0 < x ∧ 5*y*y < x*x)

def ccPositiveAt (r g : ℕ) : Bool :=
  (ccBigger) ((ccRationalAt) r g) ((ccIrrationalAt) r g)

def ccCosFour (n j : ℕ) : ℤ :=
  if j = 0 then 4 else if 2*j = n then -4 else
    if n = 5 then -1 else if n = 4 then 0 else
    if n = 6 ∧ (j = 1 ∨ j = 5) then 2 else -2

def ccSurdFour (n j : ℕ) : ℤ :=
  if n ≠ 5 ∨ j = 0 then 0 else if j = 1 ∨ j = 4 then 1 else -1

def ccLiftRule (book : ℕ → ℕ) (table : ℕ → ℕ) (colour : ℕ → ℕ) (s r g : ℕ) : Bool :=
  let d := (ccDegAt) r
  let n := (ccPeriodOf book) g
  let js := List.range n
  let m := (ccMultAt) r ((ccClassAt colour) s g)
  let w := (7:ℕ)^(600 / n) % 601
  let coeff := fun j => ((js.map fun k =>
    (ccResidue) r ((ccPwr table) g k) * (w ^ ((n - j)*k % n) % 601)).sum % 601)
  ((js.map m).sum == d) &&
    (js.all fun j => (n * m j) % 601 == coeff j) &&
    ((js.map fun j => (m j : ℤ) * (ccCosFour) n j).sum == (ccRationalAt) r g) &&
    ((js.map fun j => (m j : ℤ) * (ccSurdFour) n j).sum == (ccIrrationalAt) r g)

def ccReflects (book : ℕ → ℕ) (colour : ℕ → ℕ) (s r g : ℕ) : Bool :=
  let n := (ccPeriodOf book) g
  let m := (ccMultAt) r ((ccClassAt colour) s g)
  (List.range n).all fun j => m j == m ((n-j) % n)

def ccCentralRule (book : ℕ → ℕ) (table : ℕ → ℕ) (colour : ℕ → ℕ) (s r g : ℕ) : Bool :=
  let h := (ccMembers) s
  let d := (ccDegAt) r
  let f := (ccResidue) r
  let inv := (ccInverseAt book)
  let square := (h.map fun k => f (inv k) * f (inv ((ccTimes table) (inv k) g))).sum
  let applyCenter := (h.map fun k => 2^((ccClassAt colour) s ((ccTimes table) g (inv k))) * f (inv k)).sum
  let fibre := fun k =>
    let j := (ccByPerm book table) k g
    (f j == f g) && ((ccRationalAt) r j == (ccRationalAt) r g) &&
      ((ccIrrationalAt) r j == (ccIrrationalAt) r g)
  (h.all fibre) && (d*square % 601 == h.length * f (inv g) % 601) &&
    (applyCenter % 601 == (ccEigenAt) r * f (inv g) % 601) && (ccLiftRule book table colour) s r g

def ccNormalRule (book : ℕ → ℕ) (table : ℕ → ℕ) (s r : ℕ) : Bool :=
  let h := (ccMembers) s
  let d := (ccDegAt) r
  let nonzero := fun g => ((ccRationalAt) r g != 0) || ((ccIrrationalAt) r g != 0)
  let supp := (h.filter nonzero).foldl (ccPutBit) 0
  let m := ((ccMembers) supp).length
  decide (1 < m) && (ccClosedMask table) supp &&
    (h.all fun g => (ccBySet book table) g supp == supp) &&
    (h.length * (m-1) == m * (if (ccRealAt) r then 1 else 2) * d*d) &&
    (h.all fun g => (g == 0) || (((ccIrrationalAt) r g == 0) &&
      ((ccRationalAt) r g * (↑(m-1) : ℤ) == if (ccMarked) supp g then -4*(d:ℤ) else 0)))

def ccProductRule (book : ℕ → ℕ) (table : ℕ → ℕ) (s r : ℕ) : Bool :=
  let h := (ccMembers) s
  let v := (ccWitnessAt) r
  let a := h.filter fun i => (ccIncluded) ((ccMotion book) i) v
  let b := h.filter fun i => ((ccMotion book) i &&& v) == 0
  let ok := fun i => (i == 0) || !((ccPositiveAt) r i)
  decide (1 < a.length ∧ 1 < b.length) && (a.length*b.length == h.length) &&
    a.all ok && b.all ok && (h.all fun i => (ccIrrationalAt) r i == 0) &&
    (a.all fun i => b.all fun j => (4 * ((ccDegAt) r : ℤ) * (ccRationalAt) r ((ccTimes table) i j) ==
      (ccRationalAt) r i * (ccRationalAt) r j))

def ccOneCycle (book : ℕ → ℕ) (table : ℕ → ℕ) (g : ℕ) : Bool :=
  let places := (List.range 5).filter ((ccMarked) ((ccMotion book) g))
  let reach := fun i => ((List.range ((ccPeriodOf book) g)).map fun j => (ccDigit book) ((ccPwr table) g j) i)
  places.any fun i => places.all fun j => (reach i).contains j

def ccPartRule (book : ℕ → ℕ) (s r : ℕ) : Bool :=
  let w := (ccWitnessAt) r
  let i := (w / 8) % 8
  let j := w % 8
  let f := fun k => (ccChunk) (w / 64) k 3
  let h := ((ccMembers) s).filter fun g => (List.range 5).all fun k => f ((ccDigit book) g k) == f k
  let test := fun (p : ℕ → ℤ) => (h.map fun g =>
    (if (ccDigit book) g i = j then p g else 0) + (if (ccDigit book) g j = i then p g else 0)).sum
  decide (i < j ∧ j < 5) && (f i == f j) && (ccBigger) (test ((ccRationalAt) r)) (test ((ccIrrationalAt) r))

def ccTagRule (book : ℕ → ℕ) (table : ℕ → ℕ) (s r : ℕ) : Bool :=
  let h := (ccMembers) s
  let k := (ccKindAt) r
  let g := (ccWitnessAt) r
  let bad := fun i => (i != 0) && (ccPositiveAt) r i
  if s = 1 then k == 0
  else if !(h.any bad) then (k == 1) && (ccNormalRule book table) s r
  else if k = 2 then (ccProductRule book table) s r
  else if k = 3 then (ccMarked) s g && bad g && (ccOneCycle book table) g
  else (k == 4) && (h.all fun i => !(bad i && (ccOneCycle book table) i)) && (ccPartRule book) s r

def ccRowRule (book : ℕ → ℕ) (table : ℕ → ℕ) (clist : ℕ → List ℕ) (colour : ℕ → ℕ) (ctable : ℕ → List ℕ) (s r : ℕ) : Bool :=
  let h := (ccMembers) s
  let cls := clist s
  let d := (ccDegAt) r
  let inner := fun t => (h.map fun i => (ccResidue) r i * (ccResidue) t ((ccInverseAt book) i)).sum % 601
  decide (0 < d ∧ d*d ≤ h.length ∧ (ccEigenAt) r < 601) &&
    ((ccResidue) r 0 == d) && (cls.all ((ccCentralRule book table colour) s r)) &&
    ((ccRealAt) r == cls.all ((ccReflects book colour) s r)) &&
    ((ctable s).all fun t => inner t == if t = r then h.length else 0) && (ccTagRule book table) s r

def ccCheckClasses (book : ℕ → ℕ) (table : ℕ → ℕ) (clist : ℕ → List ℕ) (colour : ℕ → ℕ) (ctable : ℕ → List ℕ) (s : ℕ) : Bool :=
  let h := (ccMembers) s
  let cls := clist s
  let orbit := fun g => h.foldl (fun v k => (ccPutBit) v ((ccByPerm book table) k g)) 0
  let rows := ctable s
  ((cls.zipIdx).all fun p => (ccMarked) s p.1 &&
    (h.all fun k => (ccClassAt colour) s ((ccByPerm book table) k p.1) == p.2)) &&
    (cls.foldl (fun v g => v ||| orbit g) 0 == s) &&
    (rows.length == cls.length) && decide (rows.map (ccEigenAt)).Nodup &&
    ((rows.map fun r => (ccDegAt) r * (ccDegAt) r).sum == h.length) && rows.all ((ccRowRule book table clist colour ctable) s)

def ccCensusLine (inventory : List ℕ) (sizes : ℕ → ℕ) (ctable : ℕ → List ℕ) (j : ℕ) : List ℕ :=
  let groups := inventory.map fun s => (ccMassAt sizes) s j
  let count := fun (p : ℕ → Bool) =>
    (inventory.map fun s => (ccMassAt sizes) s j * ((ctable s).filter p).length).sum
  let howMany := fun i => count (fun r => (ccKindAt) r == i)
  [groups.sum,(groups.filter fun k => k != 0).length,count (fun _ => true),
   howMany 0,howMany 1,howMany 2,howMany 3,howMany 4,
   count (fun r => (ccRealAt) r && decide ((ccKindAt) r ≤ 2))]

end QuantumImmanantPetz
