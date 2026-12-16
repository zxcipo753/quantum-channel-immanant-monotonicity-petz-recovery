module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Permutations are indexed by Lehmer rank, starting at zero. The
smaller symmetric groups fix an initial segment. Each three-bit digit
of a code is one image. Its remaining fields give the inverse index,
order and support. Every ordered pair is checked against composition.

A join witness lists products obtained from a subgroup and a new
element. It must produce a conjugate of a strictly larger listed group.
The same witness applies throughout the double coset and its inverse.
Thus a maximal listed subgroup contained in a proposed missing group
could be enlarged. Least masks prevent duplicate conjugacy classes.
The weights use the normalizers in each of the five symmetric groups. -/

def ccChunk (w i b : ℕ) : ℕ :=
  (w >>> (i*b)) % (1 <<< b)

def ccMarked (s i : ℕ) : Bool :=
  (ccChunk) s i 1 == 1

def ccPutBit (s i : ℕ) : ℕ :=
  s ||| (1 <<< i)

def ccIncluded (u v : ℕ) : Bool :=
  (u &&& v) == u

def ccMembers (u : ℕ) : List ℕ :=
  (List.range 120).filter ((ccMarked) u)

def ccDigit (book : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (ccChunk) (book i) j 3

def ccTimes (table : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (ccChunk) (table i) j 7

def ccInverseAt (book : ℕ → ℕ) (i : ℕ) : ℕ :=
  (book i >>> 15) % 128

def ccPeriodOf (book : ℕ → ℕ) (i : ℕ) : ℕ :=
  (book i >>> 22) % 8

def ccMotion (book : ℕ → ℕ) (i : ℕ) : ℕ :=
  (book i >>> 25) % 32

def ccByPerm (book : ℕ → ℕ) (table : ℕ → ℕ) (k i : ℕ) : ℕ :=
  (ccTimes table) ((ccTimes table) k i) ((ccInverseAt book) k)

def ccBySet (book : ℕ → ℕ) (table : ℕ → ℕ) (k s : ℕ) : ℕ :=
  ((ccMembers) s).foldl (fun u i => (ccPutBit) u ((ccByPerm book table) k i)) 0

def ccPwr (table : ℕ → ℕ) (g i : ℕ) : ℕ :=
  (List.range i).foldl (fun x _ => (ccTimes table) x g) 0

def ccValidateCode (book : ℕ → ℕ) (table : ℕ → ℕ) (g : ℕ) : Bool :=
  let a := List.range 5
  let f := (ccDigit book) g
  let lower := fun j => ((a.drop (j+1)).filter (fun k => decide (f k < f j))).length
  let p := (ccPeriodOf book) g
  (a.all fun i => decide (f i < 5) && ((ccMarked) ((ccMotion book) g) i == (f i != i))) &&
    decide (a.map f).Nodup &&
    (24*lower 0 + 6*lower 1 + 2*lower 2 + lower 3 == g) &&
    decide ((ccInverseAt book) g < 120) && ((ccTimes table) ((ccInverseAt book) g) g == 0) &&
    decide (0 < p ∧ p ≤ 6) && (600 % p == 0) && ((ccPwr table) g p == 0) &&
    ((List.range (p-1)).all fun k => (ccPwr table) g (k+1) != 0) &&
    ((List.range 120).all fun k => decide ((ccTimes table) g k < 120) &&
      a.all fun j => (ccDigit book) ((ccTimes table) g k) j == f ((ccDigit book) k j))

def ccClosedMask (table : ℕ → ℕ) (s : ℕ) : Bool :=
  let h := (ccMembers) s
  (ccMarked) s 0 && decide (s < 1 <<< 120) &&
    h.all fun i => h.all fun j => (ccMarked) s ((ccTimes table) i j)

def ccJoinClaim (book : ℕ → ℕ) (table : ℕ → ℕ) (inventory : List ℕ) (s : ℕ) (w : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let g := w.1
  let t := w.2.1
  let k := w.2.2.1
  let q := (ccBySet book table) k t
  let step := fun (v i : ℕ) =>
    let a := i / 128
    let b := i % 128
    if decide (a < 120 ∧ b < 120) && (ccMarked) v a && (ccMarked) v b
    then (ccPutBit) v ((ccTimes table) a b) else (ccPutBit) v 120
  let z := w.2.2.2.foldl step ((ccPutBit) s g)
  decide (g < 120 ∧ k < 120) && inventory.contains t && (ccIncluded) s q &&
    (s != q) && !((ccMarked) z 120) && (ccIncluded) q z

def ccExtensionSet (book : ℕ → ℕ) (table : ℕ → ℕ) (s g : ℕ) : ℕ :=
  let h := (ccMembers) s
  h.foldl (fun v a => h.foldl (fun u b =>
    (ccPutBit) ((ccPutBit) u ((ccTimes table) a ((ccTimes table) g b))) ((ccTimes table) a ((ccTimes table) ((ccInverseAt book) g) b))) v) 0

def ccMassAt (sizes : ℕ → ℕ) (s j : ℕ) : ℕ :=
  (ccChunk) (sizes s) j 8

def ccInventoryRule (book : ℕ → ℕ) (table : ℕ → ℕ) (inventory : List ℕ) (joins : ℕ → List (ℕ × ℕ × ℕ × List ℕ)) (sizes : ℕ → ℕ) (s : ℕ) : Bool :=
  let conjugates := (List.range 120).map fun k => (ccBySet book table) k s
  let smaller := fun (j n : ℕ) =>
    let mass := (ccMassAt sizes) s j
    let orbit := conjugates.take n
    (mass * (orbit.filter (fun t => t == s)).length ==
      (if s < 1 <<< n then n else 0)) &&
    (if n = 120 then true else
      conjugates.all fun t => decide (1 <<< n ≤ t) || orbit.contains t)
  (ccClosedMask table) s && (conjugates.all fun t => decide (s ≤ t)) &&
    (joins s).all ((ccJoinClaim book table inventory) s) &&
    ((joins s).foldl (fun v w => v ||| (ccExtensionSet book table) s w.1) s == (1 <<< 120)-1) &&
    smaller 0 1 && smaller 1 2 && smaller 2 6 && smaller 3 24 && smaller 4 120

end QuantumImmanantPetz
