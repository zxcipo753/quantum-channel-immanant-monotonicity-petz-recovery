module

public import QuantumImmanantPetz.SevenBasis

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The subscript on each minor lists its remaining columns. The rows
are the terminal segment of the same length. Each reduction is a
polynomial identity modulo the fifth cyclotomic polynomial. -/

private theorem tensorMinor_0 (z : ℂ) :
    photonMinor (tensorSeven z) ![6] ![0] = 1 := by
  rw [photon_one]
  change (((1*1 + z*0) * (1*1 + 0*z^4)) : ℂ) = _
  ring

private theorem tensorMinor_1 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![1] = 1 := by
  rw [photon_one]
  change (((1*0 + z*1) * (0*1 + 1*z^4)) : ℂ) = _
  linear_combination (-1 + z) * hz

private theorem tensorMinor_2 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![2] = 1 - z^2 - z^3 := by
  rw [photon_one]
  change (((1*1 + z*1) * (1*1 + 1*z^4)) : ℂ) = _
  linear_combination (z) * hz

private theorem tensorMinor_3 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![3] = 2 + z^2 + z^3 := by
  rw [photon_one]
  change (((1*1 + z*z) * (1*1 + z^4*z^4)) : ℂ) = _
  linear_combination (-1 + z - z^3 + z^4 - z^5 + z^6) * hz

private theorem tensorMinor_4 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![4] = 2 + z^2 + z^3 := by
  rw [photon_one]
  change (((1*1 + z*z^2) * (1*1 + z^3*z^4)) : ℂ) = _
  linear_combination (-1 + z - z^2 + z^3 - z^5 + z^6) * hz

private theorem tensorMinor_5 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![5] = 1 - z^2 - z^3 := by
  rw [photon_one]
  change (((1*1 + z*z^3) * (1*1 + z^2*z^4)) : ℂ) = _
  linear_combination (z^2 - z^5 + z^6) * hz

private theorem tensorMinor_6 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![6] ![6] = 4 := by
  rw [photon_one]
  change (((1*1 + z*z^4) * (1*1 + z*z^4)) : ℂ) = _
  linear_combination (-3 + 3*z - z^5 + z^6) * hz

private theorem tensorMinor_01 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,1] = 2 := by
  rw [photon_expand_2,
    tensorMinor_1 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (1) +
    ((1*0 + z^2*1) * (0*1 + 1*z^3)) * (1) : ℂ) = _
  linear_combination (-1 + z) * hz

private theorem tensorMinor_02 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,2] = 3 := by
  rw [photon_expand_2,
    tensorMinor_2 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*1) * (1*1 + 1*z^3)) * (1) : ℂ) = _
  linear_combination (-1 + z) * hz

private theorem tensorMinor_12 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![1,2] = 3 := by
  rw [photon_expand_2,
    tensorMinor_2 z hz,tensorMinor_1 z hz]
  change (((1*0 + z^2*1) * (0*1 + 1*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*1) * (1*1 + 1*z^3)) * (1) : ℂ) = _
  linear_combination (-2 + 2*z + z^2 - z^4) * hz

private theorem tensorMinor_03 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,3] = 4 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_2,
    tensorMinor_3 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (1) : ℂ) = _
  linear_combination (-1 + z - z^2 + z^3 - z^5 + z^6) * hz

private theorem tensorMinor_13 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![1,3] = 4 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_2,
    tensorMinor_3 z hz,tensorMinor_1 z hz]
  change (((1*0 + z^2*1) * (0*1 + 1*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (1) : ℂ) = _
  linear_combination (-3 + 3*z - 2*z^2 + z^3 + z^4 - z^5 + z^6) * hz

private theorem tensorMinor_23 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![2,3] = 6 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_2,
    tensorMinor_3 z hz,tensorMinor_2 z hz]
  change (((1*1 + z^2*1) * (1*1 + 1*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (1 - z^2 - z^3) : ℂ) = _
  linear_combination (-3 + 3*z - z^2 + z^3 + z^4 - z^5 + z^7 - z^9) * hz

private theorem tensorMinor_04 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,4] = 3 := by
  rw [photon_expand_2,
    tensorMinor_4 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (1) : ℂ) = _
  linear_combination (z^2 - z^5 + z^6) * hz

private theorem tensorMinor_14 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![1,4] = 3 := by
  rw [photon_expand_2,
    tensorMinor_4 z hz,tensorMinor_1 z hz]
  change (((1*0 + z^2*1) * (0*1 + 1*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (1) : ℂ) = _
  linear_combination (-2 + 2*z + z^4 - z^5 + z^6) * hz

private theorem tensorMinor_24 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![2,4] = 7 := by
  rw [photon_expand_2,
    tensorMinor_4 z hz,tensorMinor_2 z hz]
  change (((1*1 + z^2*1) * (1*1 + 1*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (1 - z^2 - z^3) : ℂ) = _
  linear_combination (-4 + 4*z + 2*z^2 - 2*z^5 + z^6 + z^7 - z^9) * hz

private theorem tensorMinor_34 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![3,4] = 6 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_2,
    tensorMinor_4 z hz,tensorMinor_3 z hz]
  change (((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (2 + z^2 + z^3) +
    ((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (2 + z^2 + z^3) : ℂ) = _
  linear_combination (-2 + 2*z - z^2 + 2*z^3 + z^4 - 3*z^5 + 5*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_05 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,5] = 5 - z^2 - z^3 := by
  rw [photon_expand_2,
    tensorMinor_5 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (1) : ℂ) = _
  linear_combination (-3 + 3*z - z^5 + z^6) * hz

private theorem tensorMinor_15 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![1,5] = 5 - z^2 - z^3 := by
  rw [photon_expand_2,
    tensorMinor_5 z hz,tensorMinor_1 z hz]
  change (((1*0 + z^2*1) * (0*1 + 1*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (1) : ℂ) = _
  linear_combination (-4 + 4*z + z^2 - z^4 - z^5 + z^6) * hz

private theorem tensorMinor_25 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![2,5] = 5 - 4*z^2 - 4*z^3 := by
  rw [photon_expand_2,
    tensorMinor_5 z hz,tensorMinor_2 z hz]
  change (((1*1 + z^2*1) * (1*1 + 1*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (1 - z^2 - z^3) : ℂ) = _
  linear_combination (-3 + 3*z + 3*z^2 - 4*z^4 - z^5 + z^6 + z^7 - z^9) * hz

private theorem tensorMinor_35 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![3,5] = 9 + 4*z^2 + 4*z^3 := by
  rw [photon_expand_2,
    tensorMinor_5 z hz,tensorMinor_3 z hz]
  change (((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (2 + z^2 + z^3) : ℂ) = _
  linear_combination (-6 + 6*z - 4*z^2 + z^3 + 3*z^4 - 3*z^5 + 2*z^6) * hz

private theorem tensorMinor_45 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![4,5] = 10 + z^2 + z^3 := by
  rw [photon_expand_2,
    tensorMinor_5 z hz,tensorMinor_4 z hz]
  change (((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (1 - z^2 - z^3) +
    ((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (2 + z^2 + z^3) : ℂ) = _
  linear_combination (-7 + 7*z - z^2 + 2*z^4 - 4*z^5 + 3*z^6) * hz

private theorem tensorMinor_06 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![0,6] = 5 - z^2 - z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_0 z]
  change (((1*1 + z^2*0) * (1*1 + 0*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (1) : ℂ) = _
  linear_combination (z^2 - z^5 + z^6) * hz

private theorem tensorMinor_16 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![1,6] = 5 - z^2 - z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_1 z hz]
  change (((1*0 + z^2*1) * (0*1 + 1*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (1) : ℂ) = _
  linear_combination (-4 + 4*z + z^2 - z^5 + z^6) * hz

private theorem tensorMinor_26 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![2,6] = 10 + z^2 + z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_2 z hz]
  change (((1*1 + z^2*1) * (1*1 + 1*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (1 - z^2 - z^3) : ℂ) = _
  linear_combination (-5 + 5*z + 2*z^2 - z^4 - 2*z^5 + z^6 + z^7 - z^9) * hz

private theorem tensorMinor_36 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![3,6] = 9 + 4*z^2 + 4*z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_3 z hz]
  change (((1*1 + z^2*z) * (1*1 + z^4*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (2 + z^2 + z^3) : ℂ) = _
  linear_combination (-3 + 3*z - 3*z^2 + 4*z^3 + z^4 - 5*z^5 + 6*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_46 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![4,6] = 5 - 4*z^2 - 4*z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_4 z hz]
  change (((1*1 + z^2*z^2) * (1*1 + z^3*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (2 + z^2 + z^3) : ℂ) = _
  linear_combination (1 - z + 5*z^2 + z^4 - 5*z^5 + 6*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_56 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![5,6] ![5,6] = 18 - 3*z^2 - 3*z^3 := by
  rw [photon_expand_2,
    tensorMinor_6 z hz,tensorMinor_5 z hz]
  change (((1*1 + z^2*z^3) * (1*1 + z^2*z^3)) * (4) +
    ((1*1 + z^2*z^4) * (1*1 + z*z^3)) * (1 - z^2 - z^3) : ℂ) = _
  linear_combination (-13 + 13*z + 2*z^2 - z^4 - 6*z^5 + 5*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_012 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,1,2] = 10 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    tensorMinor_12 z hz,tensorMinor_02 z hz,tensorMinor_01 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (3) +
    (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (3) +
    ((1*1 + z^3*1) * (1*1 + 1*z^2)) * (2)) : ℂ) = _
  linear_combination (-5 + 5*z) * hz

private theorem tensorMinor_013 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,1,3] = 10 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    tensorMinor_13 z hz,tensorMinor_03 z hz,tensorMinor_01 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (4 + 2*z^2 + 2*z^3) +
    (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (4 + 2*z^2 + 2*z^3) +
    ((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (2)) : ℂ) = _
  linear_combination (-4 + 4*z + 2*z^4 - 2*z^5 + 2*z^6) * hz

private theorem tensorMinor_023 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,2,3] = 19 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_23 z hz,tensorMinor_03 z hz,tensorMinor_02 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (6 + 3*z^2 + 3*z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (4 + 2*z^2 + 2*z^3) +
    ((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (3)) : ℂ) = _
  linear_combination (-6 + 6*z + 3*z^2 + 2*z^4 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_123 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,2,3] = 19 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_23 z hz,tensorMinor_13 z hz,tensorMinor_12 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (6 + 3*z^2 + 3*z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (4 + 2*z^2 + 2*z^3) +
    ((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (3)) : ℂ) = _
  linear_combination (-12 + 12*z + 5*z^4 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_014 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,1,4] = 14 := by
  rw [photon_expand_3,
    tensorMinor_14 z hz,tensorMinor_04 z hz,tensorMinor_01 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (3) +
    (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (3) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (2)) : ℂ) = _
  linear_combination (-9 + 9*z - 2*z^5 + 2*z^6) * hz

private theorem tensorMinor_024 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,2,4] = 25 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_24 z hz,tensorMinor_04 z hz,tensorMinor_02 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (7) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (3) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (3)) : ℂ) = _
  linear_combination (-12 + 12*z - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_124 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,2,4] = 25 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_24 z hz,tensorMinor_14 z hz,tensorMinor_12 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (7) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (3) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (3)) : ℂ) = _
  linear_combination (-19 + 19*z - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_034 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,3,4] = 25 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_34 z hz,tensorMinor_04 z hz,tensorMinor_03 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (6 + 3*z^2 + 3*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (3) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-12 + 12*z - 3*z^2 + 6*z^4 - 7*z^5 + 7*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_134 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,3,4] = 25 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_34 z hz,tensorMinor_14 z hz,tensorMinor_13 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (6 + 3*z^2 + 3*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (3) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-18 + 18*z - 6*z^2 + 9*z^4 - 7*z^5 + 7*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,3,4] = 46 + 14*z^2 + 14*z^3 := by
  rw [photon_expand_3,
    tensorMinor_34 z hz,tensorMinor_24 z hz,tensorMinor_23 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (6 + 3*z^2 + 3*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (7) +
    ((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (6 + 3*z^2 + 3*z^3)) : ℂ) = _
  linear_combination (-27 + 27*z - 2*z^2 + 12*z^4 - 13*z^5 + 13*z^6 - 3*z^7 + 3*z^9) * hz

private theorem tensorMinor_015 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,1,5] = 12 - 4*z^2 - 4*z^3 := by
  rw [photon_expand_3,
    tensorMinor_15 z hz,tensorMinor_05 z hz,tensorMinor_01 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (5 - z^2 - z^3) +
    (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (2)) : ℂ) = _
  linear_combination (-5 + 5*z + 3*z^2 - z^4 - 2*z^5 + 2*z^6) * hz

private theorem tensorMinor_025 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,2,5] = 17 - 3*z^2 - 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_25 z hz,tensorMinor_05 z hz,tensorMinor_02 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (3)) : ℂ) = _
  linear_combination (-4 + 4*z + 3*z^2 - z^4 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_125 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,2,5] = 17 - 3*z^2 - 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_25 z hz,tensorMinor_15 z hz,tensorMinor_12 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (3)) : ℂ) = _
  linear_combination (-9 + 9*z + 7*z^2 - 5*z^4 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_035 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,3,5] = 17 - 3*z^2 - 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_35 z hz,tensorMinor_05 z hz,tensorMinor_03 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (1 - z + 8*z^2 + z^4 - 8*z^5 + 9*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_135 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,3,5] = 17 - 3*z^2 - 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_35 z hz,tensorMinor_15 z hz,tensorMinor_13 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-8 + 8*z + 4*z^2 + 5*z^4 - 8*z^5 + 9*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,3,5] = 34 := by
  rw [photon_expand_3,
    tensorMinor_35 z hz,tensorMinor_25 z hz,tensorMinor_23 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - 4*z^2 - 4*z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (6 + 3*z^2 + 3*z^3)) : ℂ) = _
  linear_combination (-14 + 14*z + 12*z^2 + 3*z^4 - 12*z^5 + 11*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_045 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,4,5] = 33 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_45 z hz,tensorMinor_05 z hz,tensorMinor_04 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (3)) : ℂ) = _
  linear_combination (-15 + 15*z + 6*z^2 - 3*z^4 - 8*z^5 + 8*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_145 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,4,5] = 33 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_45 z hz,tensorMinor_15 z hz,tensorMinor_14 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (3)) : ℂ) = _
  linear_combination (-25 + 25*z + 5*z^2 - 2*z^4 - 8*z^5 + 8*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,4,5] = 48 - 12*z^2 - 12*z^3 := by
  rw [photon_expand_3,
    tensorMinor_45 z hz,tensorMinor_25 z hz,tensorMinor_24 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (5 - 4*z^2 - 4*z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (7)) : ℂ) = _
  linear_combination (-26 + 26*z + 19*z^2 - 11*z^4 - 12*z^5 + 12*z^6 + 4*z^7 - 4*z^9) * hz

private theorem tensorMinor_345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![3,4,5] = 48 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_45 z hz,tensorMinor_35 z hz,tensorMinor_34 z hz]
  change (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (9 + 4*z^2 + 4*z^3) +
    ((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (6 + 3*z^2 + 3*z^3)) : ℂ) = _
  linear_combination (-23 + 23*z + 16*z^4 - 21*z^5 + 25*z^6 - 8*z^7 + 8*z^9) * hz

private theorem tensorMinor_016 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,1,6] = 14 := by
  rw [photon_expand_3,
    tensorMinor_16 z hz,tensorMinor_06 z hz,tensorMinor_01 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (5 - z^2 - z^3) +
    (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (2)) : ℂ) = _
  linear_combination (-7 + 7*z - z^2 + 2*z^3 - z^4 - 2*z^5 + 2*z^6) * hz

private theorem tensorMinor_026 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,2,6] = 25 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_26 z hz,tensorMinor_06 z hz,tensorMinor_02 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (3)) : ℂ) = _
  linear_combination (-7 + 7*z - 3*z^2 + 3*z^3 - z^4 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_126 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,2,6] = 25 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_26 z hz,tensorMinor_16 z hz,tensorMinor_12 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (10 + z^2 + z^3) +
    (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (3)) : ℂ) = _
  linear_combination (-17 + 17*z - 4*z^2 + 3*z^3 - 3*z^5 + 3*z^6) * hz

private theorem tensorMinor_036 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,3,6] = 25 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_36 z hz,tensorMinor_06 z hz,tensorMinor_03 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-7 + 7*z + 2*z^2 + 4*z^3 - z^4 - 10*z^5 + 11*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_136 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,3,6] = 25 + 3*z^2 + 3*z^3 := by
  rw [photon_expand_3,
    tensorMinor_36 z hz,tensorMinor_16 z hz,tensorMinor_13 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (4 + 2*z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-16 + 16*z - 2*z^2 + 4*z^3 + 3*z^4 - 10*z^5 + 11*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,3,6] = 46 + 14*z^2 + 14*z^3 := by
  rw [photon_expand_3,
    tensorMinor_36 z hz,tensorMinor_26 z hz,tensorMinor_23 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (9 + 4*z^2 + 4*z^3) +
    (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (10 + z^2 + z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (6 + 3*z^2 + 3*z^3)) : ℂ) = _
  linear_combination (-21 + 21*z + 3*z^2 + 6*z^3 + 5*z^4 - 15*z^5 + 19*z^6 - 4*z^7 + 4*z^9) * hz

private theorem tensorMinor_046 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,4,6] = 31 - 5*z^2 - 5*z^3 := by
  rw [photon_expand_3,
    tensorMinor_46 z hz,tensorMinor_06 z hz,tensorMinor_04 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (3)) : ℂ) = _
  linear_combination (-18 + 18*z + 3*z^3 - 3*z^4 - 8*z^5 + 8*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_146 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,4,6] = 31 - 5*z^2 - 5*z^3 := by
  rw [photon_expand_3,
    tensorMinor_46 z hz,tensorMinor_16 z hz,tensorMinor_14 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (3)) : ℂ) = _
  linear_combination (-23 + 23*z + 4*z^2 + 3*z^3 - 7*z^4 - 8*z^5 + 8*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,4,6] = 60 + 12*z^2 + 12*z^3 := by
  rw [photon_expand_3,
    tensorMinor_46 z hz,tensorMinor_26 z hz,tensorMinor_24 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (10 + z^2 + z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (7)) : ℂ) = _
  linear_combination (-38 + 38*z - 10*z^2 + 7*z^3 - z^4 - 17*z^5 + 17*z^6 - z^7 + z^9) * hz

private theorem tensorMinor_346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![3,4,6] = 60 + 12*z^2 + 12*z^3 := by
  rw [photon_expand_3,
    tensorMinor_46 z hz,tensorMinor_36 z hz,tensorMinor_34 z hz]
  change (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (5 - 4*z^2 - 4*z^3) +
    (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (9 + 4*z^2 + 4*z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (6 + 3*z^2 + 3*z^3)) : ℂ) = _
  linear_combination (-40 + 40*z - 9*z^2 + 6*z^3 + 8*z^4 - 24*z^5 + 23*z^6 - 3*z^7 + 3*z^9) * hz

private theorem tensorMinor_056 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![0,5,6] = 33 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_56 z hz,tensorMinor_06 z hz,tensorMinor_05 z hz]
  change (((1*1 + z^3*0) * (1*1 + 0*z^2)) * (18 - 3*z^2 - 3*z^3) +
    (((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (5 - z^2 - z^3)) : ℂ) = _
  linear_combination (-5 + 5*z + z^2 + 5*z^3 - z^4 - 11*z^5 + 9*z^6 + 2*z^7 - 2*z^9) * hz

private theorem tensorMinor_156 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![1,5,6] = 33 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_3,
    tensorMinor_56 z hz,tensorMinor_16 z hz,tensorMinor_15 z hz]
  change (((1*0 + z^3*1) * (0*1 + 1*z^2)) * (18 - 3*z^2 - 3*z^3) +
    (((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (5 - z^2 - z^3)) : ℂ) = _
  linear_combination (-23 + 23*z + 4*z^2 + 5*z^3 - 4*z^4 - 11*z^5 + 9*z^6 + 2*z^7 - 2*z^9) * hz

private theorem tensorMinor_256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![2,5,6] = 48 + 8*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    tensorMinor_56 z hz,tensorMinor_26 z hz,tensorMinor_25 z hz]
  change (((1*1 + z^3*1) * (1*1 + 1*z^2)) * (18 - 3*z^2 - 3*z^3) +
    (((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (10 + z^2 + z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (5 - 4*z^2 - 4*z^3)) : ℂ) = _
  linear_combination (-15 + 15*z + 4*z^2 + 5*z^3 - 2*z^4 - 14*z^5 + 11*z^6 + 3*z^7 - 3*z^9) * hz

private theorem tensorMinor_356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![3,5,6] = 48 - 12*z^2 - 12*z^3 := by
  rw [photon_expand_3,
    tensorMinor_56 z hz,tensorMinor_36 z hz,tensorMinor_35 z hz]
  change (((1*1 + z^3*z) * (1*1 + z^4*z^2)) * (18 - 3*z^2 - 3*z^3) +
    (((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (9 + 4*z^2 + 4*z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (9 + 4*z^2 + 4*z^3)) : ℂ) = _
  linear_combination (-12 + 12*z + 17*z^2 + 9*z^3 + z^4 - 35*z^5 + 40*z^6 - 5*z^7 + 5*z^9) * hz

private theorem tensorMinor_456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![4,5,6] ![4,5,6] = 102 - 14*z^2 - 14*z^3 := by
  rw [photon_expand_3,
    tensorMinor_56 z hz,tensorMinor_46 z hz,tensorMinor_45 z hz]
  change (((1*1 + z^3*z^2) * (1*1 + z^3*z^2)) * (18 - 3*z^2 - 3*z^3) +
    (((1*1 + z^3*z^3) * (1*1 + z^2*z^2)) * (5 - 4*z^2 - 4*z^3) +
    ((1*1 + z^3*z^4) * (1*1 + z*z^2)) * (10 + z^2 + z^3)) : ℂ) = _
  linear_combination (-69 + 69*z + 8*z^2 + 10*z^3 - 13*z^4 - 37*z^5 + 34*z^6 + 6*z^7 - 6*z^9) * hz

private theorem tensorMinor_0123 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,2,3] = 86 + 14*z^2 + 14*z^3 := by
  rw [photon_expand_4,
    tensorMinor_123 z hz,tensorMinor_023 z hz,tensorMinor_013 z hz,tensorMinor_012 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (19 + 6*z^2 + 6*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (19 + 6*z^2 + 6*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (10 + 2*z^2 + 2*z^3) +
    ((1*1 + z^4*z) * (1*1 + z^4*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-47 + 57*z - 14*z^2 + 2*z^3 + 14*z^4 - 10*z^5 + 10*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_0124 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,2,4] = 72 - 14*z^2 - 14*z^3 := by
  rw [photon_expand_4,
    tensorMinor_124 z hz,tensorMinor_024 z hz,tensorMinor_014 z hz,tensorMinor_012 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (14) +
    ((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-23 + 37*z + 5*z^2 + 5*z^4 - 8*z^5 + 10*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_0134 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,3,4] = 114 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_134 z hz,tensorMinor_034 z hz,tensorMinor_014 z hz,tensorMinor_013 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (14) +
    ((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-65 + 65*z + 10*z^4 - 22*z^5 + 24*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_0234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,3,4] = 176 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_234 z hz,tensorMinor_034 z hz,tensorMinor_024 z hz,tensorMinor_023 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (46 + 14*z^2 + 14*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-61 + 86*z - 4*z^2 + 8*z^3 + 23*z^4 - 38*z^5 + 44*z^6 - 9*z^7 + 9*z^9) * hz

private theorem tensorMinor_1234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,3,4] = 176 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_234 z hz,tensorMinor_134 z hz,tensorMinor_124 z hz,tensorMinor_123 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (46 + 14*z^2 + 14*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-107 + 132*z - 18*z^2 + 8*z^3 + 37*z^4 - 38*z^5 + 44*z^6 - 9*z^7 + 9*z^9) * hz

private theorem tensorMinor_0125 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,2,5] = 72 - 14*z^2 - 14*z^3 := by
  rw [photon_expand_4,
    tensorMinor_125 z hz,tensorMinor_025 z hz,tensorMinor_015 z hz,tensorMinor_012 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (12 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-33 + 45*z - 3*z^2 + 6*z^3 - 7*z^4 - 10*z^5 + 12*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_0135 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,3,5] = 104 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_135 z hz,tensorMinor_035 z hz,tensorMinor_015 z hz,tensorMinor_013 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (12 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-65 + 65*z + 5*z^2 + 10*z^3 - 15*z^4 - 22*z^5 + 24*z^6 + 2*z^7 - 2*z^9) * hz

private theorem tensorMinor_0235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,3,5] = 166 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_235 z hz,tensorMinor_035 z hz,tensorMinor_025 z hz,tensorMinor_023 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (34) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-79 + 96*z - 7*z^2 + 16*z^3 - 12*z^4 - 36*z^5 + 42*z^6 - 3*z^7 + 3*z^9) * hz

private theorem tensorMinor_1235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,3,5] = 166 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_235 z hz,tensorMinor_135 z hz,tensorMinor_125 z hz,tensorMinor_123 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (34) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (17 - 3*z^2 - 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-113 + 130*z - 7*z^2 + 16*z^3 - 12*z^4 - 36*z^5 + 42*z^6 - 3*z^7 + 3*z^9) * hz

private theorem tensorMinor_0145 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,4,5] = 110 - 18*z^2 - 18*z^3 := by
  rw [photon_expand_4,
    tensorMinor_145 z hz,tensorMinor_045 z hz,tensorMinor_015 z hz,tensorMinor_014 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (12 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (14))) : ℂ) = _
  linear_combination (-51 + 51*z + 8*z^2 + 14*z^3 - 10*z^4 - 30*z^5 + 26*z^6 + 4*z^7 - 4*z^9) * hz

private theorem tensorMinor_0245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,4,5] = 160 - 52*z^2 - 52*z^3 := by
  rw [photon_expand_4,
    tensorMinor_245 z hz,tensorMinor_045 z hz,tensorMinor_025 z hz,tensorMinor_024 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 3*z^2 + 3*z^3))) : ℂ) = _
  linear_combination (-37 + 70*z + z^2 + 19*z^3 - 9*z^4 - 45*z^5 + 45*z^6) * hz

private theorem tensorMinor_1245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,4,5] = 160 - 52*z^2 - 52*z^3 := by
  rw [photon_expand_4,
    tensorMinor_245 z hz,tensorMinor_145 z hz,tensorMinor_125 z hz,tensorMinor_124 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 3*z^2 + 3*z^3))) : ℂ) = _
  linear_combination (-85 + 118*z + 13*z^2 + 19*z^3 - 21*z^4 - 45*z^5 + 45*z^6) * hz

private theorem tensorMinor_0345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,3,4,5] = 258 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_345 z hz,tensorMinor_045 z hz,tensorMinor_035 z hz,tensorMinor_034 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 8*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-135 + 135*z + 13*z^2 + 25*z^3 - 21*z^4 - 78*z^5 + 83*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_1345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,3,4,5] = 258 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_345 z hz,tensorMinor_145 z hz,tensorMinor_135 z hz,tensorMinor_134 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (17 - 3*z^2 - 3*z^3) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 8*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-183 + 183*z + 5*z^2 + 25*z^3 - 13*z^4 - 78*z^5 + 83*z^6 + z^7 - z^9) * hz

private theorem tensorMinor_2345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![2,3,4,5] = 372 - 54*z^2 - 54*z^3 := by
  rw [photon_expand_4,
    tensorMinor_345 z hz,tensorMinor_245 z hz,tensorMinor_235 z hz,tensorMinor_234 z hz]
  change (((1*1 + z^4*1) * (1*1 + 1*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (34) +
    ((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (46 + 14*z^2 + 14*z^3))) : ℂ) = _
  linear_combination (-196 + 244*z + 16*z^2 + 54*z^3 - 28*z^4 - 128*z^5 + 142*z^6 - 2*z^7 + 2*z^9) * hz

private theorem tensorMinor_0126 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,2,6] = 86 + 14*z^2 + 14*z^3 := by
  rw [photon_expand_4,
    tensorMinor_126 z hz,tensorMinor_026 z hz,tensorMinor_016 z hz,tensorMinor_012 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (25 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (14) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-37 + 51*z - 8*z^2 - 10*z^3 + 20*z^4 - 12*z^5 + 10*z^6 + 2*z^9) * hz

private theorem tensorMinor_0136 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,3,6] = 128 + 18*z^2 + 18*z^3 := by
  rw [photon_expand_4,
    tensorMinor_136 z hz,tensorMinor_036 z hz,tensorMinor_016 z hz,tensorMinor_013 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (14) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (10 + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (-79 + 79*z - 3*z^2 - 10*z^3 + 15*z^4 - 26*z^5 + 24*z^6 + 2*z^9) * hz

private theorem tensorMinor_0236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,3,6] = 212 + 52*z^2 + 52*z^3 := by
  rw [photon_expand_4,
    tensorMinor_236 z hz,tensorMinor_036 z hz,tensorMinor_026 z hz,tensorMinor_023 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (46 + 14*z^2 + 14*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-97 + 122*z - 27*z^2 - 16*z^3 + 52*z^4 - 50*z^5 + 44*z^6 - 8*z^7 + 14*z^9) * hz

private theorem tensorMinor_1236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,3,6] = 212 + 52*z^2 + 52*z^3 := by
  rw [photon_expand_4,
    tensorMinor_236 z hz,tensorMinor_136 z hz,tensorMinor_126 z hz,tensorMinor_123 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (46 + 14*z^2 + 14*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (25 + 3*z^2 + 3*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (19 + 6*z^2 + 6*z^3))) : ℂ) = _
  linear_combination (-143 + 168*z - 41*z^2 - 16*z^3 + 66*z^4 - 50*z^5 + 44*z^6 - 8*z^7 + 14*z^9) * hz

private theorem tensorMinor_0146 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,4,6] = 104 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_146 z hz,tensorMinor_046 z hz,tensorMinor_016 z hz,tensorMinor_014 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (14) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (14))) : ℂ) = _
  linear_combination (-45 + 45*z + 19*z^2 - 14*z^3 + 9*z^4 - 28*z^5 + 28*z^6) * hz

private theorem tensorMinor_0246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,4,6] = 166 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_246 z hz,tensorMinor_046 z hz,tensorMinor_026 z hz,tensorMinor_024 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (25 + 3*z^2 + 3*z^3))) : ℂ) = _
  linear_combination (-25 + 56*z + 22*z^2 - 30*z^3 + 31*z^4 - 45*z^5 + 50*z^6 - 8*z^7 + 11*z^9) * hz

private theorem tensorMinor_1246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,4,6] = 166 - 10*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_246 z hz,tensorMinor_146 z hz,tensorMinor_126 z hz,tensorMinor_124 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (25 + 3*z^2 + 3*z^3))) : ℂ) = _
  linear_combination (-85 + 116*z + 10*z^2 - 30*z^3 + 43*z^4 - 45*z^5 + 50*z^6 - 8*z^7 + 11*z^9) * hz

private theorem tensorMinor_0346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,3,4,6] = 264 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_346 z hz,tensorMinor_046 z hz,tensorMinor_036 z hz,tensorMinor_034 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (25 + 8*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-123 + 123*z + 37*z^2 - 25*z^3 + 21*z^4 - 86*z^5 + 81*z^6 + 2*z^7 + 6*z^9) * hz

private theorem tensorMinor_1346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,3,4,6] = 264 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_346 z hz,tensorMinor_146 z hz,tensorMinor_136 z hz,tensorMinor_134 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (31 - 5*z^2 - 5*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (25 + 8*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-183 + 183*z + 25*z^2 - 25*z^3 + 33*z^4 - 86*z^5 + 81*z^6 + 2*z^7 + 6*z^9) * hz

private theorem tensorMinor_2346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![2,3,4,6] = 426 + 54*z^2 + 54*z^3 := by
  rw [photon_expand_4,
    tensorMinor_346 z hz,tensorMinor_246 z hz,tensorMinor_236 z hz,tensorMinor_234 z hz]
  change (((1*1 + z^4*1) * (1*1 + 1*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (60 + 12*z^2 + 12*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (46 + 14*z^2 + 14*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (46 + 14*z^2 + 14*z^3))) : ℂ) = _
  linear_combination (-214 + 274*z - 16*z^2 - 34*z^3 + 122*z^4 - 152*z^5 + 152*z^6 - 26*z^7 + 40*z^9) * hz

private theorem tensorMinor_0156 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,1,5,6] = 114 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_156 z hz,tensorMinor_056 z hz,tensorMinor_016 z hz,tensorMinor_015 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*0 + z^4*1) * (0*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (14) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (12 - 4*z^2 - 4*z^3))) : ℂ) = _
  linear_combination (-55 + 55*z - 8*z^2 + 2*z^3 + 2*z^4 - 22*z^5 + 26*z^6 - 4*z^9) * hz

private theorem tensorMinor_0256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,2,5,6] = 176 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_256 z hz,tensorMinor_056 z hz,tensorMinor_026 z hz,tensorMinor_025 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (17 - 3*z^2 - 3*z^3))) : ℂ) = _
  linear_combination (-53 + 86*z - 19*z^2 + 2*z^3 + 8*z^4 - 39*z^5 + 50*z^6 - 8*z^7 + 5*z^9) * hz

private theorem tensorMinor_1256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,2,5,6] = 176 + 10*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    tensorMinor_256 z hz,tensorMinor_156 z hz,tensorMinor_126 z hz,tensorMinor_125 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*1) * (1*1 + 1*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 8*z^2 + 8*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (17 - 3*z^2 - 3*z^3))) : ℂ) = _
  linear_combination (-101 + 134*z - 27*z^2 + 2*z^3 + 16*z^4 - 39*z^5 + 50*z^6 - 8*z^7 + 5*z^9) * hz

private theorem tensorMinor_0356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,3,5,6] = 264 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_356 z hz,tensorMinor_056 z hz,tensorMinor_036 z hz,tensorMinor_035 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (17 - 3*z^2 - 3*z^3))) : ℂ) = _
  linear_combination (-141 + 141*z - 7*z^2 + 8*z^3 - 4*z^4 - 72*z^5 + 78*z^6 + 3*z^7 - 6*z^9) * hz

private theorem tensorMinor_1356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,3,5,6] = 264 + 6*z^2 + 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_356 z hz,tensorMinor_156 z hz,tensorMinor_136 z hz,tensorMinor_135 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (25 + 3*z^2 + 3*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (17 - 3*z^2 - 3*z^3))) : ℂ) = _
  linear_combination (-189 + 189*z + 5*z^2 + 8*z^3 - 16*z^4 - 72*z^5 + 78*z^6 + 3*z^7 - 6*z^9) * hz

private theorem tensorMinor_2356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![2,3,5,6] = 426 + 54*z^2 + 54*z^3 := by
  rw [photon_expand_4,
    tensorMinor_356 z hz,tensorMinor_256 z hz,tensorMinor_236 z hz,tensorMinor_235 z hz]
  change (((1*1 + z^4*1) * (1*1 + 1*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*z) * (1*1 + z^4*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (46 + 14*z^2 + 14*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (34))) : ℂ) = _
  linear_combination (-250 + 298*z - 58*z^2 + 46*z^4 - 128*z^5 + 142*z^6 - 22*z^7 + 22*z^9) * hz

private theorem tensorMinor_0456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![0,4,5,6] = 258 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_456 z hz,tensorMinor_056 z hz,tensorMinor_046 z hz,tensorMinor_045 z hz]
  change (((1*1 + z^4*0) * (1*1 + 0*z)) * (102 - 14*z^2 - 14*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (31 - 5*z^2 - 5*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (33 - 6*z^2 - 6*z^3))) : ℂ) = _
  linear_combination (-59 + 59*z + 8*z^2 - 2*z^3 + 21*z^4 - 97*z^5 + 92*z^6 + 11*z^7 - 17*z^9) * hz

private theorem tensorMinor_1456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![1,4,5,6] = 258 - 6*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    tensorMinor_456 z hz,tensorMinor_156 z hz,tensorMinor_146 z hz,tensorMinor_145 z hz]
  change (((1*0 + z^4*1) * (0*1 + 1*z)) * (102 - 14*z^2 - 14*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (33 - 6*z^2 - 6*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (31 - 5*z^2 - 5*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (33 - 6*z^2 - 6*z^3))) : ℂ) = _
  linear_combination (-161 + 161*z + 22*z^2 - 2*z^3 + 7*z^4 - 97*z^5 + 92*z^6 + 11*z^7 - 17*z^9) * hz

private theorem tensorMinor_2456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![2,4,5,6] = 372 - 54*z^2 - 54*z^3 := by
  rw [photon_expand_4,
    tensorMinor_456 z hz,tensorMinor_256 z hz,tensorMinor_246 z hz,tensorMinor_245 z hz]
  change (((1*1 + z^4*1) * (1*1 + 1*z)) * (102 - 14*z^2 - 14*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (48 + 8*z^2 + 8*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (60 + 12*z^2 + 12*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (48 - 12*z^2 - 12*z^3))) : ℂ) = _
  linear_combination (-114 + 216*z - 6*z^2 - 2*z^3 + 30*z^4 - 136*z^5 + 168*z^6 - 20*z^7 + 8*z^9) * hz

private theorem tensorMinor_3456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![3,4,5,6] ![3,4,5,6] = 704 := by
  rw [photon_expand_4,
    tensorMinor_456 z hz,tensorMinor_356 z hz,tensorMinor_346 z hz,tensorMinor_345 z hz]
  change (((1*1 + z^4*z) * (1*1 + z^4*z)) * (102 - 14*z^2 - 14*z^3) +
    (((1*1 + z^4*z^2) * (1*1 + z^3*z)) * (48 - 12*z^2 - 12*z^3) +
    (((1*1 + z^4*z^3) * (1*1 + z^2*z)) * (60 + 12*z^2 + 12*z^3) +
    ((1*1 + z^4*z^4) * (1*1 + z*z)) * (48 + 8*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-446 + 446*z + 42*z^2 + 12*z^3 + 2*z^4 - 278*z^5 + 270*z^6 + 14*z^7 - 6*z^9) * hz

private theorem tensorMinor_01234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,3,4] = 1080 + 60*z^2 + 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1234 z hz,tensorMinor_0234 z hz,tensorMinor_0134 z hz,tensorMinor_0124 z hz,tensorMinor_0123 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (114 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (72 - 14*z^2 - 14*z^3) +
    ((1*1 + 1*z^2) * (1*1 + z^3*1)) * (86 + 14*z^2 + 14*z^3)))) : ℂ) = _
  linear_combination (-114 + 186*z + 14*z^2 - 14*z^3) * hz

private theorem tensorMinor_01235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,3,5] = 1020 - 60*z^2 - 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1235 z hz,tensorMinor_0235 z hz,tensorMinor_0135 z hz,tensorMinor_0125 z hz,tensorMinor_0123 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (104 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (72 - 14*z^2 - 14*z^3) +
    ((1*1 + 1*z^3) * (1*1 + z^2*1)) * (86 + 14*z^2 + 14*z^3)))) : ℂ) = _
  linear_combination (-114 + 186*z + 14*z^2 - 14*z^3) * hz

private theorem tensorMinor_01245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,4,5] = 1020 - 60*z^2 - 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1245 z hz,tensorMinor_0245 z hz,tensorMinor_0145 z hz,tensorMinor_0125 z hz,tensorMinor_0124 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (160 - 52*z^2 - 52*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (160 - 52*z^2 - 52*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (110 - 18*z^2 - 18*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (72 - 14*z^2 - 14*z^3) +
    ((1*1 + 1*z^3) * (1*1 + z^2*1)) * (72 - 14*z^2 - 14*z^3)))) : ℂ) = _
  linear_combination (-116 + 116*z - 28*z^4) * hz

private theorem tensorMinor_01345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,3,4,5] = 1080 + 60*z^2 + 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1345 z hz,tensorMinor_0345 z hz,tensorMinor_0145 z hz,tensorMinor_0135 z hz,tensorMinor_0134 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (110 - 18*z^2 - 18*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (104 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^3) * (1*1 + z^2*1)) * (114 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-236 + 346*z + 18*z^2 - 18*z^3 - 18*z^4) * hz

private theorem tensorMinor_02345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,2,3,4,5] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2345 z hz,tensorMinor_0345 z hz,tensorMinor_0245 z hz,tensorMinor_0235 z hz,tensorMinor_0234 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (372 - 54*z^2 - 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (160 - 52*z^2 - 52*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (166 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^3) * (1*1 + z^2*1)) * (176 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-394 + 554*z + 52*z^2 - 52*z^3 - 52*z^4) * hz

private theorem tensorMinor_12345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![1,2,3,4,5] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2345 z hz,tensorMinor_1345 z hz,tensorMinor_1245 z hz,tensorMinor_1235 z hz,tensorMinor_1234 z hz]
  change (((1*0 + 1*1) * (0*1 + 1*1)) * (372 - 54*z^2 - 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (160 - 52*z^2 - 52*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (166 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^3) * (1*1 + z^2*1)) * (176 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-394 + 554*z + 52*z^2 - 52*z^3 - 52*z^4) * hz

private theorem tensorMinor_01236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,3,6] = 1080 + 60*z^2 + 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1236 z hz,tensorMinor_0236 z hz,tensorMinor_0136 z hz,tensorMinor_0126 z hz,tensorMinor_0123 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (212 + 52*z^2 + 52*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (212 + 52*z^2 + 52*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (128 + 18*z^2 + 18*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (86 + 14*z^2 + 14*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (86 + 14*z^2 + 14*z^3)))) : ℂ) = _
  linear_combination (28 + 144*z - 28*z^2 + 28*z^3 + 28*z^4) * hz

private theorem tensorMinor_01246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,4,6] = 1020 - 60*z^2 - 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1246 z hz,tensorMinor_0246 z hz,tensorMinor_0146 z hz,tensorMinor_0126 z hz,tensorMinor_0124 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (104 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (86 + 14*z^2 + 14*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (72 - 14*z^2 - 14*z^3)))) : ℂ) = _
  linear_combination (-114 + 186*z + 14*z^2 - 14*z^3) * hz

private theorem tensorMinor_01346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,3,4,6] = 1020 - 60*z^2 - 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1346 z hz,tensorMinor_0346 z hz,tensorMinor_0146 z hz,tensorMinor_0136 z hz,tensorMinor_0134 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (104 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (128 + 18*z^2 + 18*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (114 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-146 + 364*z + 18*z^4) * hz

private theorem tensorMinor_02346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,2,3,4,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2346 z hz,tensorMinor_0346 z hz,tensorMinor_0246 z hz,tensorMinor_0236 z hz,tensorMinor_0234 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (426 + 54*z^2 + 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (212 + 52*z^2 + 52*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (176 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-264 + 606*z + 52*z^4) * hz

private theorem tensorMinor_12346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![1,2,3,4,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2346 z hz,tensorMinor_1346 z hz,tensorMinor_1246 z hz,tensorMinor_1236 z hz,tensorMinor_1234 z hz]
  change (((1*0 + 1*1) * (0*1 + 1*1)) * (426 + 54*z^2 + 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (166 - 10*z^2 - 10*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (212 + 52*z^2 + 52*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (176 + 10*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-264 + 606*z + 52*z^4) * hz

private theorem tensorMinor_01256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,2,5,6] = 1080 + 60*z^2 + 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1256 z hz,tensorMinor_0256 z hz,tensorMinor_0156 z hz,tensorMinor_0126 z hz,tensorMinor_0125 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (114 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (86 + 14*z^2 + 14*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (72 - 14*z^2 - 14*z^3)))) : ℂ) = _
  linear_combination (-114 + 186*z + 14*z^2 - 14*z^3) * hz

private theorem tensorMinor_01356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,3,5,6] = 1020 - 60*z^2 - 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1356 z hz,tensorMinor_0356 z hz,tensorMinor_0156 z hz,tensorMinor_0136 z hz,tensorMinor_0135 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (114 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (128 + 18*z^2 + 18*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (104 - 10*z^2 - 10*z^3)))) : ℂ) = _
  linear_combination (-146 + 364*z + 18*z^4) * hz

private theorem tensorMinor_02356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,2,3,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2356 z hz,tensorMinor_0356 z hz,tensorMinor_0256 z hz,tensorMinor_0236 z hz,tensorMinor_0235 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (426 + 54*z^2 + 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (212 + 52*z^2 + 52*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (166 - 10*z^2 - 10*z^3)))) : ℂ) = _
  linear_combination (-264 + 606*z + 52*z^4) * hz

private theorem tensorMinor_12356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![1,2,3,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2356 z hz,tensorMinor_1356 z hz,tensorMinor_1256 z hz,tensorMinor_1236 z hz,tensorMinor_1235 z hz]
  change (((1*0 + 1*1) * (0*1 + 1*1)) * (426 + 54*z^2 + 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (212 + 52*z^2 + 52*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (166 - 10*z^2 - 10*z^3)))) : ℂ) = _
  linear_combination (-264 + 606*z + 52*z^4) * hz

private theorem tensorMinor_01456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,1,4,5,6] = 1080 + 60*z^2 + 60*z^3 := by
  rw [photon_expand_5,
    tensorMinor_1456 z hz,tensorMinor_0456 z hz,tensorMinor_0156 z hz,tensorMinor_0146 z hz,tensorMinor_0145 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*0 + 1*1) * (0*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (114 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (104 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (110 - 18*z^2 - 18*z^3)))) : ℂ) = _
  linear_combination (-236 + 346*z + 18*z^2 - 18*z^3 - 18*z^4) * hz

private theorem tensorMinor_02456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,2,4,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2456 z hz,tensorMinor_0456 z hz,tensorMinor_0256 z hz,tensorMinor_0246 z hz,tensorMinor_0245 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (372 - 54*z^2 - 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (166 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (160 - 52*z^2 - 52*z^3)))) : ℂ) = _
  linear_combination (-394 + 554*z + 52*z^2 - 52*z^3 - 52*z^4) * hz

private theorem tensorMinor_12456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![1,2,4,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_2456 z hz,tensorMinor_1456 z hz,tensorMinor_1256 z hz,tensorMinor_1246 z hz,tensorMinor_1245 z hz]
  change (((1*0 + 1*1) * (0*1 + 1*1)) * (372 - 54*z^2 - 54*z^3) +
    (((1*1 + 1*1) * (1*1 + 1*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (176 + 10*z^2 + 10*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (166 - 10*z^2 - 10*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (160 - 52*z^2 - 52*z^3)))) : ℂ) = _
  linear_combination (-394 + 554*z + 52*z^2 - 52*z^3 - 52*z^4) * hz

private theorem tensorMinor_03456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![0,3,4,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_3456 z hz,tensorMinor_0456 z hz,tensorMinor_0356 z hz,tensorMinor_0346 z hz,tensorMinor_0345 z hz]
  change (((1*1 + 1*0) * (1*1 + 0*1)) * (704) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (264 + 6*z^2 + 6*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (258 - 6*z^2 - 6*z^3)))) : ℂ) = _
  linear_combination (-552 + 1068*z + 12*z^2 - 12*z^3) * hz

private theorem tensorMinor_13456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![1,3,4,5,6] = 2300 := by
  rw [photon_expand_5,
    tensorMinor_3456 z hz,tensorMinor_1456 z hz,tensorMinor_1356 z hz,tensorMinor_1346 z hz,tensorMinor_1345 z hz]
  change (((1*0 + 1*1) * (0*1 + 1*1)) * (704) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (258 - 6*z^2 - 6*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (264 + 6*z^2 + 6*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (264 + 6*z^2 + 6*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (258 - 6*z^2 - 6*z^3)))) : ℂ) = _
  linear_combination (-552 + 1068*z + 12*z^2 - 12*z^3) * hz

private theorem tensorMinor_23456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![2,3,4,5,6] ![2,3,4,5,6] = 5480 := by
  rw [photon_expand_5,
    tensorMinor_3456 z hz,tensorMinor_2456 z hz,tensorMinor_2356 z hz,tensorMinor_2346 z hz,tensorMinor_2345 z hz]
  change (((1*1 + 1*1) * (1*1 + 1*1)) * (704) +
    (((1*1 + 1*z) * (1*1 + z^4*1)) * (372 - 54*z^2 - 54*z^3) +
    (((1*1 + 1*z^2) * (1*1 + z^3*1)) * (426 + 54*z^2 + 54*z^3) +
    (((1*1 + 1*z^3) * (1*1 + z^2*1)) * (426 + 54*z^2 + 54*z^3) +
    ((1*1 + 1*z^4) * (1*1 + z*1)) * (372 - 54*z^2 - 54*z^3)))) : ℂ) = _
  linear_combination (-1068 + 1812*z + 108*z^2 - 108*z^3) * hz

private theorem tensorMinor_012345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,1,2,3,4,5] = 6500 := by
  rw [photon_expand_6,
    tensorMinor_12345 z hz,tensorMinor_02345 z hz,tensorMinor_01345 z hz,tensorMinor_01245 z hz,tensorMinor_01235 z hz,tensorMinor_01234 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (2300) +
    (((0*0 + 1*1) * (0*0 + 1*1)) * (2300) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (1080 + 60*z^2 + 60*z^3) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (1020 - 60*z^2 - 60*z^3) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (1020 - 60*z^2 - 60*z^3) +
    ((0*1 + 1*z^3) * (1*0 + z^2*1)) * (1080 + 60*z^2 + 60*z^3))))) : ℂ) = _
  linear_combination (-3120 + 3120*z + 60*z^2 - 60*z^4) * hz

private theorem tensorMinor_012346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,1,2,3,4,6] = 6500 := by
  rw [photon_expand_6,
    tensorMinor_12346 z hz,tensorMinor_02346 z hz,tensorMinor_01346 z hz,tensorMinor_01246 z hz,tensorMinor_01236 z hz,tensorMinor_01234 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (2300) +
    (((0*0 + 1*1) * (0*0 + 1*1)) * (2300) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (1020 - 60*z^2 - 60*z^3) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (1020 - 60*z^2 - 60*z^3) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (1080 + 60*z^2 + 60*z^3) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (1080 + 60*z^2 + 60*z^3))))) : ℂ) = _
  linear_combination (-3180 + 3180*z - 60*z^2 + 60*z^4) * hz

private theorem tensorMinor_012356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,1,2,3,5,6] = 6500 := by
  rw [photon_expand_6,
    tensorMinor_12356 z hz,tensorMinor_02356 z hz,tensorMinor_01356 z hz,tensorMinor_01256 z hz,tensorMinor_01236 z hz,tensorMinor_01235 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (2300) +
    (((0*0 + 1*1) * (0*0 + 1*1)) * (2300) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (1020 - 60*z^2 - 60*z^3) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (1080 + 60*z^2 + 60*z^3) +
    (((0*1 + 1*z^3) * (1*0 + z^2*1)) * (1080 + 60*z^2 + 60*z^3) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (1020 - 60*z^2 - 60*z^3))))) : ℂ) = _
  linear_combination (-3180 + 3180*z - 60*z^2 + 60*z^4) * hz

private theorem tensorMinor_012456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,1,2,4,5,6] = 6500 := by
  rw [photon_expand_6,
    tensorMinor_12456 z hz,tensorMinor_02456 z hz,tensorMinor_01456 z hz,tensorMinor_01256 z hz,tensorMinor_01246 z hz,tensorMinor_01245 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (2300) +
    (((0*0 + 1*1) * (0*0 + 1*1)) * (2300) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (1080 + 60*z^2 + 60*z^3) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (1080 + 60*z^2 + 60*z^3) +
    (((0*1 + 1*z^3) * (1*0 + z^2*1)) * (1020 - 60*z^2 - 60*z^3) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (1020 - 60*z^2 - 60*z^3))))) : ℂ) = _
  linear_combination (-3120 + 3120*z + 60*z^2 - 60*z^4) * hz

private theorem tensorMinor_013456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,1,3,4,5,6] = 6500 := by
  rw [photon_expand_6,
    tensorMinor_13456 z hz,tensorMinor_03456 z hz,tensorMinor_01456 z hz,tensorMinor_01356 z hz,tensorMinor_01346 z hz,tensorMinor_01345 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (2300) +
    (((0*0 + 1*1) * (0*0 + 1*1)) * (2300) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (1080 + 60*z^2 + 60*z^3) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (1020 - 60*z^2 - 60*z^3) +
    (((0*1 + 1*z^3) * (1*0 + z^2*1)) * (1020 - 60*z^2 - 60*z^3) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (1080 + 60*z^2 + 60*z^3))))) : ℂ) = _
  linear_combination (-4200 + 4200*z) * hz

private theorem tensorMinor_023456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![0,2,3,4,5,6] = 11500 := by
  rw [photon_expand_6,
    tensorMinor_23456 z hz,tensorMinor_03456 z hz,tensorMinor_02456 z hz,tensorMinor_02356 z hz,tensorMinor_02346 z hz,tensorMinor_02345 z hz]
  change (((0*1 + 1*0) * (1*0 + 0*1)) * (5480) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (2300) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (2300) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (2300) +
    (((0*1 + 1*z^3) * (1*0 + z^2*1)) * (2300) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (2300))))) : ℂ) = _
  linear_combination (-9200 + 9200*z) * hz

private theorem tensorMinor_123456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (tensorSeven z) ![1,2,3,4,5,6] ![1,2,3,4,5,6] = 16980 := by
  rw [photon_expand_6,
    tensorMinor_23456 z hz,tensorMinor_13456 z hz,tensorMinor_12456 z hz,tensorMinor_12356 z hz,tensorMinor_12346 z hz,tensorMinor_12345 z hz]
  change (((0*0 + 1*1) * (0*0 + 1*1)) * (5480) +
    (((0*1 + 1*1) * (1*0 + 1*1)) * (2300) +
    (((0*1 + 1*z) * (1*0 + z^4*1)) * (2300) +
    (((0*1 + 1*z^2) * (1*0 + z^3*1)) * (2300) +
    (((0*1 + 1*z^3) * (1*0 + z^2*1)) * (2300) +
    ((0*1 + 1*z^4) * (1*0 + z*1)) * (2300))))) : ℂ) = _
  linear_combination (-9200 + 9200*z) * hz

theorem tensorSeven_permanent (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    (tensorSeven z).permanent = 49480 := by
  rw [← photon_all,photon_expand_7,
    tensorMinor_123456 z hz,tensorMinor_023456 z hz,tensorMinor_013456 z hz,tensorMinor_012456 z hz,tensorMinor_012356 z hz,tensorMinor_012346 z hz,tensorMinor_012345 z hz]
  change (((1*1 + 0*0) * (1*1 + 0*0)) * (16980) +
    (((1*0 + 0*1) * (0*1 + 1*0)) * (11500) +
    (((1*1 + 0*1) * (1*1 + 1*0)) * (6500) +
    (((1*1 + 0*z) * (1*1 + z^4*0)) * (6500) +
    (((1*1 + 0*z^2) * (1*1 + z^3*0)) * (6500) +
    (((1*1 + 0*z^3) * (1*1 + z^2*0)) * (6500) +
    ((1*1 + 0*z^4) * (1*1 + z*0)) * (6500)))))) : ℂ) = _
  ring

end QuantumImmanantPetz
