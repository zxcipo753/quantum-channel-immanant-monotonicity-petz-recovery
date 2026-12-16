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

private theorem rawMinor_0 (z : ℂ) :
    photonMinor (rawSeven z) ![6] ![0] = 1 := by
  rw [photon_one]
  change ((1*1 + z*0) : ℂ) = _
  ring

private theorem rawMinor_1 (z : ℂ) :
    photonMinor (rawSeven z) ![6] ![1] = z := by
  rw [photon_one]
  change ((1*0 + z*1) : ℂ) = _
  ring

private theorem rawMinor_2 (z : ℂ) :
    photonMinor (rawSeven z) ![6] ![2] = 1 + z := by
  rw [photon_one]
  change ((1*1 + z*1) : ℂ) = _
  ring

private theorem rawMinor_3 (z : ℂ) :
    photonMinor (rawSeven z) ![6] ![3] = 1 + z^2 := by
  rw [photon_one]
  change ((1*1 + z*z) : ℂ) = _
  ring

private theorem rawMinor_4 (z : ℂ) :
    photonMinor (rawSeven z) ![6] ![4] = 1 + z^3 := by
  rw [photon_one]
  change ((1*1 + z*z^2) : ℂ) = _
  ring

private theorem rawMinor_5 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![6] ![5] = -z - z^2 - z^3 := by
  rw [photon_one]
  change ((1*1 + z*z^3) : ℂ) = _
  linear_combination (1) * hz

private theorem rawMinor_6 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![6] ![6] = 2 := by
  rw [photon_one]
  change ((1*1 + z*z^4) : ℂ) = _
  linear_combination (-1 + z) * hz

private theorem rawMinor_01 (z : ℂ) :
    photonMinor (rawSeven z) ![5,6] ![0,1] = z + z^2 := by
  rw [photon_expand_2,
    rawMinor_1 z,rawMinor_0 z]
  change ((1*1 + z^2*0) * (z) +
    (1*0 + z^2*1) * (1) : ℂ) = _
  ring

private theorem rawMinor_02 (z : ℂ) :
    photonMinor (rawSeven z) ![5,6] ![0,2] = 2 + z + z^2 := by
  rw [photon_expand_2,
    rawMinor_2 z,rawMinor_0 z]
  change ((1*1 + z^2*0) * (1 + z) +
    (1*1 + z^2*1) * (1) : ℂ) = _
  ring

private theorem rawMinor_12 (z : ℂ) :
    photonMinor (rawSeven z) ![5,6] ![1,2] = z + z^2 + 2*z^3 := by
  rw [photon_expand_2,
    rawMinor_2 z,rawMinor_1 z]
  change ((1*0 + z^2*1) * (1 + z) +
    (1*1 + z^2*1) * (z) : ℂ) = _
  ring

private theorem rawMinor_03 (z : ℂ) :
    photonMinor (rawSeven z) ![5,6] ![0,3] = 2 + z^2 + z^3 := by
  rw [photon_expand_2,
    rawMinor_3 z,rawMinor_0 z]
  change ((1*1 + z^2*0) * (1 + z^2) +
    (1*1 + z^2*z) * (1) : ℂ) = _
  ring

private theorem rawMinor_13 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![1,3] = -2 - z - z^2 - 2*z^3 := by
  rw [photon_expand_2,
    rawMinor_3 z,rawMinor_1 z]
  change ((1*0 + z^2*1) * (1 + z^2) +
    (1*1 + z^2*z) * (z) : ℂ) = _
  linear_combination (2) * hz

private theorem rawMinor_23 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![2,3] = -z - z^3 := by
  rw [photon_expand_2,
    rawMinor_3 z,rawMinor_2 z]
  change ((1*1 + z^2*1) * (1 + z^2) +
    (1*1 + z^2*z) * (1 + z) : ℂ) = _
  linear_combination (2) * hz

private theorem rawMinor_04 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![0,4] = 1 - z - z^2 := by
  rw [photon_expand_2,
    rawMinor_4 z,rawMinor_0 z]
  change ((1*1 + z^2*0) * (1 + z^3) +
    (1*1 + z^2*z^2) * (1) : ℂ) = _
  linear_combination (1) * hz

private theorem rawMinor_14 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![1,4] = 2 + z + z^2 := by
  rw [photon_expand_2,
    rawMinor_4 z,rawMinor_1 z]
  change ((1*0 + z^2*1) * (1 + z^3) +
    (1*1 + z^2*z^2) * (z) : ℂ) = _
  linear_combination (-2 + 2*z) * hz

private theorem rawMinor_24 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![2,4] = 3 := by
  rw [photon_expand_2,
    rawMinor_4 z,rawMinor_2 z]
  change ((1*1 + z^2*1) * (1 + z^3) +
    (1*1 + z^2*z^2) * (1 + z) : ℂ) = _
  linear_combination (-1 + 2*z) * hz

private theorem rawMinor_34 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![3,4] = 1 + z + z^3 := by
  rw [photon_expand_2,
    rawMinor_4 z,rawMinor_3 z]
  change ((1*1 + z^2*z) * (1 + z^3) +
    (1*1 + z^2*z^2) * (1 + z^2) : ℂ) = _
  linear_combination (1 - 2*z + 2*z^2) * hz

private theorem rawMinor_05 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![0,5] = 2 - z - z^2 - z^3 := by
  rw [photon_expand_2,
    rawMinor_5 z hz,rawMinor_0 z]
  change ((1*1 + z^2*0) * (-z - z^2 - z^3) +
    (1*1 + z^2*z^3) * (1) : ℂ) = _
  linear_combination (-1 + z) * hz

private theorem rawMinor_15 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![1,5] = 3*z + z^2 := by
  rw [photon_expand_2,
    rawMinor_5 z hz,rawMinor_1 z]
  change ((1*0 + z^2*1) * (-z - z^2 - z^3) +
    (1*1 + z^2*z^3) * (z) : ℂ) = _
  linear_combination (-2*z + z^2) * hz

private theorem rawMinor_25 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![2,5] = 2 + 2*z - z^3 := by
  rw [photon_expand_2,
    rawMinor_5 z hz,rawMinor_2 z]
  change ((1*1 + z^2*1) * (-z - z^2 - z^3) +
    (1*1 + z^2*z^3) * (1 + z) : ℂ) = _
  linear_combination (-1 - z + z^2) * hz

private theorem rawMinor_35 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![3,5] = 2 - z + 2*z^2 := by
  rw [photon_expand_2,
    rawMinor_5 z hz,rawMinor_3 z]
  change ((1*1 + z^2*z) * (-z - z^2 - z^3) +
    (1*1 + z^2*z^3) * (1 + z^2) : ℂ) = _
  linear_combination (-1 + z - 2*z^2 + z^3) * hz

private theorem rawMinor_45 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![4,5] = 1 - 2*z - 2*z^2 + z^3 := by
  rw [photon_expand_2,
    rawMinor_5 z hz,rawMinor_4 z]
  change ((1*1 + z^2*z^2) * (-z - z^2 - z^3) +
    (1*1 + z^2*z^3) * (1 + z^3) : ℂ) = _
  linear_combination (z - 2*z^3 + z^4) * hz

private theorem rawMinor_06 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![0,6] = 3 + z := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_0 z]
  change ((1*1 + z^2*0) * (2) +
    (1*1 + z^2*z^4) * (1) : ℂ) = _
  linear_combination (-z + z^2) * hz

private theorem rawMinor_16 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![1,6] = z + 3*z^2 := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_1 z]
  change ((1*0 + z^2*1) * (2) +
    (1*1 + z^2*z^4) * (z) : ℂ) = _
  linear_combination (-z^2 + z^3) * hz

private theorem rawMinor_26 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![2,6] = 3 + 2*z + 3*z^2 := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_2 z]
  change ((1*1 + z^2*1) * (2) +
    (1*1 + z^2*z^4) * (1 + z) : ℂ) = _
  linear_combination (-z + z^3) * hz

private theorem rawMinor_36 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![3,6] = 3 + z + z^2 + 3*z^3 := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_3 z]
  change ((1*1 + z^2*z) * (2) +
    (1*1 + z^2*z^4) * (1 + z^2) : ℂ) = _
  linear_combination (-z + z^2 - z^3 + z^4) * hz

private theorem rawMinor_46 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![4,6] = -2*z - 3*z^2 - 2*z^3 := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_4 z]
  change ((1*1 + z^2*z^2) * (2) +
    (1*1 + z^2*z^4) * (1 + z^3) : ℂ) = _
  linear_combination (3 - z + z^2 - z^4 + z^5) * hz

private theorem rawMinor_56 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![5,6] ![5,6] = 5 - z^2 - z^3 := by
  rw [photon_expand_2,
    rawMinor_6 z hz,rawMinor_5 z hz]
  change ((1*1 + z^2*z^3) * (2) +
    (1*1 + z^2*z^4) * (-z - z^2 - z^3) : ℂ) = _
  linear_combination (-3 + 2*z + z^2 - z^5) * hz

private theorem rawMinor_012 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,1,2] = 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_12 z,rawMinor_02 z,rawMinor_01 z]
  change ((1*1 + z^3*0) * (z + z^2 + 2*z^3) +
    ((1*0 + z^3*1) * (2 + z + z^2) +
    (1*1 + z^3*1) * (z + z^2)) : ℂ) = _
  linear_combination (2*z) * hz

private theorem rawMinor_013 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,1,3] = 2*z := by
  rw [photon_expand_3,
    rawMinor_13 z hz,rawMinor_03 z,rawMinor_01 z]
  change ((1*1 + z^3*0) * (-2 - z - z^2 - 2*z^3) +
    ((1*0 + z^3*1) * (2 + z^2 + z^3) +
    (1*1 + z^3*z) * (z + z^2)) : ℂ) = _
  linear_combination (-2 + 2*z^2) * hz

private theorem rawMinor_023 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,2,3] = 4 := by
  rw [photon_expand_3,
    rawMinor_23 z hz,rawMinor_03 z,rawMinor_02 z]
  change ((1*1 + z^3*0) * (-z - z^3) +
    ((1*1 + z^3*1) * (2 + z^2 + z^3) +
    (1*1 + z^3*z) * (2 + z + z^2)) : ℂ) = _
  linear_combination (2*z^2) * hz

private theorem rawMinor_123 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,2,3] = 4*z^2 := by
  rw [photon_expand_3,
    rawMinor_23 z hz,rawMinor_13 z hz,rawMinor_12 z]
  change ((1*0 + z^3*1) * (-z - z^3) +
    ((1*1 + z^3*1) * (-2 - z - z^2 - 2*z^3) +
    (1*1 + z^3*z) * (z + z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-2 + 2*z - 4*z^2 + 2*z^3) * hz

private theorem rawMinor_014 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,1,4] = 2 + 4*z + 4*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_14 z hz,rawMinor_04 z hz,rawMinor_01 z]
  change ((1*1 + z^3*0) * (2 + z + z^2) +
    ((1*0 + z^3*1) * (1 - z - z^2) +
    (1*1 + z^3*z^2) * (z + z^2)) : ℂ) = _
  linear_combination (-2*z + z^3) * hz

private theorem rawMinor_024 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,2,4] = 8 + 2*z + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_24 z hz,rawMinor_04 z hz,rawMinor_02 z]
  change ((1*1 + z^3*0) * (3) +
    ((1*1 + z^3*1) * (1 - z - z^2) +
    (1*1 + z^3*z^2) * (2 + z + z^2)) : ℂ) = _
  linear_combination (-2 + z^3) * hz

private theorem rawMinor_124 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,2,4] = 2 + 2*z + 2*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    rawMinor_24 z hz,rawMinor_14 z hz,rawMinor_12 z]
  change ((1*0 + z^3*1) * (3) +
    ((1*1 + z^3*1) * (2 + z + z^2) +
    (1*1 + z^3*z^2) * (z + z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-z^3 + 2*z^4) * hz

private theorem rawMinor_034 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,3,4] = 4 - 2*z + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_34 z hz,rawMinor_04 z hz,rawMinor_03 z]
  change ((1*1 + z^3*0) * (1 + z + z^3) +
    ((1*1 + z^3*z) * (1 - z - z^2) +
    (1*1 + z^3*z^2) * (2 + z^2 + z^3)) : ℂ) = _
  linear_combination (2*z - 2*z^2 + z^4) * hz

private theorem rawMinor_134 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,3,4] = -4 - 2*z - 4*z^2 - 6*z^3 := by
  rw [photon_expand_3,
    rawMinor_34 z hz,rawMinor_14 z hz,rawMinor_13 z hz]
  change ((1*0 + z^3*1) * (1 + z + z^3) +
    ((1*1 + z^3*z) * (2 + z + z^2) +
    (1*1 + z^3*z^2) * (-2 - z - z^2 - 2*z^3)) : ℂ) = _
  linear_combination (4 - 2*z + 2*z^2 + z^3 - 2*z^4) * hz

private theorem rawMinor_234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,3,4] = -4*z - 4*z^2 - 4*z^3 := by
  rw [photon_expand_3,
    rawMinor_34 z hz,rawMinor_24 z hz,rawMinor_23 z hz]
  change ((1*1 + z^3*1) * (1 + z + z^3) +
    ((1*1 + z^3*z) * (3) +
    (1*1 + z^3*z^2) * (-z - z^3)) : ℂ) = _
  linear_combination (4 + z^3 - z^4) * hz

private theorem rawMinor_015 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,1,5] = 4*z + 4*z^2 + 4*z^3 := by
  rw [photon_expand_3,
    rawMinor_15 z hz,rawMinor_05 z hz,rawMinor_01 z]
  change ((1*1 + z^3*0) * (3*z + z^2) +
    ((1*0 + z^3*1) * (2 - z - z^2 - z^3) +
    (1*1 + z^3*z^3) * (z + z^2)) : ℂ) = _
  linear_combination (-2*z^2 + z^4) * hz

private theorem rawMinor_025 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,2,5] = 6 + 4*z + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_25 z hz,rawMinor_05 z hz,rawMinor_02 z]
  change ((1*1 + z^3*0) * (2 + 2*z - z^3) +
    ((1*1 + z^3*1) * (2 - z - z^2 - z^3) +
    (1*1 + z^3*z^3) * (2 + z + z^2)) : ℂ) = _
  linear_combination (-2*z + z^4) * hz

private theorem rawMinor_125 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,2,5] = -6 - 4*z - 4*z^2 - 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_25 z hz,rawMinor_15 z hz,rawMinor_12 z]
  change ((1*0 + z^3*1) * (2 + 2*z - z^3) +
    ((1*1 + z^3*1) * (3*z + z^2) +
    (1*1 + z^3*z^3) * (z + z^2 + 2*z^3)) : ℂ) = _
  linear_combination (6 + 2*z - 2*z^2 - z^4 + 2*z^5) * hz

private theorem rawMinor_035 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,3,5] = 2 - 4*z - 2*z^2 - 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_35 z hz,rawMinor_05 z hz,rawMinor_03 z]
  change ((1*1 + z^3*0) * (2 - z + 2*z^2) +
    ((1*1 + z^3*z) * (2 - z - z^2 - z^3) +
    (1*1 + z^3*z^3) * (2 + z^2 + z^3)) : ℂ) = _
  linear_combination (4 - 2*z + 2*z^2 - 2*z^3 + z^5) * hz

private theorem rawMinor_135 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,3,5] = 6 + 4*z + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_35 z hz,rawMinor_15 z hz,rawMinor_13 z hz]
  change ((1*0 + z^3*1) * (2 - z + 2*z^2) +
    ((1*1 + z^3*z) * (3*z + z^2) +
    (1*1 + z^3*z^3) * (-2 - z - z^2 - 2*z^3)) : ℂ) = _
  linear_combination (-8 + 6*z + z^4 - 2*z^5) * hz

private theorem rawMinor_235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,3,5] = 8 := by
  rw [photon_expand_3,
    rawMinor_35 z hz,rawMinor_25 z hz,rawMinor_23 z hz]
  change ((1*1 + z^3*1) * (2 - z + 2*z^2) +
    ((1*1 + z^3*z) * (2 + 2*z - z^3) +
    (1*1 + z^3*z^3) * (-z - z^3)) : ℂ) = _
  linear_combination (-4 + 4*z + 2*z^2 - 2*z^3 + z^4 - z^5) * hz

private theorem rawMinor_045 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,4,5] = 6 - 4*z - 6*z^2 - 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_45 z hz,rawMinor_05 z hz,rawMinor_04 z hz]
  change ((1*1 + z^3*0) * (1 - 2*z - 2*z^2 + z^3) +
    ((1*1 + z^3*z^2) * (2 - z - z^2 - z^3) +
    (1*1 + z^3*z^3) * (1 - z - z^2)) : ℂ) = _
  linear_combination (-2 + 2*z + 2*z^2 - 2*z^4) * hz

private theorem rawMinor_145 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,4,5] = 2 + 12*z + 6*z^2 + 4*z^3 := by
  rw [photon_expand_3,
    rawMinor_45 z hz,rawMinor_15 z hz,rawMinor_14 z hz]
  change ((1*0 + z^3*1) * (1 - 2*z - 2*z^2 + z^3) +
    ((1*1 + z^3*z^2) * (3*z + z^2) +
    (1*1 + z^3*z^3) * (2 + z + z^2)) : ℂ) = _
  linear_combination (-8*z + 4*z^2 + z^3 + z^4) * hz

private theorem rawMinor_245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,4,5] = 8 + 8*z + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_45 z hz,rawMinor_25 z hz,rawMinor_24 z hz]
  change ((1*1 + z^3*1) * (1 - 2*z - 2*z^2 + z^3) +
    ((1*1 + z^3*z^2) * (2 + 2*z - z^3) +
    (1*1 + z^3*z^3) * (3)) : ℂ) = _
  linear_combination (-2 - 6*z + 6*z^2 + z^3 - z^4) * hz

private theorem rawMinor_345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![3,4,5] = 2 - 6*z + 2*z^2 := by
  rw [photon_expand_3,
    rawMinor_45 z hz,rawMinor_35 z hz,rawMinor_34 z hz]
  change ((1*1 + z^3*z) * (1 - 2*z - 2*z^2 + z^3) +
    ((1*1 + z^3*z^2) * (2 - z + 2*z^2) +
    (1*1 + z^3*z^3) * (1 + z + z^3)) : ℂ) = _
  linear_combination (2 + 2*z - 6*z^2 + 4*z^3 - z^4 + z^5) * hz

private theorem rawMinor_016 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,1,6] = -2 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_16 z hz,rawMinor_06 z hz,rawMinor_01 z]
  change ((1*1 + z^3*0) * (z + 3*z^2) +
    ((1*0 + z^3*1) * (3 + z) +
    (1*1 + z^3*z^4) * (z + z^2)) : ℂ) = _
  linear_combination (2 - z^3 + z^5) * hz

private theorem rawMinor_026 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,2,6] = 6 + 2*z + 4*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_26 z hz,rawMinor_06 z hz,rawMinor_02 z]
  change ((1*1 + z^3*0) * (3 + 2*z + 3*z^2) +
    ((1*1 + z^3*1) * (3 + z) +
    (1*1 + z^3*z^4) * (2 + z + z^2)) : ℂ) = _
  linear_combination (2 - 2*z^2 + z^3 + z^5) * hz

private theorem rawMinor_126 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,2,6] = 4 - 2*z + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_26 z hz,rawMinor_16 z hz,rawMinor_12 z]
  change ((1*0 + z^3*1) * (3 + 2*z + 3*z^2) +
    ((1*1 + z^3*1) * (z + 3*z^2) +
    (1*1 + z^3*z^4) * (z + z^2 + 2*z^3)) : ℂ) = _
  linear_combination (-4 + 8*z - z^3 - z^5 + 2*z^6) * hz

private theorem rawMinor_036 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,3,6] = 6 - 2*z := by
  rw [photon_expand_3,
    rawMinor_36 z hz,rawMinor_06 z hz,rawMinor_03 z]
  change ((1*1 + z^3*0) * (3 + z + z^2 + 3*z^3) +
    ((1*1 + z^3*z) * (3 + z) +
    (1*1 + z^3*z^4) * (2 + z^2 + z^3)) : ℂ) = _
  linear_combination (2 + 2*z - 2*z^2 + 2*z^3 - z^4 + z^6) * hz

private theorem rawMinor_136 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,3,6] = -2 + 6*z := by
  rw [photon_expand_3,
    rawMinor_36 z hz,rawMinor_16 z hz,rawMinor_13 z hz]
  change ((1*0 + z^3*1) * (3 + z + z^2 + 3*z^3) +
    ((1*1 + z^3*z) * (z + 3*z^2) +
    (1*1 + z^3*z^4) * (-2 - z - z^2 - 2*z^3)) : ℂ) = _
  linear_combination (-6*z + 8*z^2 - z^3 + z^5 - 2*z^6) * hz

private theorem rawMinor_236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,3,6] = 4 + 4*z := by
  rw [photon_expand_3,
    rawMinor_36 z hz,rawMinor_26 z hz,rawMinor_23 z hz]
  change ((1*1 + z^3*1) * (3 + z + z^2 + 3*z^3) +
    ((1*1 + z^3*z) * (3 + 2*z + 3*z^2) +
    (1*1 + z^3*z^4) * (-z - z^3)) : ℂ) = _
  linear_combination (2 - 4*z + 6*z^2 + z^3 - z^4 + z^5 - z^6) * hz

private theorem rawMinor_046 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,4,6] = 8 - 2*z^2 - 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_46 z hz,rawMinor_06 z hz,rawMinor_04 z hz]
  change ((1*1 + z^3*0) * (-2*z - 3*z^2 - 2*z^3) +
    ((1*1 + z^3*z^2) * (3 + z) +
    (1*1 + z^3*z^4) * (1 - z - z^2)) : ℂ) = _
  linear_combination (-4 + 2*z + 2*z^3 - z^5) * hz

private theorem rawMinor_146 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,4,6] = 2*z + 10*z^2 + 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_46 z hz,rawMinor_16 z hz,rawMinor_14 z hz]
  change ((1*0 + z^3*1) * (-2*z - 3*z^2 - 2*z^3) +
    ((1*1 + z^3*z^2) * (z + 3*z^2) +
    (1*1 + z^3*z^4) * (2 + z + z^2)) : ℂ) = _
  linear_combination (2 - 2*z - 6*z^2 + 4*z^3 + z^5) * hz

private theorem rawMinor_246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,4,6] = 8 + 2*z + 8*z^2 := by
  rw [photon_expand_3,
    rawMinor_46 z hz,rawMinor_26 z hz,rawMinor_24 z hz]
  change ((1*1 + z^3*1) * (-2*z - 3*z^2 - 2*z^3) +
    ((1*1 + z^3*z^2) * (3 + 2*z + 3*z^2) +
    (1*1 + z^3*z^4) * (3)) : ℂ) = _
  linear_combination (-2 - 6*z^2 + 6*z^3) * hz

private theorem rawMinor_346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![3,4,6] = 6 - 2*z - 2*z^2 + 6*z^3 := by
  rw [photon_expand_3,
    rawMinor_46 z hz,rawMinor_36 z hz,rawMinor_34 z hz]
  change ((1*1 + z^3*z) * (-2*z - 3*z^2 - 2*z^3) +
    ((1*1 + z^3*z^2) * (3 + z + z^2 + 3*z^3) +
    (1*1 + z^3*z^4) * (1 + z + z^3)) : ℂ) = _
  linear_combination (-2 + 4*z - 2*z^2 - 4*z^3 + 4*z^4 - z^5 + z^6) * hz

private theorem rawMinor_056 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![0,5,6] = 10 + 4*z + 2*z^2 - 2*z^3 := by
  rw [photon_expand_3,
    rawMinor_56 z hz,rawMinor_06 z hz,rawMinor_05 z hz]
  change ((1*1 + z^3*0) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (3 + z) +
    (1*1 + z^3*z^4) * (2 - z - z^2 - z^3)) : ℂ) = _
  linear_combination (-4*z + 4*z^3 - z^6) * hz

private theorem rawMinor_156 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![1,5,6] = -2 + 2*z + 4*z^2 + 10*z^3 := by
  rw [photon_expand_3,
    rawMinor_56 z hz,rawMinor_16 z hz,rawMinor_15 z hz]
  change ((1*0 + z^3*1) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (z + 3*z^2) +
    (1*1 + z^3*z^4) * (3*z + z^2)) : ℂ) = _
  linear_combination (2 - 2*z^2 - 5*z^3 + 5*z^4 + z^5) * hz

private theorem rawMinor_256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![2,5,6] = 8 + 6*z + 6*z^2 + 8*z^3 := by
  rw [photon_expand_3,
    rawMinor_56 z hz,rawMinor_26 z hz,rawMinor_25 z hz]
  change ((1*1 + z^3*1) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (3 + 2*z + 3*z^2) +
    (1*1 + z^3*z^4) * (2 + 2*z - z^3)) : ℂ) = _
  linear_combination (2 - 4*z - 2*z^2 - z^3 + 5*z^4 + z^5 - z^6) * hz

private theorem rawMinor_356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![3,5,6] = -8*z - 6*z^2 - 8*z^3 := by
  rw [photon_expand_3,
    rawMinor_56 z hz,rawMinor_36 z hz,rawMinor_35 z hz]
  change ((1*1 + z^3*z) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (3 + z + z^2 + 3*z^3) +
    (1*1 + z^3*z^4) * (2 - z + 2*z^2)) : ℂ) = _
  linear_combination (10 - 2*z + 2*z^3 - 5*z^4 + 5*z^5) * hz

private theorem rawMinor_456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![4,5,6] ![4,5,6] = 16 - 4*z^2 - 4*z^3 := by
  rw [photon_expand_3,
    rawMinor_56 z hz,rawMinor_46 z hz,rawMinor_45 z hz]
  change ((1*1 + z^3*z^2) * (5 - z^2 - z^3) +
    ((1*1 + z^3*z^3) * (-2*z - 3*z^2 - 2*z^3) +
    (1*1 + z^3*z^4) * (1 - 2*z - 2*z^2 + z^3)) : ℂ) = _
  linear_combination (-10 + 6*z + 2*z^2 + 4*z^3 - 2*z^4 - 5*z^5 + z^6) * hz

private theorem rawMinor_0123 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,2,3] = -2 - 2*z := by
  rw [photon_expand_4,
    rawMinor_123 z hz,rawMinor_023 z hz,rawMinor_013 z hz,rawMinor_012 z hz]
  change ((1*1 + z^4*0) * (4*z^2) +
    ((1*0 + z^4*1) * (4) +
    ((1*1 + z^4*1) * (2*z) +
    (1*1 + z^4*z) * (2*z^3))) : ℂ) = _
  linear_combination (2 + 2*z - 2*z^3 + 2*z^4) * hz

private theorem rawMinor_0124 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,2,4] = -2 - 2*z^2 := by
  rw [photon_expand_4,
    rawMinor_124 z hz,rawMinor_024 z hz,rawMinor_014 z hz,rawMinor_012 z hz]
  change ((1*1 + z^4*0) * (2 + 2*z + 2*z^2 + 8*z^3) +
    ((1*0 + z^4*1) * (8 + 2*z + 2*z^2 + 2*z^3) +
    ((1*1 + z^4*1) * (2 + 4*z + 4*z^2 + 2*z^3) +
    (1*1 + z^4*z^2) * (2*z^3))) : ℂ) = _
  linear_combination (6 + 2*z^2 + 4*z^3 - 2*z^4 + 2*z^5) * hz

private theorem rawMinor_0134 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,3,4] = -6 + 4*z + 4*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    rawMinor_134 z hz,rawMinor_034 z hz,rawMinor_014 z hz,rawMinor_013 z hz]
  change ((1*1 + z^4*0) * (-4 - 2*z - 4*z^2 - 6*z^3) +
    ((1*0 + z^4*1) * (4 - 2*z + 2*z^3) +
    ((1*1 + z^4*z) * (2 + 4*z + 4*z^2 + 2*z^3) +
    (1*1 + z^4*z^2) * (2*z))) : ℂ) = _
  linear_combination (4 - 4*z - 4*z^2 + 6*z^3 + 2*z^4) * hz

private theorem rawMinor_0234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,3,4] = 18 - 2*z - 2*z^2 - 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_234 z hz,rawMinor_034 z hz,rawMinor_024 z hz,rawMinor_023 z hz]
  change ((1*1 + z^4*0) * (-4*z - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*1) * (4 - 2*z + 2*z^3) +
    ((1*1 + z^4*z) * (8 + 2*z + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^2) * (4))) : ℂ) = _
  linear_combination (-2 + 2*z^2 + 2*z^3 + 2*z^4) * hz

private theorem rawMinor_1234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,3,4] = -2 - 2*z - 2*z^2 + 18*z^3 := by
  rw [photon_expand_4,
    rawMinor_234 z hz,rawMinor_134 z hz,rawMinor_124 z hz,rawMinor_123 z hz]
  change ((1*0 + z^4*1) * (-4*z - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*1) * (-4 - 2*z - 4*z^2 - 6*z^3) +
    ((1*1 + z^4*z) * (2 + 2*z + 2*z^2 + 8*z^3) +
    (1*1 + z^4*z^2) * (4*z^2))) : ℂ) = _
  linear_combination (2*z + 2*z^2 - 20*z^3 + 12*z^4) * hz

private theorem rawMinor_0125 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,2,5] = -2 - 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_125 z hz,rawMinor_025 z hz,rawMinor_015 z hz,rawMinor_012 z hz]
  change ((1*1 + z^4*0) * (-6 - 4*z - 4*z^2 - 2*z^3) +
    ((1*0 + z^4*1) * (6 + 4*z + 2*z^2 + 2*z^3) +
    ((1*1 + z^4*1) * (4*z + 4*z^2 + 4*z^3) +
    (1*1 + z^4*z^3) * (2*z^3))) : ℂ) = _
  linear_combination (-4 + 4*z + 6*z^3 - 2*z^5 + 2*z^6) * hz

private theorem rawMinor_0135 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,3,5] = 10*z + 6*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    rawMinor_135 z hz,rawMinor_035 z hz,rawMinor_015 z hz,rawMinor_013 z hz]
  change ((1*1 + z^4*0) * (6 + 4*z + 2*z^2 + 2*z^3) +
    ((1*0 + z^4*1) * (2 - 4*z - 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z) * (4*z + 4*z^2 + 4*z^3) +
    (1*1 + z^4*z^3) * (2*z))) : ℂ) = _
  linear_combination (6 - 6*z - 4*z^3 + 6*z^4) * hz

private theorem rawMinor_0235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,3,5] = 20 + 2*z^2 := by
  rw [photon_expand_4,
    rawMinor_235 z hz,rawMinor_035 z hz,rawMinor_025 z hz,rawMinor_023 z hz]
  change ((1*1 + z^4*0) * (8) +
    ((1*1 + z^4*1) * (2 - 4*z - 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z) * (6 + 4*z + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^3) * (4))) : ℂ) = _
  linear_combination (-2*z^2 + 2*z^3 + 2*z^4) * hz

private theorem rawMinor_1235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,3,5] = -20 - 20*z - 18*z^2 - 20*z^3 := by
  rw [photon_expand_4,
    rawMinor_235 z hz,rawMinor_135 z hz,rawMinor_125 z hz,rawMinor_123 z hz]
  change ((1*0 + z^4*1) * (8) +
    ((1*1 + z^4*1) * (6 + 4*z + 2*z^2 + 2*z^3) +
    ((1*1 + z^4*z) * (-6 - 4*z - 4*z^2 - 2*z^3) +
    (1*1 + z^4*z^3) * (4*z^2))) : ℂ) = _
  linear_combination (20 - 6*z^4 + 4*z^5) * hz

private theorem rawMinor_0145 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,4,5] = -12 + 4*z^2 + 4*z^3 := by
  rw [photon_expand_4,
    rawMinor_145 z hz,rawMinor_045 z hz,rawMinor_015 z hz,rawMinor_014 z hz]
  change ((1*1 + z^4*0) * (2 + 12*z + 6*z^2 + 4*z^3) +
    ((1*0 + z^4*1) * (6 - 4*z - 6*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (4*z + 4*z^2 + 4*z^3) +
    (1*1 + z^4*z^3) * (2 + 4*z + 4*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (16 + 4*z - 10*z^2 - 4*z^3 + 6*z^5 + 2*z^6) * hz

private theorem rawMinor_0245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,4,5] = 16 - 2*z^2 - 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_245 z hz,rawMinor_045 z hz,rawMinor_025 z hz,rawMinor_024 z hz]
  change ((1*1 + z^4*0) * (8 + 8*z + 2*z^3) +
    ((1*1 + z^4*1) * (6 - 4*z - 6*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (6 + 4*z + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^3) * (8 + 2*z + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (12 - 2*z - 10*z^2 + 6*z^3 + 2*z^5 + 2*z^6) * hz

private theorem rawMinor_1245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,4,5] = 16 - 2*z^2 - 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_245 z hz,rawMinor_145 z hz,rawMinor_125 z hz,rawMinor_124 z hz]
  change ((1*0 + z^4*1) * (8 + 8*z + 2*z^3) +
    ((1*1 + z^4*1) * (2 + 12*z + 6*z^2 + 4*z^3) +
    ((1*1 + z^4*z^2) * (-6 - 4*z - 4*z^2 - 2*z^3) +
    (1*1 + z^4*z^3) * (2 + 2*z + 2*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (-18 + 28*z - 4*z^2 + 6*z^3 - 2*z^4 - 8*z^5 + 8*z^6) * hz

private theorem rawMinor_0345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,3,4,5] = 24 - 16*z - 10*z^2 - 6*z^3 := by
  rw [photon_expand_4,
    rawMinor_345 z hz,rawMinor_045 z hz,rawMinor_035 z hz,rawMinor_034 z hz]
  change ((1*1 + z^4*0) * (2 - 6*z + 2*z^2) +
    ((1*1 + z^4*z) * (6 - 4*z - 6*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (2 - 4*z - 2*z^2 - 2*z^3) +
    (1*1 + z^4*z^3) * (4 - 2*z + 2*z^3))) : ℂ) = _
  linear_combination (-10 + 10*z + 4*z^2 - 4*z^4 - 4*z^5 + 2*z^6) * hz

private theorem rawMinor_1345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,3,4,5] = -6 + 34*z + 10*z^2 + 4*z^3 := by
  rw [photon_expand_4,
    rawMinor_345 z hz,rawMinor_145 z hz,rawMinor_135 z hz,rawMinor_134 z hz]
  change ((1*0 + z^4*1) * (2 - 6*z + 2*z^2) +
    ((1*1 + z^4*z) * (2 + 12*z + 6*z^2 + 4*z^3) +
    ((1*1 + z^4*z^2) * (6 + 4*z + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^3) * (-4 - 2*z - 4*z^2 - 6*z^3))) : ℂ) = _
  linear_combination (10 - 30*z + 14*z^2 + 2*z^3 + 6*z^4 + 4*z^5 - 6*z^6) * hz

private theorem rawMinor_2345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![2,3,4,5] = 18 + 18*z - 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_345 z hz,rawMinor_245 z hz,rawMinor_235 z hz,rawMinor_234 z hz]
  change ((1*1 + z^4*1) * (2 - 6*z + 2*z^2) +
    ((1*1 + z^4*z) * (8 + 8*z + 2*z^3) +
    ((1*1 + z^4*z^2) * (8) +
    (1*1 + z^4*z^3) * (-4*z - 4*z^2 - 4*z^3))) : ℂ) = _
  linear_combination (-20*z + 18*z^2 + 2*z^3 + 2*z^4 - 4*z^6) * hz

private theorem rawMinor_0126 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,2,6] = 2*z + 2*z^2 + 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_126 z hz,rawMinor_026 z hz,rawMinor_016 z hz,rawMinor_012 z hz]
  change ((1*1 + z^4*0) * (4 - 2*z + 2*z^3) +
    ((1*0 + z^4*1) * (6 + 2*z + 4*z^2 + 2*z^3) +
    ((1*1 + z^4*1) * (-2 + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (2*z^3))) : ℂ) = _
  linear_combination (2 - 6*z + 4*z^2 + 4*z^3 - 2*z^6 + 2*z^7) * hz

private theorem rawMinor_0136 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,3,6] = -16 - 4*z^2 - 4*z^3 := by
  rw [photon_expand_4,
    rawMinor_136 z hz,rawMinor_036 z hz,rawMinor_016 z hz,rawMinor_013 z hz]
  change ((1*1 + z^4*0) * (-2 + 6*z) +
    ((1*0 + z^4*1) * (6 - 2*z) +
    ((1*1 + z^4*z) * (-2 + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (2*z))) : ℂ) = _
  linear_combination (12 - 4*z - 2*z^2 + 2*z^5) * hz

private theorem rawMinor_0236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,3,6] = 18 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_236 z hz,rawMinor_036 z hz,rawMinor_026 z hz,rawMinor_023 z hz]
  change ((1*1 + z^4*0) * (4 + 4*z) +
    ((1*1 + z^4*1) * (6 - 2*z) +
    ((1*1 + z^4*z) * (6 + 2*z + 4*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (4))) : ℂ) = _
  linear_combination (2 + 2*z - 2*z^2 - 2*z^3 + 6*z^4) * hz

private theorem rawMinor_1236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,3,6] = 18 + 2*z^2 + 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_236 z hz,rawMinor_136 z hz,rawMinor_126 z hz,rawMinor_123 z hz]
  change ((1*0 + z^4*1) * (4 + 4*z) +
    ((1*1 + z^4*1) * (-2 + 6*z) +
    ((1*1 + z^4*z) * (4 - 2*z + 2*z^3) +
    (1*1 + z^4*z^4) * (4*z^2))) : ℂ) = _
  linear_combination (-16 + 20*z - 2*z^2 - 2*z^3 + 2*z^4 - 4*z^5 + 4*z^6) * hz

private theorem rawMinor_0146 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,4,6] = -10 - 10*z - 4*z^3 := by
  rw [photon_expand_4,
    rawMinor_146 z hz,rawMinor_046 z hz,rawMinor_016 z hz,rawMinor_014 z hz]
  change ((1*1 + z^4*0) * (2*z + 10*z^2 + 2*z^3) +
    ((1*0 + z^4*1) * (8 - 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (-2 + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (2 + 4*z + 4*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (10 + 6*z - 6*z^3 - 2*z^4 + 2*z^5 + 2*z^6 + 2*z^7) * hz

private theorem rawMinor_0246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,4,6] = 20 + 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_246 z hz,rawMinor_046 z hz,rawMinor_026 z hz,rawMinor_024 z hz]
  change ((1*1 + z^4*0) * (8 + 2*z + 8*z^2) +
    ((1*1 + z^4*1) * (8 - 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (6 + 2*z + 4*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (8 + 2*z + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (10 - 4*z + 6*z^2 - 12*z^3 + 8*z^4 + 2*z^5 + 2*z^7) * hz

private theorem rawMinor_1246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,4,6] = 20*z + 2*z^3 := by
  rw [photon_expand_4,
    rawMinor_246 z hz,rawMinor_146 z hz,rawMinor_126 z hz,rawMinor_124 z hz]
  change ((1*0 + z^4*1) * (8 + 2*z + 8*z^2) +
    ((1*1 + z^4*1) * (2*z + 10*z^2 + 2*z^3) +
    ((1*1 + z^4*z^2) * (4 - 2*z + 2*z^3) +
    (1*1 + z^4*z^4) * (2 + 2*z + 2*z^2 + 8*z^3))) : ℂ) = _
  linear_combination (6 - 24*z + 30*z^2 - 2*z^3 - 2*z^4 + 2*z^5 - 6*z^6 + 8*z^7) * hz

private theorem rawMinor_0346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,3,4,6] = 34 + 4*z - 6*z^2 + 10*z^3 := by
  rw [photon_expand_4,
    rawMinor_346 z hz,rawMinor_046 z hz,rawMinor_036 z hz,rawMinor_034 z hz]
  change ((1*1 + z^4*0) * (6 - 2*z - 2*z^2 + 6*z^3) +
    ((1*1 + z^4*z) * (8 - 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^2) * (6 - 2*z) +
    (1*1 + z^4*z^4) * (4 - 2*z + 2*z^3))) : ℂ) = _
  linear_combination (-10 + 12*z^2 - 6*z^3 + 4*z^4 - 2*z^5 - 2*z^6 + 2*z^7) * hz

private theorem rawMinor_1346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,3,4,6] = -16 - 6*z + 24*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    rawMinor_346 z hz,rawMinor_146 z hz,rawMinor_136 z hz,rawMinor_134 z hz]
  change ((1*0 + z^4*1) * (6 - 2*z - 2*z^2 + 6*z^3) +
    ((1*1 + z^4*z) * (2*z + 10*z^2 + 2*z^3) +
    ((1*1 + z^4*z^2) * (-2 + 6*z) +
    (1*1 + z^4*z^4) * (-4 - 2*z - 4*z^2 - 6*z^3))) : ℂ) = _
  linear_combination (10 + 2*z - 30*z^2 + 24*z^3 + 2*z^5 + 2*z^6 - 6*z^7) * hz

private theorem rawMinor_2346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![2,3,4,6] = 18 - 2*z + 18*z^2 := by
  rw [photon_expand_4,
    rawMinor_346 z hz,rawMinor_246 z hz,rawMinor_236 z hz,rawMinor_234 z hz]
  change ((1*1 + z^4*1) * (6 - 2*z - 2*z^2 + 6*z^3) +
    ((1*1 + z^4*z) * (8 + 2*z + 8*z^2) +
    ((1*1 + z^4*z^2) * (4 + 4*z) +
    (1*1 + z^4*z^4) * (-4*z - 4*z^2 - 4*z^3))) : ℂ) = _
  linear_combination (2*z - 18*z^2 + 18*z^3 + 4*z^4 - 4*z^7) * hz

private theorem rawMinor_0156 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,1,5,6] = -10 - 4*z - 10*z^2 := by
  rw [photon_expand_4,
    rawMinor_156 z hz,rawMinor_056 z hz,rawMinor_016 z hz,rawMinor_015 z hz]
  change ((1*1 + z^4*0) * (-2 + 2*z + 4*z^2 + 10*z^3) +
    ((1*0 + z^4*1) * (10 + 4*z + 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^3) * (-2 + 2*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (4*z + 4*z^2 + 4*z^3))) : ℂ) = _
  linear_combination (6 + 4*z + 10*z^2 - 4*z^3 - 6*z^4 + 2*z^6 + 4*z^7) * hz

private theorem rawMinor_0256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,2,5,6] = 20 + 2*z := by
  rw [photon_expand_4,
    rawMinor_256 z hz,rawMinor_056 z hz,rawMinor_026 z hz,rawMinor_025 z hz]
  change ((1*1 + z^4*0) * (8 + 6*z + 6*z^2 + 8*z^3) +
    ((1*1 + z^4*1) * (10 + 4*z + 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^3) * (6 + 2*z + 4*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (6 + 4*z + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (10 + 4*z - 4*z^3 + 4*z^5 + 2*z^6 + 2*z^7) * hz

private theorem rawMinor_1256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,2,5,6] = 2*z + 20*z^2 := by
  rw [photon_expand_4,
    rawMinor_256 z hz,rawMinor_156 z hz,rawMinor_126 z hz,rawMinor_125 z hz]
  change ((1*0 + z^4*1) * (8 + 6*z + 6*z^2 + 8*z^3) +
    ((1*1 + z^4*1) * (-2 + 2*z + 4*z^2 + 10*z^3) +
    ((1*1 + z^4*z^3) * (4 - 2*z + 2*z^3) +
    (1*1 + z^4*z^4) * (-6 - 4*z - 4*z^2 - 2*z^3))) : ℂ) = _
  linear_combination (-4 - 2*z - 14*z^2 + 30*z^3 - 4*z^4 - 2*z^5 - 2*z^7) * hz

private theorem rawMinor_0356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,3,5,6] = 30 - 4*z + 6*z^2 - 10*z^3 := by
  rw [photon_expand_4,
    rawMinor_356 z hz,rawMinor_056 z hz,rawMinor_036 z hz,rawMinor_035 z hz]
  change ((1*1 + z^4*0) * (-8*z - 6*z^2 - 8*z^3) +
    ((1*1 + z^4*z) * (10 + 4*z + 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^3) * (6 - 2*z) +
    (1*1 + z^4*z^4) * (2 - 4*z - 2*z^2 - 2*z^3))) : ℂ) = _
  linear_combination (-12 + 6*z - 6*z^2 + 10*z^3 + 2*z^4 - 2*z^5 - 2*z^7) * hz

private theorem rawMinor_1356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,3,5,6] = -10 + 6*z - 4*z^2 + 30*z^3 := by
  rw [photon_expand_4,
    rawMinor_356 z hz,rawMinor_156 z hz,rawMinor_136 z hz,rawMinor_135 z hz]
  change ((1*0 + z^4*1) * (-8*z - 6*z^2 - 8*z^3) +
    ((1*1 + z^4*z) * (-2 + 2*z + 4*z^2 + 10*z^3) +
    ((1*1 + z^4*z^3) * (-2 + 6*z) +
    (1*1 + z^4*z^4) * (6 + 4*z + 2*z^2 + 2*z^3))) : ℂ) = _
  linear_combination (12 - 6*z + 4*z^2 - 28*z^3 + 18*z^4 + 2*z^5 + 2*z^7) * hz

private theorem rawMinor_2356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![2,3,5,6] = 20 + 2*z + 2*z^2 + 20*z^3 := by
  rw [photon_expand_4,
    rawMinor_356 z hz,rawMinor_256 z hz,rawMinor_236 z hz,rawMinor_235 z hz]
  change ((1*1 + z^4*1) * (-8*z - 6*z^2 - 8*z^3) +
    ((1*1 + z^4*z) * (8 + 6*z + 6*z^2 + 8*z^3) +
    ((1*1 + z^4*z^3) * (4 + 4*z) +
    (1*1 + z^4*z^4) * (8))) : ℂ) = _
  linear_combination (-2*z^2 - 18*z^3 + 20*z^4) * hz

private theorem rawMinor_0456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![0,4,5,6] = 40 + 16*z + 10*z^2 + 6*z^3 := by
  rw [photon_expand_4,
    rawMinor_456 z hz,rawMinor_056 z hz,rawMinor_046 z hz,rawMinor_045 z hz]
  change ((1*1 + z^4*0) * (16 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^2) * (10 + 4*z + 2*z^2 - 2*z^3) +
    ((1*1 + z^4*z^3) * (8 - 2*z^2 - 2*z^3) +
    (1*1 + z^4*z^4) * (6 - 4*z - 6*z^2 - 2*z^3))) : ℂ) = _
  linear_combination (-16*z - 4*z^2 + 4*z^3 + 16*z^4 - 6*z^6 - 2*z^7) * hz

private theorem rawMinor_1456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![1,4,5,6] = -40 - 34*z - 30*z^2 - 24*z^3 := by
  rw [photon_expand_4,
    rawMinor_456 z hz,rawMinor_156 z hz,rawMinor_146 z hz,rawMinor_145 z hz]
  change ((1*0 + z^4*1) * (16 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^2) * (-2 + 2*z + 4*z^2 + 10*z^3) +
    ((1*1 + z^4*z^3) * (2*z + 10*z^2 + 2*z^3) +
    (1*1 + z^4*z^4) * (2 + 12*z + 6*z^2 + 4*z^3))) : ℂ) = _
  linear_combination (40 + 10*z - 10*z^3 - 24*z^4 + 24*z^5 + 4*z^6 + 4*z^7) * hz

private theorem rawMinor_2456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![2,4,5,6] = -18*z - 20*z^2 - 18*z^3 := by
  rw [photon_expand_4,
    rawMinor_456 z hz,rawMinor_256 z hz,rawMinor_246 z hz,rawMinor_245 z hz]
  change ((1*1 + z^4*1) * (16 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^2) * (8 + 6*z + 6*z^2 + 8*z^3) +
    ((1*1 + z^4*z^3) * (8 + 2*z + 8*z^2) +
    (1*1 + z^4*z^4) * (8 + 8*z + 2*z^3))) : ℂ) = _
  linear_combination (40 - 6*z - 4*z^2 - 6*z^3 - 8*z^4 + 24*z^5 - 2*z^6 + 2*z^7) * hz

private theorem rawMinor_3456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![3,4,5,6] ![3,4,5,6] = 64 := by
  rw [photon_expand_4,
    rawMinor_456 z hz,rawMinor_356 z hz,rawMinor_346 z hz,rawMinor_345 z hz]
  change ((1*1 + z^4*z) * (16 - 4*z^2 - 4*z^3) +
    ((1*1 + z^4*z^2) * (-8*z - 6*z^2 - 8*z^3) +
    ((1*1 + z^4*z^3) * (6 - 2*z - 2*z^2 + 6*z^3) +
    (1*1 + z^4*z^4) * (2 - 6*z + 2*z^2))) : ℂ) = _
  linear_combination (-40 + 24*z + 6*z^2 + 4*z^3 + 6*z^4 - 24*z^5 + 8*z^6) * hz

private theorem rawMinor_01234 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,3,4] = 0 := by
  rw [photon_expand_5,
    rawMinor_1234 z hz,rawMinor_0234 z hz,rawMinor_0134 z hz,rawMinor_0124 z hz,rawMinor_0123 z hz]
  change ((1*1 + 1*0) * (-2 - 2*z - 2*z^2 + 18*z^3) +
    ((1*0 + 1*1) * (18 - 2*z - 2*z^2 - 2*z^3) +
    ((1*1 + 1*1) * (-6 + 4*z + 4*z^2 - 6*z^3) +
    ((1*1 + 1*z) * (-2 - 2*z^2) +
    (1*1 + 1*z^2) * (-2 - 2*z)))) : ℂ) = _
  ring

private theorem rawMinor_01235 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,3,5] = 0 := by
  rw [photon_expand_5,
    rawMinor_1235 z hz,rawMinor_0235 z hz,rawMinor_0135 z hz,rawMinor_0125 z hz,rawMinor_0123 z hz]
  change ((1*1 + 1*0) * (-20 - 20*z - 18*z^2 - 20*z^3) +
    ((1*0 + 1*1) * (20 + 2*z^2) +
    ((1*1 + 1*1) * (10*z + 6*z^2 + 10*z^3) +
    ((1*1 + 1*z) * (-2 - 2*z^3) +
    (1*1 + 1*z^3) * (-2 - 2*z)))) : ℂ) = _
  linear_combination (-4) * hz

private theorem rawMinor_01245 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,4,5] = 0 := by
  rw [photon_expand_5,
    rawMinor_1245 z hz,rawMinor_0245 z hz,rawMinor_0145 z hz,rawMinor_0125 z hz,rawMinor_0124 z hz]
  change ((1*1 + 1*0) * (16 - 2*z^2 - 2*z^3) +
    ((1*0 + 1*1) * (16 - 2*z^2 - 2*z^3) +
    ((1*1 + 1*1) * (-12 + 4*z^2 + 4*z^3) +
    ((1*1 + 1*z^2) * (-2 - 2*z^3) +
    (1*1 + 1*z^3) * (-2 - 2*z^2)))) : ℂ) = _
  linear_combination (4 - 4*z) * hz

private theorem rawMinor_01345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,3,4,5] = 0 := by
  rw [photon_expand_5,
    rawMinor_1345 z hz,rawMinor_0345 z hz,rawMinor_0145 z hz,rawMinor_0135 z hz,rawMinor_0134 z hz]
  change ((1*1 + 1*0) * (-6 + 34*z + 10*z^2 + 4*z^3) +
    ((1*0 + 1*1) * (24 - 16*z - 10*z^2 - 6*z^3) +
    ((1*1 + 1*z) * (-12 + 4*z^2 + 4*z^3) +
    ((1*1 + 1*z^2) * (10*z + 6*z^2 + 10*z^3) +
    (1*1 + 1*z^3) * (-6 + 4*z + 4*z^2 - 6*z^3)))) : ℂ) = _
  linear_combination (20*z - 6*z^2) * hz

private theorem rawMinor_02345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,2,3,4,5] = 120 := by
  rw [photon_expand_5,
    rawMinor_2345 z hz,rawMinor_0345 z hz,rawMinor_0245 z hz,rawMinor_0235 z hz,rawMinor_0234 z hz]
  change ((1*1 + 1*0) * (18 + 18*z - 2*z^3) +
    ((1*1 + 1*1) * (24 - 16*z - 10*z^2 - 6*z^3) +
    ((1*1 + 1*z) * (16 - 2*z^2 - 2*z^3) +
    ((1*1 + 1*z^2) * (20 + 2*z^2) +
    (1*1 + 1*z^3) * (18 - 2*z - 2*z^2 - 2*z^3)))) : ℂ) = _
  linear_combination (-2*z^2) * hz

private theorem rawMinor_12345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![1,2,3,4,5] = 120*z := by
  rw [photon_expand_5,
    rawMinor_2345 z hz,rawMinor_1345 z hz,rawMinor_1245 z hz,rawMinor_1235 z hz,rawMinor_1234 z hz]
  change ((1*0 + 1*1) * (18 + 18*z - 2*z^3) +
    ((1*1 + 1*1) * (-6 + 34*z + 10*z^2 + 4*z^3) +
    ((1*1 + 1*z) * (16 - 2*z^2 - 2*z^3) +
    ((1*1 + 1*z^2) * (-20 - 20*z - 18*z^2 - 20*z^3) +
    (1*1 + 1*z^3) * (-2 - 2*z - 2*z^2 + 18*z^3)))) : ℂ) = _
  linear_combination (-40*z + 18*z^2) * hz

private theorem rawMinor_01236 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,3,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1236 z hz,rawMinor_0236 z hz,rawMinor_0136 z hz,rawMinor_0126 z hz,rawMinor_0123 z hz]
  change ((1*1 + 1*0) * (18 + 2*z^2 + 2*z^3) +
    ((1*0 + 1*1) * (18 + 2*z^2 + 2*z^3) +
    ((1*1 + 1*1) * (-16 - 4*z^2 - 4*z^3) +
    ((1*1 + 1*z) * (2*z + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (-2 - 2*z)))) : ℂ) = _
  linear_combination (2 - 2*z) * hz

private theorem rawMinor_01246 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,4,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1246 z hz,rawMinor_0246 z hz,rawMinor_0146 z hz,rawMinor_0126 z hz,rawMinor_0124 z hz]
  change ((1*1 + 1*0) * (20*z + 2*z^3) +
    ((1*0 + 1*1) * (20 + 2*z^3) +
    ((1*1 + 1*1) * (-10 - 10*z - 4*z^3) +
    ((1*1 + 1*z^2) * (2*z + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (-2 - 2*z^2)))) : ℂ) = _
  linear_combination (-2 + 4*z - 2*z^2) * hz

private theorem rawMinor_01346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,3,4,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1346 z hz,rawMinor_0346 z hz,rawMinor_0146 z hz,rawMinor_0136 z hz,rawMinor_0134 z hz]
  change ((1*1 + 1*0) * (-16 - 6*z + 24*z^2 - 10*z^3) +
    ((1*0 + 1*1) * (34 + 4*z - 6*z^2 + 10*z^3) +
    ((1*1 + 1*z) * (-10 - 10*z - 4*z^3) +
    ((1*1 + 1*z^2) * (-16 - 4*z^2 - 4*z^3) +
    (1*1 + 1*z^4) * (-6 + 4*z + 4*z^2 - 6*z^3)))) : ℂ) = _
  linear_combination (-14 - 4*z + 10*z^2 - 6*z^3) * hz

private theorem rawMinor_02346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,2,3,4,6] = 120 := by
  rw [photon_expand_5,
    rawMinor_2346 z hz,rawMinor_0346 z hz,rawMinor_0246 z hz,rawMinor_0236 z hz,rawMinor_0234 z hz]
  change ((1*1 + 1*0) * (18 - 2*z + 18*z^2) +
    ((1*1 + 1*1) * (34 + 4*z - 6*z^2 + 10*z^3) +
    ((1*1 + 1*z) * (20 + 2*z^3) +
    ((1*1 + 1*z^2) * (18 + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (18 - 2*z - 2*z^2 - 2*z^3)))) : ℂ) = _
  linear_combination (22 + 2*z - 2*z^3) * hz

private theorem rawMinor_12346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![1,2,3,4,6] = 120*z^2 := by
  rw [photon_expand_5,
    rawMinor_2346 z hz,rawMinor_1346 z hz,rawMinor_1246 z hz,rawMinor_1236 z hz,rawMinor_1234 z hz]
  change ((1*0 + 1*1) * (18 - 2*z + 18*z^2) +
    ((1*1 + 1*1) * (-16 - 6*z + 24*z^2 - 10*z^3) +
    ((1*1 + 1*z) * (20*z + 2*z^3) +
    ((1*1 + 1*z^2) * (18 + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (-2 - 2*z - 2*z^2 + 18*z^3)))) : ℂ) = _
  linear_combination (2 + 2*z - 20*z^2 + 18*z^3) * hz

private theorem rawMinor_01256 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,2,5,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1256 z hz,rawMinor_0256 z hz,rawMinor_0156 z hz,rawMinor_0126 z hz,rawMinor_0125 z hz]
  change ((1*1 + 1*0) * (2*z + 20*z^2) +
    ((1*0 + 1*1) * (20 + 2*z) +
    ((1*1 + 1*1) * (-10 - 4*z - 10*z^2) +
    ((1*1 + 1*z^3) * (2*z + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (-2 - 2*z^3)))) : ℂ) = _
  linear_combination (-2 + 4*z^2 - 2*z^3) * hz

private theorem rawMinor_01356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,3,5,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1356 z hz,rawMinor_0356 z hz,rawMinor_0156 z hz,rawMinor_0136 z hz,rawMinor_0135 z hz]
  change ((1*1 + 1*0) * (-10 + 6*z - 4*z^2 + 30*z^3) +
    ((1*0 + 1*1) * (30 - 4*z + 6*z^2 - 10*z^3) +
    ((1*1 + 1*z) * (-10 - 4*z - 10*z^2) +
    ((1*1 + 1*z^3) * (-16 - 4*z^2 - 4*z^3) +
    (1*1 + 1*z^4) * (10*z + 6*z^2 + 10*z^3)))) : ℂ) = _
  linear_combination (-6 + 4*z - 8*z^2 + 10*z^3) * hz

private theorem rawMinor_02356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,2,3,5,6] = 120 := by
  rw [photon_expand_5,
    rawMinor_2356 z hz,rawMinor_0356 z hz,rawMinor_0256 z hz,rawMinor_0236 z hz,rawMinor_0235 z hz]
  change ((1*1 + 1*0) * (20 + 2*z + 2*z^2 + 20*z^3) +
    ((1*1 + 1*1) * (30 - 4*z + 6*z^2 - 10*z^3) +
    ((1*1 + 1*z) * (20 + 2*z) +
    ((1*1 + 1*z^3) * (18 + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (20 + 2*z^2)))) : ℂ) = _
  linear_combination (18 - 2*z + 4*z^2) * hz

private theorem rawMinor_12356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![1,2,3,5,6] = 120*z^3 := by
  rw [photon_expand_5,
    rawMinor_2356 z hz,rawMinor_1356 z hz,rawMinor_1256 z hz,rawMinor_1236 z hz,rawMinor_1235 z hz]
  change ((1*0 + 1*1) * (20 + 2*z + 2*z^2 + 20*z^3) +
    ((1*1 + 1*1) * (-10 + 6*z - 4*z^2 + 30*z^3) +
    ((1*1 + 1*z) * (2*z + 20*z^2) +
    ((1*1 + 1*z^3) * (18 + 2*z^2 + 2*z^3) +
    (1*1 + 1*z^4) * (-20 - 20*z - 18*z^2 - 20*z^3)))) : ℂ) = _
  linear_combination (-2 - 2*z + 4*z^2 - 20*z^3) * hz

private theorem rawMinor_01456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,1,4,5,6] = 0 := by
  rw [photon_expand_5,
    rawMinor_1456 z hz,rawMinor_0456 z hz,rawMinor_0156 z hz,rawMinor_0146 z hz,rawMinor_0145 z hz]
  change ((1*1 + 1*0) * (-40 - 34*z - 30*z^2 - 24*z^3) +
    ((1*0 + 1*1) * (40 + 16*z + 10*z^2 + 6*z^3) +
    ((1*1 + 1*z^2) * (-10 - 4*z - 10*z^2) +
    ((1*1 + 1*z^3) * (-10 - 10*z - 4*z^3) +
    (1*1 + 1*z^4) * (-12 + 4*z^2 + 4*z^3)))) : ℂ) = _
  linear_combination (-32 - 4*z^2 + 4*z^3) * hz

private theorem rawMinor_02456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,2,4,5,6] = 120 := by
  rw [photon_expand_5,
    rawMinor_2456 z hz,rawMinor_0456 z hz,rawMinor_0256 z hz,rawMinor_0246 z hz,rawMinor_0245 z hz]
  change ((1*1 + 1*0) * (-18*z - 20*z^2 - 18*z^3) +
    ((1*1 + 1*1) * (40 + 16*z + 10*z^2 + 6*z^3) +
    ((1*1 + 1*z^2) * (20 + 2*z) +
    ((1*1 + 1*z^3) * (20 + 2*z^3) +
    (1*1 + 1*z^4) * (16 - 2*z^2 - 2*z^3)))) : ℂ) = _
  linear_combination (16 + 2*z^2 - 2*z^3) * hz

private theorem rawMinor_12456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![1,2,4,5,6] = -120 - 120*z - 120*z^2 - 120*z^3 := by
  rw [photon_expand_5,
    rawMinor_2456 z hz,rawMinor_1456 z hz,rawMinor_1256 z hz,rawMinor_1246 z hz,rawMinor_1245 z hz]
  change ((1*0 + 1*1) * (-18*z - 20*z^2 - 18*z^3) +
    ((1*1 + 1*1) * (-40 - 34*z - 30*z^2 - 24*z^3) +
    ((1*1 + 1*z^2) * (2*z + 20*z^2) +
    ((1*1 + 1*z^3) * (20*z + 2*z^3) +
    (1*1 + 1*z^4) * (16 - 2*z^2 - 2*z^3)))) : ℂ) = _
  linear_combination (56 + 2*z^2 - 2*z^3) * hz

private theorem rawMinor_03456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![0,3,4,5,6] = 120 := by
  rw [photon_expand_5,
    rawMinor_3456 z hz,rawMinor_0456 z hz,rawMinor_0356 z hz,rawMinor_0346 z hz,rawMinor_0345 z hz]
  change ((1*1 + 1*0) * (64) +
    ((1*1 + 1*z) * (40 + 16*z + 10*z^2 + 6*z^3) +
    ((1*1 + 1*z^2) * (30 - 4*z + 6*z^2 - 10*z^3) +
    ((1*1 + 1*z^3) * (34 + 4*z - 6*z^2 + 10*z^3) +
    (1*1 + 1*z^4) * (24 - 16*z - 10*z^2 - 6*z^3)))) : ℂ) = _
  linear_combination (72 - 32*z + 6*z^2 - 6*z^3) * hz

private theorem rawMinor_13456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![1,3,4,5,6] = 120 := by
  rw [photon_expand_5,
    rawMinor_3456 z hz,rawMinor_1456 z hz,rawMinor_1356 z hz,rawMinor_1346 z hz,rawMinor_1345 z hz]
  change ((1*0 + 1*1) * (64) +
    ((1*1 + 1*z) * (-40 - 34*z - 30*z^2 - 24*z^3) +
    ((1*1 + 1*z^2) * (-10 + 6*z - 4*z^2 + 30*z^3) +
    ((1*1 + 1*z^3) * (-16 - 6*z + 24*z^2 - 10*z^3) +
    (1*1 + 1*z^4) * (-6 + 34*z + 10*z^2 + 4*z^3)))) : ℂ) = _
  linear_combination (-128 + 88*z - 4*z^2 + 4*z^3) * hz

private theorem rawMinor_23456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![2,3,4,5,6] ![2,3,4,5,6] = 240 := by
  rw [photon_expand_5,
    rawMinor_3456 z hz,rawMinor_2456 z hz,rawMinor_2356 z hz,rawMinor_2346 z hz,rawMinor_2345 z hz]
  change ((1*1 + 1*1) * (64) +
    ((1*1 + 1*z) * (-18*z - 20*z^2 - 18*z^3) +
    ((1*1 + 1*z^2) * (20 + 2*z + 2*z^2 + 20*z^3) +
    ((1*1 + 1*z^3) * (18 - 2*z + 18*z^2) +
    (1*1 + 1*z^4) * (18 + 18*z - 2*z^3)))) : ℂ) = _
  linear_combination (-56 + 56*z + 2*z^2 - 2*z^3) * hz

private theorem rawMinor_012345 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,1,2,3,4,5] = 120 := by
  rw [photon_expand_6,
    rawMinor_12345 z hz,rawMinor_02345 z hz,rawMinor_01345 z hz,rawMinor_01245 z hz,rawMinor_01235 z hz,rawMinor_01234 z hz]
  change ((0*1 + 1*0) * (120*z) +
    ((0*0 + 1*1) * (120) +
    ((0*1 + 1*1) * (0) +
    ((0*1 + 1*z) * (0) +
    ((0*1 + 1*z^2) * (0) +
    (0*1 + 1*z^3) * (0))))) : ℂ) = _
  ring

private theorem rawMinor_012346 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,1,2,3,4,6] = 120 := by
  rw [photon_expand_6,
    rawMinor_12346 z hz,rawMinor_02346 z hz,rawMinor_01346 z hz,rawMinor_01246 z hz,rawMinor_01236 z hz,rawMinor_01234 z hz]
  change ((0*1 + 1*0) * (120*z^2) +
    ((0*0 + 1*1) * (120) +
    ((0*1 + 1*1) * (0) +
    ((0*1 + 1*z) * (0) +
    ((0*1 + 1*z^2) * (0) +
    (0*1 + 1*z^4) * (0))))) : ℂ) = _
  ring

private theorem rawMinor_012356 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,1,2,3,5,6] = 120 := by
  rw [photon_expand_6,
    rawMinor_12356 z hz,rawMinor_02356 z hz,rawMinor_01356 z hz,rawMinor_01256 z hz,rawMinor_01236 z hz,rawMinor_01235 z hz]
  change ((0*1 + 1*0) * (120*z^3) +
    ((0*0 + 1*1) * (120) +
    ((0*1 + 1*1) * (0) +
    ((0*1 + 1*z) * (0) +
    ((0*1 + 1*z^3) * (0) +
    (0*1 + 1*z^4) * (0))))) : ℂ) = _
  ring

private theorem rawMinor_012456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,1,2,4,5,6] = 120 := by
  rw [photon_expand_6,
    rawMinor_12456 z hz,rawMinor_02456 z hz,rawMinor_01456 z hz,rawMinor_01256 z hz,rawMinor_01246 z hz,rawMinor_01245 z hz]
  change ((0*1 + 1*0) * (-120 - 120*z - 120*z^2 - 120*z^3) +
    ((0*0 + 1*1) * (120) +
    ((0*1 + 1*1) * (0) +
    ((0*1 + 1*z^2) * (0) +
    ((0*1 + 1*z^3) * (0) +
    (0*1 + 1*z^4) * (0))))) : ℂ) = _
  ring

private theorem rawMinor_013456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,1,3,4,5,6] = 120 := by
  rw [photon_expand_6,
    rawMinor_13456 z hz,rawMinor_03456 z hz,rawMinor_01456 z hz,rawMinor_01356 z hz,rawMinor_01346 z hz,rawMinor_01345 z hz]
  change ((0*1 + 1*0) * (120) +
    ((0*0 + 1*1) * (120) +
    ((0*1 + 1*z) * (0) +
    ((0*1 + 1*z^2) * (0) +
    ((0*1 + 1*z^3) * (0) +
    (0*1 + 1*z^4) * (0))))) : ℂ) = _
  ring

private theorem rawMinor_023456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![0,2,3,4,5,6] = 0 := by
  rw [photon_expand_6,
    rawMinor_23456 z hz,rawMinor_03456 z hz,rawMinor_02456 z hz,rawMinor_02356 z hz,rawMinor_02346 z hz,rawMinor_02345 z hz]
  change ((0*1 + 1*0) * (240) +
    ((0*1 + 1*1) * (120) +
    ((0*1 + 1*z) * (120) +
    ((0*1 + 1*z^2) * (120) +
    ((0*1 + 1*z^3) * (120) +
    (0*1 + 1*z^4) * (120))))) : ℂ) = _
  linear_combination (120) * hz

private theorem rawMinor_123456 (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    photonMinor (rawSeven z) ![1,2,3,4,5,6] ![1,2,3,4,5,6] = 840 := by
  rw [photon_expand_6,
    rawMinor_23456 z hz,rawMinor_13456 z hz,rawMinor_12456 z hz,rawMinor_12356 z hz,rawMinor_12346 z hz,rawMinor_12345 z hz]
  change ((0*0 + 1*1) * (240) +
    ((0*1 + 1*1) * (120) +
    ((0*1 + 1*z) * (-120 - 120*z - 120*z^2 - 120*z^3) +
    ((0*1 + 1*z^2) * (120*z^3) +
    ((0*1 + 1*z^3) * (120*z^2) +
    (0*1 + 1*z^4) * (120*z))))) : ℂ) = _
  linear_combination (-480 + 360*z) * hz

theorem rawSeven_permanent (z : ℂ) (hz : z^4+z^3+z^2+z+1 = 0) :
    (rawSeven z).permanent = 1440 := by
  rw [← photon_all,photon_expand_7,
    rawMinor_123456 z hz,rawMinor_023456 z hz,rawMinor_013456 z hz,rawMinor_012456 z hz,rawMinor_012356 z hz,rawMinor_012346 z hz,rawMinor_012345 z hz]
  change ((1*1 + 0*0) * (840) +
    ((1*0 + 0*1) * (0) +
    ((1*1 + 0*1) * (120) +
    ((1*1 + 0*z) * (120) +
    ((1*1 + 0*z^2) * (120) +
    ((1*1 + 0*z^3) * (120) +
    (1*1 + 0*z^4) * (120)))))) : ℂ) = _
  ring

end QuantumImmanantPetz
