module

public import QuantumImmanantPetz.LabelData

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Small reductions for the action laws and the containment tests. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 64000000

private theorem actionValid1row_0 : rankCheck 1 0 = true := by
  decide +kernel

theorem actionValid1 : ranksValid 1 := by
  change [0].all (rankCheck 1) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    actionValid1row_0]

private theorem catalogueValid1row_0 : catalogueRow 1 labels1 (insideExtensions 1) 1 = true := by
  decide +kernel

theorem catalogueValid1 : catalogueProof 1 labels1 (insideExtensions 1) := by
  unfold catalogueProof
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  conv_lhs => arg 1; unfold labels1
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    catalogueValid1row_0]

theorem labelledCount1 :
    Nat.card (Subgroup (Perm (Fin 1))) = 1 ∧
    Nat.card (Σ H : Subgroup (Perm (Fin 1)), ConjClasses H) = 1 := by
  rw [catalogue_card actionValid1 catalogueValid1,catalogue_classes actionValid1 catalogueValid1]
  decide +kernel

private theorem actionValid2row_0 : rankCheck 2 0 = true := by
  decide +kernel

private theorem actionValid2row_1 : rankCheck 2 1 = true := by
  decide +kernel

theorem actionValid2 : ranksValid 2 := by
  change [0,1].all (rankCheck 2) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    actionValid2row_0,
    actionValid2row_1]

private theorem catalogueValid2row_0 : catalogueRow 2 labels2 (insideExtensions 2) 1 = true := by
  decide +kernel

private theorem catalogueValid2row_1 : catalogueRow 2 labels2 (insideExtensions 2) 3 = true := by
  decide +kernel

theorem catalogueValid2 : catalogueProof 2 labels2 (insideExtensions 2) := by
  unfold catalogueProof
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  conv_lhs => arg 1; unfold labels2
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    catalogueValid2row_0,
    catalogueValid2row_1]

theorem labelledCount2 :
    Nat.card (Subgroup (Perm (Fin 2))) = 2 ∧
    Nat.card (Σ H : Subgroup (Perm (Fin 2)), ConjClasses H) = 3 := by
  rw [catalogue_card actionValid2 catalogueValid2,catalogue_classes actionValid2 catalogueValid2]
  decide +kernel

private theorem actionValid3row_0 : rankCheck 3 0 = true := by
  decide +kernel

private theorem actionValid3row_1 : rankCheck 3 1 = true := by
  decide +kernel

private theorem actionValid3row_2 : rankCheck 3 2 = true := by
  decide +kernel

private theorem actionValid3row_3 : rankCheck 3 3 = true := by
  decide +kernel

private theorem actionValid3row_4 : rankCheck 3 4 = true := by
  decide +kernel

private theorem actionValid3row_5 : rankCheck 3 5 = true := by
  decide +kernel

theorem actionValid3 : ranksValid 3 := by
  change [0,1,2,3,4,5].all (rankCheck 3) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    actionValid3row_0,
    actionValid3row_1,
    actionValid3row_2,
    actionValid3row_3,
    actionValid3row_4,
    actionValid3row_5]

private theorem catalogueValid3row_0 : catalogueRow 3 labels3 (insideExtensions 3) 1 = true := by
  decide +kernel

private theorem catalogueValid3row_1 : catalogueRow 3 labels3 (insideExtensions 3) 3 = true := by
  decide +kernel

private theorem catalogueValid3row_2 : catalogueRow 3 labels3 (insideExtensions 3) 5 = true := by
  decide +kernel

private theorem catalogueValid3row_3 : catalogueRow 3 labels3 (insideExtensions 3) 25 = true := by
  decide +kernel

private theorem catalogueValid3row_4 : catalogueRow 3 labels3 (insideExtensions 3) 33 = true := by
  decide +kernel

private theorem catalogueValid3row_5 : catalogueRow 3 labels3 (insideExtensions 3) 63 = true := by
  decide +kernel

theorem catalogueValid3 : catalogueProof 3 labels3 (insideExtensions 3) := by
  unfold catalogueProof
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  conv_lhs => arg 1; unfold labels3
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    catalogueValid3row_0,
    catalogueValid3row_1,
    catalogueValid3row_2,
    catalogueValid3row_3,
    catalogueValid3row_4,
    catalogueValid3row_5]

theorem labelledCount3 :
    Nat.card (Subgroup (Perm (Fin 3))) = 6 ∧
    Nat.card (Σ H : Subgroup (Perm (Fin 3)), ConjClasses H) = 13 := by
  rw [catalogue_card actionValid3 catalogueValid3,catalogue_classes actionValid3 catalogueValid3]
  decide +kernel

private theorem actionValid4row_0 : rankCheck 4 0 = true := by
  decide +kernel

private theorem actionValid4row_1 : rankCheck 4 1 = true := by
  decide +kernel

private theorem actionValid4row_2 : rankCheck 4 2 = true := by
  decide +kernel

private theorem actionValid4row_3 : rankCheck 4 3 = true := by
  decide +kernel

private theorem actionValid4row_4 : rankCheck 4 4 = true := by
  decide +kernel

private theorem actionValid4row_5 : rankCheck 4 5 = true := by
  decide +kernel

private theorem actionValid4row_6 : rankCheck 4 6 = true := by
  decide +kernel

private theorem actionValid4row_7 : rankCheck 4 7 = true := by
  decide +kernel

private theorem actionValid4row_8 : rankCheck 4 8 = true := by
  decide +kernel

private theorem actionValid4row_9 : rankCheck 4 9 = true := by
  decide +kernel

private theorem actionValid4row_10 : rankCheck 4 10 = true := by
  decide +kernel

private theorem actionValid4row_11 : rankCheck 4 11 = true := by
  decide +kernel

private theorem actionValid4row_12 : rankCheck 4 12 = true := by
  decide +kernel

private theorem actionValid4row_13 : rankCheck 4 13 = true := by
  decide +kernel

private theorem actionValid4row_14 : rankCheck 4 14 = true := by
  decide +kernel

private theorem actionValid4row_15 : rankCheck 4 15 = true := by
  decide +kernel

private theorem actionValid4row_16 : rankCheck 4 16 = true := by
  decide +kernel

private theorem actionValid4row_17 : rankCheck 4 17 = true := by
  decide +kernel

private theorem actionValid4row_18 : rankCheck 4 18 = true := by
  decide +kernel

private theorem actionValid4row_19 : rankCheck 4 19 = true := by
  decide +kernel

private theorem actionValid4row_20 : rankCheck 4 20 = true := by
  decide +kernel

private theorem actionValid4row_21 : rankCheck 4 21 = true := by
  decide +kernel

private theorem actionValid4row_22 : rankCheck 4 22 = true := by
  decide +kernel

private theorem actionValid4row_23 : rankCheck 4 23 = true := by
  decide +kernel

theorem actionValid4 : ranksValid 4 := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
      20,21,22,23].all (rankCheck 4) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    actionValid4row_0,
    actionValid4row_1,
    actionValid4row_2,
    actionValid4row_3,
    actionValid4row_4,
    actionValid4row_5,
    actionValid4row_6,
    actionValid4row_7,
    actionValid4row_8,
    actionValid4row_9,
    actionValid4row_10,
    actionValid4row_11,
    actionValid4row_12,
    actionValid4row_13,
    actionValid4row_14,
    actionValid4row_15,
    actionValid4row_16,
    actionValid4row_17,
    actionValid4row_18,
    actionValid4row_19,
    actionValid4row_20,
    actionValid4row_21,
    actionValid4row_22,
    actionValid4row_23]

private theorem catalogueValid4row_0 : catalogueRow 4 labels4 (insideExtensions 4) 1 = true := by
  decide +kernel

private theorem catalogueValid4row_1 : catalogueRow 4 labels4 (insideExtensions 4) 3 = true := by
  decide +kernel

private theorem catalogueValid4row_2 : catalogueRow 4 labels4 (insideExtensions 4) 5 = true := by
  decide +kernel

private theorem catalogueValid4row_3 : catalogueRow 4 labels4 (insideExtensions 4) 25 = true := by
  decide +kernel

private theorem catalogueValid4row_4 : catalogueRow 4 labels4 (insideExtensions 4) 33 = true := by
  decide +kernel

private theorem catalogueValid4row_5 : catalogueRow 4 labels4 (insideExtensions 4) 63 = true := by
  decide +kernel

private theorem catalogueValid4row_6 : catalogueRow 4 labels4 (insideExtensions 4) 65 = true := by
  decide +kernel

private theorem catalogueValid4row_7 : catalogueRow 4 labels4 (insideExtensions 4) 129 = true := by
  decide +kernel

private theorem catalogueValid4row_8 : catalogueRow 4 labels4 (insideExtensions 4) 195 = true := by
  decide +kernel

private theorem catalogueValid4row_9 : catalogueRow 4 labels4 (insideExtensions 4) 4353 = true := by
  decide +kernel

private theorem catalogueValid4row_10 : catalogueRow 4 labels4 (insideExtensions 4) 16385 = true := by
  decide +kernel

private theorem catalogueValid4row_11 : catalogueRow 4 labels4 (insideExtensions 4) 20805 = true := by
  decide +kernel

private theorem catalogueValid4row_12 : catalogueRow 4 labels4 (insideExtensions 4) 65537 = true := by
  decide +kernel

private theorem catalogueValid4row_13 : catalogueRow 4 labels4 (insideExtensions 4) 81953 = true := by
  decide +kernel

private theorem catalogueValid4row_14 : catalogueRow 4 labels4 (insideExtensions 4) 328193 = true := by
  decide +kernel

private theorem catalogueValid4row_15 : catalogueRow 4 labels4 (insideExtensions 4) 526337 = true := by
  decide +kernel

private theorem catalogueValid4row_16 : catalogueRow 4 labels4 (insideExtensions 4) 1081345 = true := by
  decide +kernel

private theorem catalogueValid4row_17 : catalogueRow 4 labels4 (insideExtensions 4) 2097153 = true := by
  decide +kernel

private theorem catalogueValid4row_18 : catalogueRow 4 labels4 (insideExtensions 4) 2623585 = true := by
  decide +kernel

private theorem catalogueValid4row_19 : catalogueRow 4 labels4 (insideExtensions 4) 3194883 = true := by
  decide +kernel

private theorem catalogueValid4row_20 : catalogueRow 4 labels4 (insideExtensions 4) 4325505 = true := by
  decide +kernel

private theorem catalogueValid4row_21 : catalogueRow 4 labels4 (insideExtensions 4) 8388609 = true := by
  decide +kernel

private theorem catalogueValid4row_22 : catalogueRow 4 labels4 (insideExtensions 4) 8397825 = true := by
  decide +kernel

private theorem catalogueValid4row_23 : catalogueRow 4 labels4 (insideExtensions 4) 8454273 = true := by
  decide +kernel

private theorem catalogueValid4row_24 : catalogueRow 4 labels4 (insideExtensions 4) 8733345 = true := by
  decide +kernel

private theorem catalogueValid4row_25 : catalogueRow 4 labels4 (insideExtensions 4) 10066329 = true := by
  decide +kernel

private theorem catalogueValid4row_26 : catalogueRow 4 labels4 (insideExtensions 4) 10485765 = true := by
  decide +kernel

private theorem catalogueValid4row_27 : catalogueRow 4 labels4 (insideExtensions 4) 10560645 = true := by
  decide +kernel

private theorem catalogueValid4row_28 : catalogueRow 4 labels4 (insideExtensions 4) 12779715 = true := by
  decide +kernel

private theorem catalogueValid4row_29 : catalogueRow 4 labels4 (insideExtensions 4) 16777215 = true := by
  decide +kernel

theorem catalogueValid4 : catalogueProof 4 labels4 (insideExtensions 4) := by
  unfold catalogueProof
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  conv_lhs => arg 1; unfold labels4
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    catalogueValid4row_0,
    catalogueValid4row_1,
    catalogueValid4row_2,
    catalogueValid4row_3,
    catalogueValid4row_4,
    catalogueValid4row_5,
    catalogueValid4row_6,
    catalogueValid4row_7,
    catalogueValid4row_8,
    catalogueValid4row_9,
    catalogueValid4row_10,
    catalogueValid4row_11,
    catalogueValid4row_12,
    catalogueValid4row_13,
    catalogueValid4row_14,
    catalogueValid4row_15,
    catalogueValid4row_16,
    catalogueValid4row_17,
    catalogueValid4row_18,
    catalogueValid4row_19,
    catalogueValid4row_20,
    catalogueValid4row_21,
    catalogueValid4row_22,
    catalogueValid4row_23,
    catalogueValid4row_24,
    catalogueValid4row_25,
    catalogueValid4row_26,
    catalogueValid4row_27,
    catalogueValid4row_28,
    catalogueValid4row_29]

theorem labelledCount4 :
    Nat.card (Subgroup (Perm (Fin 4))) = 30 ∧
    Nat.card (Σ H : Subgroup (Perm (Fin 4)), ConjClasses H) = 95 := by
  rw [catalogue_card actionValid4 catalogueValid4,catalogue_classes actionValid4 catalogueValid4]
  decide +kernel

private theorem actionValid5row_0 : rankCheck 5 0 = true := by
  decide +kernel

private theorem actionValid5row_1 : rankCheck 5 1 = true := by
  decide +kernel

private theorem actionValid5row_2 : rankCheck 5 2 = true := by
  decide +kernel

private theorem actionValid5row_3 : rankCheck 5 3 = true := by
  decide +kernel

private theorem actionValid5row_4 : rankCheck 5 4 = true := by
  decide +kernel

private theorem actionValid5row_5 : rankCheck 5 5 = true := by
  decide +kernel

private theorem actionValid5row_6 : rankCheck 5 6 = true := by
  decide +kernel

private theorem actionValid5row_7 : rankCheck 5 7 = true := by
  decide +kernel

private theorem actionValid5row_8 : rankCheck 5 8 = true := by
  decide +kernel

private theorem actionValid5row_9 : rankCheck 5 9 = true := by
  decide +kernel

private theorem actionValid5row_10 : rankCheck 5 10 = true := by
  decide +kernel

private theorem actionValid5row_11 : rankCheck 5 11 = true := by
  decide +kernel

private theorem actionValid5row_12 : rankCheck 5 12 = true := by
  decide +kernel

private theorem actionValid5row_13 : rankCheck 5 13 = true := by
  decide +kernel

private theorem actionValid5row_14 : rankCheck 5 14 = true := by
  decide +kernel

private theorem actionValid5row_15 : rankCheck 5 15 = true := by
  decide +kernel

private theorem actionValid5row_16 : rankCheck 5 16 = true := by
  decide +kernel

private theorem actionValid5row_17 : rankCheck 5 17 = true := by
  decide +kernel

private theorem actionValid5row_18 : rankCheck 5 18 = true := by
  decide +kernel

private theorem actionValid5row_19 : rankCheck 5 19 = true := by
  decide +kernel

private theorem actionValid5row_20 : rankCheck 5 20 = true := by
  decide +kernel

private theorem actionValid5row_21 : rankCheck 5 21 = true := by
  decide +kernel

private theorem actionValid5row_22 : rankCheck 5 22 = true := by
  decide +kernel

private theorem actionValid5row_23 : rankCheck 5 23 = true := by
  decide +kernel

private theorem actionValid5row_24 : rankCheck 5 24 = true := by
  decide +kernel

private theorem actionValid5row_25 : rankCheck 5 25 = true := by
  decide +kernel

private theorem actionValid5row_26 : rankCheck 5 26 = true := by
  decide +kernel

private theorem actionValid5row_27 : rankCheck 5 27 = true := by
  decide +kernel

private theorem actionValid5row_28 : rankCheck 5 28 = true := by
  decide +kernel

private theorem actionValid5row_29 : rankCheck 5 29 = true := by
  decide +kernel

private theorem actionValid5row_30 : rankCheck 5 30 = true := by
  decide +kernel

private theorem actionValid5row_31 : rankCheck 5 31 = true := by
  decide +kernel

private theorem actionValid5row_32 : rankCheck 5 32 = true := by
  decide +kernel

private theorem actionValid5row_33 : rankCheck 5 33 = true := by
  decide +kernel

private theorem actionValid5row_34 : rankCheck 5 34 = true := by
  decide +kernel

private theorem actionValid5row_35 : rankCheck 5 35 = true := by
  decide +kernel

private theorem actionValid5row_36 : rankCheck 5 36 = true := by
  decide +kernel

private theorem actionValid5row_37 : rankCheck 5 37 = true := by
  decide +kernel

private theorem actionValid5row_38 : rankCheck 5 38 = true := by
  decide +kernel

private theorem actionValid5row_39 : rankCheck 5 39 = true := by
  decide +kernel

private theorem actionValid5row_40 : rankCheck 5 40 = true := by
  decide +kernel

private theorem actionValid5row_41 : rankCheck 5 41 = true := by
  decide +kernel

private theorem actionValid5row_42 : rankCheck 5 42 = true := by
  decide +kernel

private theorem actionValid5row_43 : rankCheck 5 43 = true := by
  decide +kernel

private theorem actionValid5row_44 : rankCheck 5 44 = true := by
  decide +kernel

private theorem actionValid5row_45 : rankCheck 5 45 = true := by
  decide +kernel

private theorem actionValid5row_46 : rankCheck 5 46 = true := by
  decide +kernel

private theorem actionValid5row_47 : rankCheck 5 47 = true := by
  decide +kernel

private theorem actionValid5row_48 : rankCheck 5 48 = true := by
  decide +kernel

private theorem actionValid5row_49 : rankCheck 5 49 = true := by
  decide +kernel

private theorem actionValid5row_50 : rankCheck 5 50 = true := by
  decide +kernel

private theorem actionValid5row_51 : rankCheck 5 51 = true := by
  decide +kernel

private theorem actionValid5row_52 : rankCheck 5 52 = true := by
  decide +kernel

private theorem actionValid5row_53 : rankCheck 5 53 = true := by
  decide +kernel

private theorem actionValid5row_54 : rankCheck 5 54 = true := by
  decide +kernel

private theorem actionValid5row_55 : rankCheck 5 55 = true := by
  decide +kernel

private theorem actionValid5row_56 : rankCheck 5 56 = true := by
  decide +kernel

private theorem actionValid5row_57 : rankCheck 5 57 = true := by
  decide +kernel

private theorem actionValid5row_58 : rankCheck 5 58 = true := by
  decide +kernel

private theorem actionValid5row_59 : rankCheck 5 59 = true := by
  decide +kernel

private theorem actionValid5row_60 : rankCheck 5 60 = true := by
  decide +kernel

private theorem actionValid5row_61 : rankCheck 5 61 = true := by
  decide +kernel

private theorem actionValid5row_62 : rankCheck 5 62 = true := by
  decide +kernel

private theorem actionValid5row_63 : rankCheck 5 63 = true := by
  decide +kernel

private theorem actionValid5row_64 : rankCheck 5 64 = true := by
  decide +kernel

private theorem actionValid5row_65 : rankCheck 5 65 = true := by
  decide +kernel

private theorem actionValid5row_66 : rankCheck 5 66 = true := by
  decide +kernel

private theorem actionValid5row_67 : rankCheck 5 67 = true := by
  decide +kernel

private theorem actionValid5row_68 : rankCheck 5 68 = true := by
  decide +kernel

private theorem actionValid5row_69 : rankCheck 5 69 = true := by
  decide +kernel

private theorem actionValid5row_70 : rankCheck 5 70 = true := by
  decide +kernel

private theorem actionValid5row_71 : rankCheck 5 71 = true := by
  decide +kernel

private theorem actionValid5row_72 : rankCheck 5 72 = true := by
  decide +kernel

private theorem actionValid5row_73 : rankCheck 5 73 = true := by
  decide +kernel

private theorem actionValid5row_74 : rankCheck 5 74 = true := by
  decide +kernel

private theorem actionValid5row_75 : rankCheck 5 75 = true := by
  decide +kernel

private theorem actionValid5row_76 : rankCheck 5 76 = true := by
  decide +kernel

private theorem actionValid5row_77 : rankCheck 5 77 = true := by
  decide +kernel

private theorem actionValid5row_78 : rankCheck 5 78 = true := by
  decide +kernel

private theorem actionValid5row_79 : rankCheck 5 79 = true := by
  decide +kernel

private theorem actionValid5row_80 : rankCheck 5 80 = true := by
  decide +kernel

private theorem actionValid5row_81 : rankCheck 5 81 = true := by
  decide +kernel

private theorem actionValid5row_82 : rankCheck 5 82 = true := by
  decide +kernel

private theorem actionValid5row_83 : rankCheck 5 83 = true := by
  decide +kernel

private theorem actionValid5row_84 : rankCheck 5 84 = true := by
  decide +kernel

private theorem actionValid5row_85 : rankCheck 5 85 = true := by
  decide +kernel

private theorem actionValid5row_86 : rankCheck 5 86 = true := by
  decide +kernel

private theorem actionValid5row_87 : rankCheck 5 87 = true := by
  decide +kernel

private theorem actionValid5row_88 : rankCheck 5 88 = true := by
  decide +kernel

private theorem actionValid5row_89 : rankCheck 5 89 = true := by
  decide +kernel

private theorem actionValid5row_90 : rankCheck 5 90 = true := by
  decide +kernel

private theorem actionValid5row_91 : rankCheck 5 91 = true := by
  decide +kernel

private theorem actionValid5row_92 : rankCheck 5 92 = true := by
  decide +kernel

private theorem actionValid5row_93 : rankCheck 5 93 = true := by
  decide +kernel

private theorem actionValid5row_94 : rankCheck 5 94 = true := by
  decide +kernel

private theorem actionValid5row_95 : rankCheck 5 95 = true := by
  decide +kernel

private theorem actionValid5row_96 : rankCheck 5 96 = true := by
  decide +kernel

private theorem actionValid5row_97 : rankCheck 5 97 = true := by
  decide +kernel

private theorem actionValid5row_98 : rankCheck 5 98 = true := by
  decide +kernel

private theorem actionValid5row_99 : rankCheck 5 99 = true := by
  decide +kernel

private theorem actionValid5row_100 : rankCheck 5 100 = true := by
  decide +kernel

private theorem actionValid5row_101 : rankCheck 5 101 = true := by
  decide +kernel

private theorem actionValid5row_102 : rankCheck 5 102 = true := by
  decide +kernel

private theorem actionValid5row_103 : rankCheck 5 103 = true := by
  decide +kernel

private theorem actionValid5row_104 : rankCheck 5 104 = true := by
  decide +kernel

private theorem actionValid5row_105 : rankCheck 5 105 = true := by
  decide +kernel

private theorem actionValid5row_106 : rankCheck 5 106 = true := by
  decide +kernel

private theorem actionValid5row_107 : rankCheck 5 107 = true := by
  decide +kernel

private theorem actionValid5row_108 : rankCheck 5 108 = true := by
  decide +kernel

private theorem actionValid5row_109 : rankCheck 5 109 = true := by
  decide +kernel

private theorem actionValid5row_110 : rankCheck 5 110 = true := by
  decide +kernel

private theorem actionValid5row_111 : rankCheck 5 111 = true := by
  decide +kernel

private theorem actionValid5row_112 : rankCheck 5 112 = true := by
  decide +kernel

private theorem actionValid5row_113 : rankCheck 5 113 = true := by
  decide +kernel

private theorem actionValid5row_114 : rankCheck 5 114 = true := by
  decide +kernel

private theorem actionValid5row_115 : rankCheck 5 115 = true := by
  decide +kernel

private theorem actionValid5row_116 : rankCheck 5 116 = true := by
  decide +kernel

private theorem actionValid5row_117 : rankCheck 5 117 = true := by
  decide +kernel

private theorem actionValid5row_118 : rankCheck 5 118 = true := by
  decide +kernel

private theorem actionValid5row_119 : rankCheck 5 119 = true := by
  decide +kernel

theorem actionValid5 : ranksValid 5 := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
      20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,
      40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
      60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,
      80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,
      100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119].all (rankCheck 5) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    actionValid5row_0,
    actionValid5row_1,
    actionValid5row_2,
    actionValid5row_3,
    actionValid5row_4,
    actionValid5row_5,
    actionValid5row_6,
    actionValid5row_7,
    actionValid5row_8,
    actionValid5row_9,
    actionValid5row_10,
    actionValid5row_11,
    actionValid5row_12,
    actionValid5row_13,
    actionValid5row_14,
    actionValid5row_15,
    actionValid5row_16,
    actionValid5row_17,
    actionValid5row_18,
    actionValid5row_19,
    actionValid5row_20,
    actionValid5row_21,
    actionValid5row_22,
    actionValid5row_23,
    actionValid5row_24,
    actionValid5row_25,
    actionValid5row_26,
    actionValid5row_27,
    actionValid5row_28,
    actionValid5row_29,
    actionValid5row_30,
    actionValid5row_31,
    actionValid5row_32,
    actionValid5row_33,
    actionValid5row_34,
    actionValid5row_35,
    actionValid5row_36,
    actionValid5row_37,
    actionValid5row_38,
    actionValid5row_39,
    actionValid5row_40,
    actionValid5row_41,
    actionValid5row_42,
    actionValid5row_43,
    actionValid5row_44,
    actionValid5row_45,
    actionValid5row_46,
    actionValid5row_47,
    actionValid5row_48,
    actionValid5row_49,
    actionValid5row_50,
    actionValid5row_51,
    actionValid5row_52,
    actionValid5row_53,
    actionValid5row_54,
    actionValid5row_55,
    actionValid5row_56,
    actionValid5row_57,
    actionValid5row_58,
    actionValid5row_59,
    actionValid5row_60,
    actionValid5row_61,
    actionValid5row_62,
    actionValid5row_63,
    actionValid5row_64,
    actionValid5row_65,
    actionValid5row_66,
    actionValid5row_67,
    actionValid5row_68,
    actionValid5row_69,
    actionValid5row_70,
    actionValid5row_71,
    actionValid5row_72,
    actionValid5row_73,
    actionValid5row_74,
    actionValid5row_75,
    actionValid5row_76,
    actionValid5row_77,
    actionValid5row_78,
    actionValid5row_79,
    actionValid5row_80,
    actionValid5row_81,
    actionValid5row_82,
    actionValid5row_83,
    actionValid5row_84,
    actionValid5row_85,
    actionValid5row_86,
    actionValid5row_87,
    actionValid5row_88,
    actionValid5row_89,
    actionValid5row_90,
    actionValid5row_91,
    actionValid5row_92,
    actionValid5row_93,
    actionValid5row_94,
    actionValid5row_95,
    actionValid5row_96,
    actionValid5row_97,
    actionValid5row_98,
    actionValid5row_99,
    actionValid5row_100,
    actionValid5row_101,
    actionValid5row_102,
    actionValid5row_103,
    actionValid5row_104,
    actionValid5row_105,
    actionValid5row_106,
    actionValid5row_107,
    actionValid5row_108,
    actionValid5row_109,
    actionValid5row_110,
    actionValid5row_111,
    actionValid5row_112,
    actionValid5row_113,
    actionValid5row_114,
    actionValid5row_115,
    actionValid5row_116,
    actionValid5row_117,
    actionValid5row_118,
    actionValid5row_119]

private theorem catalogueValid5row_0 : catalogueRow 5 labels5 (insideExtensions 5) 1 = true := by
  decide +kernel

private theorem catalogueValid5row_1 : catalogueRow 5 labels5 (insideExtensions 5) 3 = true := by
  decide +kernel

private theorem catalogueValid5row_2 : catalogueRow 5 labels5 (insideExtensions 5) 5 = true := by
  decide +kernel

private theorem catalogueValid5row_3 : catalogueRow 5 labels5 (insideExtensions 5) 25 = true := by
  decide +kernel

private theorem catalogueValid5row_4 : catalogueRow 5 labels5 (insideExtensions 5) 33 = true := by
  decide +kernel

private theorem catalogueValid5row_5 : catalogueRow 5 labels5 (insideExtensions 5) 63 = true := by
  decide +kernel

private theorem catalogueValid5row_6 : catalogueRow 5 labels5 (insideExtensions 5) 65 = true := by
  decide +kernel

private theorem catalogueValid5row_7 : catalogueRow 5 labels5 (insideExtensions 5) 129 = true := by
  decide +kernel

private theorem catalogueValid5row_8 : catalogueRow 5 labels5 (insideExtensions 5) 195 = true := by
  decide +kernel

private theorem catalogueValid5row_9 : catalogueRow 5 labels5 (insideExtensions 5) 4353 = true := by
  decide +kernel

private theorem catalogueValid5row_10 : catalogueRow 5 labels5 (insideExtensions 5) 16385 = true := by
  decide +kernel

private theorem catalogueValid5row_11 : catalogueRow 5 labels5 (insideExtensions 5) 20805 = true := by
  decide +kernel

private theorem catalogueValid5row_12 : catalogueRow 5 labels5 (insideExtensions 5) 65537 = true := by
  decide +kernel

private theorem catalogueValid5row_13 : catalogueRow 5 labels5 (insideExtensions 5) 81953 = true := by
  decide +kernel

private theorem catalogueValid5row_14 : catalogueRow 5 labels5 (insideExtensions 5) 328193 = true := by
  decide +kernel

private theorem catalogueValid5row_15 : catalogueRow 5 labels5 (insideExtensions 5) 526337 = true := by
  decide +kernel

private theorem catalogueValid5row_16 : catalogueRow 5 labels5 (insideExtensions 5) 1081345 = true := by
  decide +kernel

private theorem catalogueValid5row_17 : catalogueRow 5 labels5 (insideExtensions 5) 2097153 = true := by
  decide +kernel

private theorem catalogueValid5row_18 : catalogueRow 5 labels5 (insideExtensions 5) 2623585 = true := by
  decide +kernel

private theorem catalogueValid5row_19 : catalogueRow 5 labels5 (insideExtensions 5) 3194883 = true := by
  decide +kernel

private theorem catalogueValid5row_20 : catalogueRow 5 labels5 (insideExtensions 5) 4325505 = true := by
  decide +kernel

private theorem catalogueValid5row_21 : catalogueRow 5 labels5 (insideExtensions 5) 8388609 = true := by
  decide +kernel

private theorem catalogueValid5row_22 : catalogueRow 5 labels5 (insideExtensions 5) 8397825 = true := by
  decide +kernel

private theorem catalogueValid5row_23 : catalogueRow 5 labels5 (insideExtensions 5) 8454273 = true := by
  decide +kernel

private theorem catalogueValid5row_24 : catalogueRow 5 labels5 (insideExtensions 5) 8733345 = true := by
  decide +kernel

private theorem catalogueValid5row_25 : catalogueRow 5 labels5 (insideExtensions 5) 10066329 = true := by
  decide +kernel

private theorem catalogueValid5row_26 : catalogueRow 5 labels5 (insideExtensions 5) 10485765 = true := by
  decide +kernel

private theorem catalogueValid5row_27 : catalogueRow 5 labels5 (insideExtensions 5) 10560645 = true := by
  decide +kernel

private theorem catalogueValid5row_28 : catalogueRow 5 labels5 (insideExtensions 5) 12779715 = true := by
  decide +kernel

private theorem catalogueValid5row_29 : catalogueRow 5 labels5 (insideExtensions 5) 16777215 = true := by
  decide +kernel

private theorem catalogueValid5row_30 : catalogueRow 5 labels5 (insideExtensions 5) 16777217 = true := by
  decide +kernel

private theorem catalogueValid5row_31 : catalogueRow 5 labels5 (insideExtensions 5) 33554433 = true := by
  decide +kernel

private theorem catalogueValid5row_32 : catalogueRow 5 labels5 (insideExtensions 5) 50331651 = true := by
  decide +kernel

private theorem catalogueValid5row_33 : catalogueRow 5 labels5 (insideExtensions 5) 67108865 = true := by
  decide +kernel

private theorem catalogueValid5row_34 : catalogueRow 5 labels5 (insideExtensions 5) 83886085 = true := by
  decide +kernel

private theorem catalogueValid5row_35 : catalogueRow 5 labels5 (insideExtensions 5) 419430425 = true := by
  decide +kernel

private theorem catalogueValid5row_36 : catalogueRow 5 labels5 (insideExtensions 5) 536870913 = true := by
  decide +kernel

private theorem catalogueValid5row_37 : catalogueRow 5 labels5 (insideExtensions 5) 553648161 = true := by
  decide +kernel

private theorem catalogueValid5row_38 : catalogueRow 5 labels5 (insideExtensions 5) 637534233 = true := by
  decide +kernel

private theorem catalogueValid5row_39 : catalogueRow 5 labels5 (insideExtensions 5) 1056964671 = true := by
  decide +kernel

private theorem catalogueValid5row_40 : catalogueRow 5 labels5 (insideExtensions 5) 281476050452481 = true := by
  decide +kernel

private theorem catalogueValid5row_41 : catalogueRow 5 labels5 (insideExtensions 5) 844428151357443 = true := by
  decide +kernel

private theorem catalogueValid5row_42 : catalogueRow 5 labels5 (insideExtensions 5) 18014398509481985 = true := by
  decide +kernel

private theorem catalogueValid5row_43 : catalogueRow 5 labels5 (insideExtensions 5) 18295874576711745 = true := by
  decide +kernel

private theorem catalogueValid5row_44 : catalogueRow 5 labels5 (insideExtensions 5) 36028797018963969 = true := by
  decide +kernel

private theorem catalogueValid5row_45 : catalogueRow 5 labels5 (insideExtensions 5) 36310273102971009 = true := by
  decide +kernel

private theorem catalogueValid5row_46 : catalogueRow 5 labels5 (insideExtensions 5) 54043195528445955 = true := by
  decide +kernel

private theorem catalogueValid5row_47 : catalogueRow 5 labels5 (insideExtensions 5) 54887623730135235 = true := by
  decide +kernel

private theorem catalogueValid5row_48 : catalogueRow 5 labels5 (insideExtensions 5) 1152921504606846977 = true := by
  decide +kernel

private theorem catalogueValid5row_49 : catalogueRow 5 labels5 (insideExtensions 5) 1170935903116345345 = true := by
  decide +kernel

private theorem catalogueValid5row_50 : catalogueRow 5 labels5 (insideExtensions 5) 76110833702562463745 = true := by
  decide +kernel

private theorem catalogueValid5row_51 : catalogueRow 5 labels5 (insideExtensions 5) 147573952589676412929 = true := by
  decide +kernel

private theorem catalogueValid5row_52 : catalogueRow 5 labels5 (insideExtensions 5) 147591966988187992065 = true := by
  decide +kernel

private theorem catalogueValid5row_53 : catalogueRow 5 labels5 (insideExtensions 5) 148762902891303305217 = true := by
  decide +kernel

private theorem catalogueValid5row_54 : catalogueRow 5 labels5 (insideExtensions 5) 224873736593866801155 = true := by
  decide +kernel

private theorem catalogueValid5row_55 : catalogueRow 5 labels5 (insideExtensions 5) 4723519404378547027969 = true := by
  decide +kernel

private theorem catalogueValid5row_56 : catalogueRow 5 labels5 (insideExtensions 5) 18889465931753458761729 = true := by
  decide +kernel

private theorem catalogueValid5row_57 : catalogueRow 5 labels5 (insideExtensions 5) 94447329658767293808673 = true := by
  decide +kernel

private theorem catalogueValid5row_58 : catalogueRow 5 labels5 (insideExtensions 5) 302231526961251331604481 = true := by
  decide +kernel

private theorem catalogueValid5row_59 : catalogueRow 5 labels5 (insideExtensions 5) 1208925819614629174706177 = true := by
  decide +kernel

private theorem catalogueValid5row_60 : catalogueRow 5 labels5 (insideExtensions 5) 1227815285546382650261505 = true := by
  decide +kernel

private theorem catalogueValid5row_61 : catalogueRow 5 labels5 (insideExtensions 5) 1511157364590279015792645 = true := by
  decide +kernel

private theorem catalogueValid5row_62 : catalogueRow 5 labels5 (insideExtensions 5) 4835703278458516698824705 = true := by
  decide +kernel

private theorem catalogueValid5row_63 : catalogueRow 5 labels5 (insideExtensions 5) 4854592744390270694522881 = true := by
  decide +kernel

private theorem catalogueValid5row_64 : catalogueRow 5 labels5 (insideExtensions 5) 6044629098073145873530913 = true := by
  decide +kernel

private theorem catalogueValid5row_65 : catalogueRow 5 labels5 (insideExtensions 5) 6139076427731913721069601 = true := by
  decide +kernel

private theorem catalogueValid5row_66 : catalogueRow 5 labels5 (insideExtensions 5) 19342817725520085289795585 = true := by
  decide +kernel

private theorem catalogueValid5row_67 : catalogueRow 5 labels5 (insideExtensions 5) 77371252455336267181195265 = true := by
  decide +kernel

private theorem catalogueValid5row_68 : catalogueRow 5 labels5 (insideExtensions 5) 77371252456462235807514625 = true := by
  decide +kernel

private theorem catalogueValid5row_69 : catalogueRow 5 labels5 (insideExtensions 5) 77371253608257771855151105 = true := by
  decide +kernel

private theorem catalogueValid5row_70 : catalogueRow 5 labels5 (insideExtensions 5) 77375975992755044304830465 = true := by
  decide +kernel

private theorem catalogueValid5row_71 : catalogueRow 5 labels5 (insideExtensions 5) 77692374601432252695974145 = true := by
  decide +kernel

private theorem catalogueValid5row_72 : catalogueRow 5 labels5 (insideExtensions 5) 78580178274950896355901505 = true := by
  decide +kernel

private theorem catalogueValid5row_73 : catalogueRow 5 labels5 (insideExtensions 5) 78580179428998369656176705 = true := by
  decide +kernel

private theorem catalogueValid5row_74 : catalogueRow 5 labels5 (insideExtensions 5) 96714071333777857094615045 = true := by
  decide +kernel

private theorem catalogueValid5row_75 : catalogueRow 5 labels5 (insideExtensions 5) 98248840532190208186143045 = true := by
  decide +kernel

private theorem catalogueValid5row_76 : catalogueRow 5 labels5 (insideExtensions 5) 2476183490689342518543253505 = true := by
  decide +kernel

private theorem catalogueValid5row_77 : catalogueRow 5 labels5 (insideExtensions 5) 5262454092782480797496510465 = true := by
  decide +kernel

private theorem catalogueValid5row_78 : catalogueRow 5 labels5 (insideExtensions 5) 19807040628566084398385987585 = true := by
  decide +kernel

private theorem catalogueValid5row_79 : catalogueRow 5 labels5 (insideExtensions 5) 19807343007666998239402393601 = true := by
  decide +kernel

private theorem catalogueValid5row_80 : catalogueRow 5 labels5 (insideExtensions 5) 19808249554385699027562790913 = true := by
  decide +kernel

private theorem catalogueValid5row_81 : catalogueRow 5 labels5 (insideExtensions 5) 19889247584299879182266533889 = true := by
  decide +kernel

private theorem catalogueValid5row_82 : catalogueRow 5 labels5 (insideExtensions 5) 22284433192667008534298230789 = true := by
  decide +kernel

private theorem catalogueValid5row_83 : catalogueRow 5 labels5 (insideExtensions 5) 25151701677082359979764615265 = true := by
  decide +kernel

private theorem catalogueValid5row_84 : catalogueRow 5 labels5 (insideExtensions 5) 80466102571996461950742560769 = true := by
  decide +kernel

private theorem catalogueValid5row_85 : catalogueRow 5 labels5 (insideExtensions 5) 158456325176102627811124051969 = true := by
  decide +kernel

private theorem catalogueValid5row_86 : catalogueRow 5 labels5 (insideExtensions 5) 336719690685623435322317602817 = true := by
  decide +kernel

private theorem catalogueValid5row_87 : catalogueRow 5 labels5 (insideExtensions 5) 633825300114114735932723691521 = true := by
  decide +kernel

private theorem catalogueValid5row_88 : catalogueRow 5 labels5 (insideExtensions 5) 1267689286149604977008669884417 = true := by
  decide +kernel

private theorem catalogueValid5row_89 : catalogueRow 5 labels5 (insideExtensions 5) 3169126500570573679663618457605 = true := by
  decide +kernel

private theorem catalogueValid5row_90 : catalogueRow 5 labels5 (insideExtensions 5) 5070607236616340179691587502081 = true := by
  decide +kernel

private theorem catalogueValid5row_91 : catalogueRow 5 labels5 (insideExtensions 5) 10141204801826411672725929066497 = true := by
  decide +kernel

private theorem catalogueValid5row_92 : catalogueRow 5 labels5 (insideExtensions 5) 20282412021503309653205600698369 = true := by
  decide +kernel

private theorem catalogueValid5row_93 : catalogueRow 5 labels5 (insideExtensions 5) 40564819207303340847894502572033 = true := by
  decide +kernel

private theorem catalogueValid5row_94 : catalogueRow 5 labels5 (insideExtensions 5) 41198644507417455583827245137921 = true := by
  decide +kernel

private theorem catalogueValid5row_95 : catalogueRow 5 labels5 (insideExtensions 5) 50706024009129770535018941120545 = true := by
  decide +kernel

private theorem catalogueValid5row_96 : catalogueRow 5 labels5 (insideExtensions 5) 60847232437732470115729277976579 = true := by
  decide +kernel

private theorem catalogueValid5row_97 : catalogueRow 5 labels5 (insideExtensions 5) 81129648086013274641619421757441 = true := by
  decide +kernel

private theorem catalogueValid5row_98 : catalogueRow 5 labels5 (insideExtensions 5) 162259276829213363391578010288129 = true := by
  decide +kernel

private theorem catalogueValid5row_99 : catalogueRow 5 labels5 (insideExtensions 5) 162259277433676561429268749352961 = true := by
  decide +kernel

private theorem catalogueValid5row_100 : catalogueRow 5 labels5 (insideExtensions 5) 162259281664916677878891728076801 = true := by
  decide +kernel

private theorem catalogueValid5row_101 : catalogueRow 5 labels5 (insideExtensions 5) 162893102129327478127510809477121 = true := by
  decide +kernel

private theorem catalogueValid5row_102 : catalogueRow 5 labels5 (insideExtensions 5) 167329885274755559214695791460385 = true := by
  decide +kernel

private theorem catalogueValid5row_103 : catalogueRow 5 labels5 (insideExtensions 5) 192682898790477926166074589446169 = true := by
  decide +kernel

private theorem catalogueValid5row_104 : catalogueRow 5 labels5 (insideExtensions 5) 202824096036516704239472512860165 = true := by
  decide +kernel

private theorem catalogueValid5row_105 : catalogueRow 5 labels5 (insideExtensions 5) 202824101476683216764476969713669 = true := by
  decide +kernel

private theorem catalogueValid5row_106 : catalogueRow 5 labels5 (insideExtensions 5) 205993222537087277919136225689605 = true := by
  decide +kernel

private theorem catalogueValid5row_107 : catalogueRow 5 labels5 (insideExtensions 5) 243388929750929934506112640352259 = true := by
  decide +kernel

private theorem catalogueValid5row_108 : catalogueRow 5 labels5 (insideExtensions 5) 319447970298096603014684806742079 = true := by
  decide +kernel

private theorem catalogueValid5row_109 : catalogueRow 5 labels5 (insideExtensions 5) 324518553809551677677390266368001 = true := by
  decide +kernel

private theorem catalogueValid5row_110 : catalogueRow 5 labels5 (insideExtensions 5) 486777908010165070357825167884289 = true := by
  decide +kernel

private theorem catalogueValid5row_111 : catalogueRow 5 labels5 (insideExtensions 5) 649037107317443749376671283675137 = true := by
  decide +kernel

private theorem catalogueValid5row_112 : catalogueRow 5 labels5 (insideExtensions 5) 1318356781397715127458364045393985 = true := by
  decide +kernel

private theorem catalogueValid5row_113 : catalogueRow 5 labels5 (insideExtensions 5) 2596148429267413814265248164610049 = true := by
  decide +kernel

private theorem catalogueValid5row_114 : catalogueRow 5 labels5 (insideExtensions 5) 2596148429267413823281243512373249 = true := by
  decide +kernel

private theorem catalogueValid5row_115 : catalogueRow 5 labels5 (insideExtensions 5) 2596148429267561388217838377893889 = true := by
  decide +kernel

private theorem catalogueValid5row_116 : catalogueRow 5 labels5 (insideExtensions 5) 2596306885592589934907458337112065 = true := by
  decide +kernel

private theorem catalogueValid5row_117 : catalogueRow 5 labels5 (insideExtensions 5) 2597416123389267850622278182109185 = true := by
  decide +kernel

private theorem catalogueValid5row_118 : catalogueRow 5 labels5 (insideExtensions 5) 2606923459369501914907973081630721 = true := by
  decide +kernel

private theorem catalogueValid5row_119 : catalogueRow 5 labels5 (insideExtensions 5) 2616430918660169579254720946503809 = true := by
  decide +kernel

private theorem catalogueValid5row_120 : catalogueRow 5 labels5 (insideExtensions 5) 2636713248474717155113142667182145 = true := by
  decide +kernel

private theorem catalogueValid5row_121 : catalogueRow 5 labels5 (insideExtensions 5) 2636713248474864738081728228229185 = true := by
  decide +kernel

private theorem catalogueValid5row_122 : catalogueRow 5 labels5 (insideExtensions 5) 3245185536585005137594509141475361 = true := by
  decide +kernel

private theorem catalogueValid5row_123 : catalogueRow 5 labels5 (insideExtensions 5) 3296683842219277560838153654765665 = true := by
  decide +kernel

private theorem catalogueValid5row_124 : catalogueRow 5 labels5 (insideExtensions 5) 3955070108452610557522403068477635 = true := by
  decide +kernel

private theorem catalogueValid5row_125 : catalogueRow 5 labels5 (insideExtensions 5) 5192306762055141916076432588537857 = true := by
  decide +kernel

private theorem catalogueValid5row_126 : catalogueRow 5 labels5 (insideExtensions 5) 20779328638941173819282858665066497 = true := by
  decide +kernel

private theorem catalogueValid5row_127 : catalogueRow 5 labels5 (insideExtensions 5) 41538374868290426944451161926664193 = true := by
  decide +kernel

private theorem catalogueValid5row_128 : catalogueRow 5 labels5 (insideExtensions 5) 44134543104598469360829605563400193 = true := by
  decide +kernel

private theorem catalogueValid5row_129 : catalogueRow 5 labels5 (insideExtensions 5) 44215989684677357391329432468521473 = true := by
  decide +kernel

private theorem catalogueValid5row_130 : catalogueRow 5 labels5 (insideExtensions 5) 83076750355527261701434276577280001 = true := by
  decide +kernel

private theorem catalogueValid5row_131 : catalogueRow 5 labels5 (insideExtensions 5) 83239029439397104783831758117273729 = true := by
  decide +kernel

private theorem catalogueValid5row_132 : catalogueRow 5 labels5 (insideExtensions 5) 83888383459973791155079917479264385 = true := by
  decide +kernel

private theorem catalogueValid5row_133 : catalogueRow 5 labels5 (insideExtensions 5) 176578658009391442710884769696059649 = true := by
  decide +kernel

private theorem catalogueValid5row_134 : catalogueRow 5 labels5 (insideExtensions 5) 332307038560310225358120561875615745 = true := by
  decide +kernel

private theorem catalogueValid5row_135 : catalogueRow 5 labels5 (insideExtensions 5) 332793974925249882156317267823231489 = true := by
  decide +kernel

private theorem catalogueValid5row_136 : catalogueRow 5 labels5 (insideExtensions 5) 334909525286105128645962884200801281 = true := by
  decide +kernel

private theorem catalogueValid5row_137 : catalogueRow 5 labels5 (insideExtensions 5) 664613997892457936451903530140172289 = true := by
  decide +kernel

private theorem catalogueValid5row_138 : catalogueRow 5 labels5 (insideExtensions 5) 664613997892495715383784079487926273 = true := by
  decide +kernel

private theorem catalogueValid5row_139 : catalogueRow 5 labels5 (insideExtensions 5) 664614017699498565017987928559714305 = true := by
  decide +kernel

private theorem catalogueValid5row_140 : catalogueRow 5 labels5 (insideExtensions 5) 664614078435931760939730545628151809 = true := by
  decide +kernel

private theorem catalogueValid5row_141 : catalogueRow 5 labels5 (insideExtensions 5) 664614334613357547894953481668132865 = true := by
  decide +kernel

private theorem catalogueValid5row_142 : catalogueRow 5 labels5 (insideExtensions 5) 664624139097259764016497760676151297 = true := by
  decide +kernel

private theorem catalogueValid5row_143 : catalogueRow 5 labels5 (insideExtensions 5) 664634933936839071908308820343947265 = true := by
  decide +kernel

private theorem catalogueValid5row_144 : catalogueRow 5 labels5 (insideExtensions 5) 664654562711665239792751424642760705 = true := by
  decide +kernel

private theorem catalogueValid5row_145 : catalogueRow 5 labels5 (insideExtensions 5) 664654582518743647290716372410056705 = true := by
  decide +kernel

private theorem catalogueValid5row_146 : catalogueRow 5 labels5 (insideExtensions 5) 665344245191372996860726556751832065 = true := by
  decide +kernel

private theorem catalogueValid5row_147 : catalogueRow 5 labels5 (insideExtensions 5) 667372405598554563629560356315074817 = true := by
  decide +kernel

private theorem catalogueValid5row_148 : catalogueRow 5 labels5 (insideExtensions 5) 669806304659348929220391069171056769 = true := by
  decide +kernel

private theorem catalogueValid5row_149 : catalogueRow 5 labels5 (insideExtensions 5) 669811533737455467468188100082139265 = true := by
  decide +kernel

private theorem catalogueValid5row_150 : catalogueRow 5 labels5 (insideExtensions 5) 685433891350606414782970186424205345 = true := by
  decide +kernel

private theorem catalogueValid5row_151 : catalogueRow 5 labels5 (insideExtensions 5) 797536781625317965362656996396472729 = true := by
  decide +kernel

private theorem catalogueValid5row_152 : catalogueRow 5 labels5 (insideExtensions 5) 843951063607946006340445126011146565 = true := by
  decide +kernel

private theorem catalogueValid5row_153 : catalogueRow 5 labels5 (insideExtensions 5) 996921056259808790376108490418552835 = true := by
  decide +kernel

private theorem catalogueValid5row_154 : catalogueRow 5 labels5 (insideExtensions 5) 996982854230253362416123379161546755 = true := by
  decide +kernel

private theorem catalogueValid5row_155 : catalogueRow 5 labels5 (insideExtensions 5) 1329227995784915872903807060280344575 = true := by
  decide +kernel

theorem catalogueValid5 : catalogueProof 5 labels5 (insideExtensions 5) := by
  unfold catalogueProof
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  conv_lhs => arg 1; unfold labels5
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    catalogueValid5row_0,
    catalogueValid5row_1,
    catalogueValid5row_2,
    catalogueValid5row_3,
    catalogueValid5row_4,
    catalogueValid5row_5,
    catalogueValid5row_6,
    catalogueValid5row_7,
    catalogueValid5row_8,
    catalogueValid5row_9,
    catalogueValid5row_10,
    catalogueValid5row_11,
    catalogueValid5row_12,
    catalogueValid5row_13,
    catalogueValid5row_14,
    catalogueValid5row_15,
    catalogueValid5row_16,
    catalogueValid5row_17,
    catalogueValid5row_18,
    catalogueValid5row_19,
    catalogueValid5row_20,
    catalogueValid5row_21,
    catalogueValid5row_22,
    catalogueValid5row_23,
    catalogueValid5row_24,
    catalogueValid5row_25,
    catalogueValid5row_26,
    catalogueValid5row_27,
    catalogueValid5row_28,
    catalogueValid5row_29,
    catalogueValid5row_30,
    catalogueValid5row_31,
    catalogueValid5row_32,
    catalogueValid5row_33,
    catalogueValid5row_34,
    catalogueValid5row_35,
    catalogueValid5row_36,
    catalogueValid5row_37,
    catalogueValid5row_38,
    catalogueValid5row_39,
    catalogueValid5row_40,
    catalogueValid5row_41,
    catalogueValid5row_42,
    catalogueValid5row_43,
    catalogueValid5row_44,
    catalogueValid5row_45,
    catalogueValid5row_46,
    catalogueValid5row_47,
    catalogueValid5row_48,
    catalogueValid5row_49,
    catalogueValid5row_50,
    catalogueValid5row_51,
    catalogueValid5row_52,
    catalogueValid5row_53,
    catalogueValid5row_54,
    catalogueValid5row_55,
    catalogueValid5row_56,
    catalogueValid5row_57,
    catalogueValid5row_58,
    catalogueValid5row_59,
    catalogueValid5row_60,
    catalogueValid5row_61,
    catalogueValid5row_62,
    catalogueValid5row_63,
    catalogueValid5row_64,
    catalogueValid5row_65,
    catalogueValid5row_66,
    catalogueValid5row_67,
    catalogueValid5row_68,
    catalogueValid5row_69,
    catalogueValid5row_70,
    catalogueValid5row_71,
    catalogueValid5row_72,
    catalogueValid5row_73,
    catalogueValid5row_74,
    catalogueValid5row_75,
    catalogueValid5row_76,
    catalogueValid5row_77,
    catalogueValid5row_78,
    catalogueValid5row_79,
    catalogueValid5row_80,
    catalogueValid5row_81,
    catalogueValid5row_82,
    catalogueValid5row_83,
    catalogueValid5row_84,
    catalogueValid5row_85,
    catalogueValid5row_86,
    catalogueValid5row_87,
    catalogueValid5row_88,
    catalogueValid5row_89,
    catalogueValid5row_90,
    catalogueValid5row_91,
    catalogueValid5row_92,
    catalogueValid5row_93,
    catalogueValid5row_94,
    catalogueValid5row_95,
    catalogueValid5row_96,
    catalogueValid5row_97,
    catalogueValid5row_98,
    catalogueValid5row_99,
    catalogueValid5row_100,
    catalogueValid5row_101,
    catalogueValid5row_102,
    catalogueValid5row_103,
    catalogueValid5row_104,
    catalogueValid5row_105,
    catalogueValid5row_106,
    catalogueValid5row_107,
    catalogueValid5row_108,
    catalogueValid5row_109,
    catalogueValid5row_110,
    catalogueValid5row_111,
    catalogueValid5row_112,
    catalogueValid5row_113,
    catalogueValid5row_114,
    catalogueValid5row_115,
    catalogueValid5row_116,
    catalogueValid5row_117,
    catalogueValid5row_118,
    catalogueValid5row_119,
    catalogueValid5row_120,
    catalogueValid5row_121,
    catalogueValid5row_122,
    catalogueValid5row_123,
    catalogueValid5row_124,
    catalogueValid5row_125,
    catalogueValid5row_126,
    catalogueValid5row_127,
    catalogueValid5row_128,
    catalogueValid5row_129,
    catalogueValid5row_130,
    catalogueValid5row_131,
    catalogueValid5row_132,
    catalogueValid5row_133,
    catalogueValid5row_134,
    catalogueValid5row_135,
    catalogueValid5row_136,
    catalogueValid5row_137,
    catalogueValid5row_138,
    catalogueValid5row_139,
    catalogueValid5row_140,
    catalogueValid5row_141,
    catalogueValid5row_142,
    catalogueValid5row_143,
    catalogueValid5row_144,
    catalogueValid5row_145,
    catalogueValid5row_146,
    catalogueValid5row_147,
    catalogueValid5row_148,
    catalogueValid5row_149,
    catalogueValid5row_150,
    catalogueValid5row_151,
    catalogueValid5row_152,
    catalogueValid5row_153,
    catalogueValid5row_154,
    catalogueValid5row_155]

theorem labelledCount5 :
    Nat.card (Subgroup (Perm (Fin 5))) = 156 ∧
    Nat.card (Σ H : Subgroup (Perm (Fin 5)), ConjClasses H) = 617 := by
  rw [catalogue_card actionValid5 catalogueValid5,catalogue_classes actionValid5 catalogueValid5]
  decide +kernel

end QuantumImmanantPetz
