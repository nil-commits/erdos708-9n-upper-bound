import Erdos708.H883.Split.NumericDefs

open Finset BigOperators

namespace Erdos708H883Split.NumericL16
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private def es_8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16]
private def eso_8 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16]
private def frows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def orows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_8 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1]]
private def epNum_8 : List ℕ := [84253228740, 110204645179, 154491131860, 198885135270, 243279138680, 287673142090, 332067145500, 376461148900]
private def ratTable_8 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000], [1493333334, 1344000000, 1221818182, 1120000000, 1033846154, 960000000, 896000000, 840000000], [640000000, 604444445, 572631579, 544000000, 518095239, 494545455, 473043479, 453333334], [332800000, 320000000, 308148149, 297142858, 286896552, 277333334, 268387097, 260000000], [174545455, 169411765, 164571429, 160000000, 155675676, 151578948, 147692308, 144000000], [78048781, 76190477, 74418605, 72727273, 71111112, 69565218, 68085107, 66666667], [13061225, 12800000, 12549020, 12307693, 12075472, 11851852, 11636364, 11428572]]

private lemma es_nd_8 : es_8.Nodup := by decide
private lemma eso_nd_8 : eso_8.Nodup := by decide
private lemma es_eq_8 : es_8.toFinset = exponentsFast8 8 16 := by decide
private lemma eso_eq_8 : eso_8.toFinset = (exponentsFast8 8 16).erase 8 := by decide
private lemma f0_8 : frows_8[0]?.getD [] = mulRowBase (16 + 8) := by decide
private lemma fs_8 : ∀ n ∈ range 3, frows_8[n + 1]?.getD [] = mulRowStepFast es_8 (frows_8[n]?.getD []) := by decide
private lemma o0_8 : orows_8[0]?.getD [] = mulRowBase (16 + 8) := by decide
private lemma os_8 : ∀ n ∈ range 3, orows_8[n + 1]?.getD [] = mulRowStepFast eso_8 (orows_8[n]?.getD []) := by decide
private lemma flen_8 : ∀ n ∈ range 3, (frows_8[n]?.getD []).length = 16 + 8 + 1 := by decide
private lemma olen_8 : ∀ n ∈ range 3, (orows_8[n]?.getD []).length = 16 + 8 + 1 := by decide
private lemma ceq_8 : counts_8 = (List.range (3 + 1)).map (fun k => countsFromMulRows 8 16 k frows_8 orows_8) := by decide

private lemma eps_bound_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((8 : ℝ) / 16)) ≤ ((epNum_8[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((8 : ℝ) / 16)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (1 : ℝ) / 16) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_8[1 - 1]?.getD 0 = 84253228740 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((8 : ℝ) / 16)) 8 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (2 : ℝ) / 16) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 9 hv, show Nat.descFactorial 9 8 = 362880 by decide,
      show epNum_8[2 - 1]?.getD 0 = 110204645179 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (3 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[3 - 1]?.getD 0 = 154491131860 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (4 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[4 - 1]?.getD 0 = 198885135270 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (5 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[5 - 1]?.getD 0 = 243279138680 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (6 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[6 - 1]?.getD 0 = 287673142090 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (7 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[7 - 1]?.getD 0 = 332067145500 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((8 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((8 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 16) (1 + (8 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_8[8 - 1]?.getD 0 = 376461148900 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_8 : ∀ r : ℕ, r ∈ range ((K40 8 16 * 16) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 16 * 16 - 40 * r * 8) * 1000000000 ≤ ((ratTable_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 16 * (d + r * 8)) := by decide
private lemma val_bound_8 : ∀ N : ℕ, N ∈ range (dpNmax8 8 16 + 1) → 10800 * dpTermNat 8 16 N epNum_8 counts_8 ratTable_8 * 1000000000 ≤ 24810496 * 6013 * 1000000000000000 * 1000000000 := by decide
lemma bound_8 (N : ℕ) :
    lamScale 8 16 * scaleSumK8 8 16 N (fun d => min (epsilon8 ((8 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((8 : ℝ) / 16))) ≤ (24810496 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 16 ≤ (10800 : ℝ) / (6013 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 8) / 8), ∀ d ∈ Icc 1 8,
      (counts_8[k]?.getD [])[d - 1]?.getD 0 = E8_count 8 16 k d := by
    have hc' := countsFromMulRows_correct 8 16 3 es_8 eso_8 es_nd_8 es_eq_8 eso_nd_8 eso_eq_8 frows_8 orows_8 f0_8 fs_8 o0_8 os_8 flen_8 olen_8
    rw [ceq_8]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 8 16 1000000000000000 1000000000 24810496 1000000000 10800 6013 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_8 ratTable_8 epNum_8 hc eps_bound_8 rat_bound_8 val_bound_8 N

private def es_9 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16]
private def eso_9 : List ℕ := [10, 11, 12, 13, 14, 15, 16]
private def frows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8]]
private def orows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6]]
private def counts_9 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 2, 2, 2, 2, 2, 2]]
private def epNum_9 : List ℕ := [20399425491, 22345935557, 30482347633, 39241642929, 48000938226, 56760233523, 65519528819, 74278824116, 83038119412]
private def ratTable_9 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778], [1281415930, 1164923573, 1067846608, 985704561, 915297093, 854277287, 800884956, 753774077, 711897739], [506753610, 481415930, 458491362, 437650845, 418622548, 401179942, 385132744, 370319946, 356604393], [230088496, 222154410, 214749263, 207821867, 201327434, 195226603, 189484644, 184070797, 178957719], [88017221, 85700979, 83503518, 81415930, 79430175, 77538981, 75735749, 74014482, 72369715], [1539054, 1506308, 1474927, 1444826, 1415930, 1388166, 1361471, 1335783, 1311046]]

private lemma es_nd_9 : es_9.Nodup := by decide
private lemma eso_nd_9 : eso_9.Nodup := by decide
private lemma es_eq_9 : es_9.toFinset = exponentsFast8 9 16 := by decide
private lemma eso_eq_9 : eso_9.toFinset = (exponentsFast8 9 16).erase 9 := by decide
private lemma f0_9 : frows_9[0]?.getD [] = mulRowBase (16 + 9) := by decide
private lemma fs_9 : ∀ n ∈ range 2, frows_9[n + 1]?.getD [] = mulRowStepFast es_9 (frows_9[n]?.getD []) := by decide
private lemma o0_9 : orows_9[0]?.getD [] = mulRowBase (16 + 9) := by decide
private lemma os_9 : ∀ n ∈ range 2, orows_9[n + 1]?.getD [] = mulRowStepFast eso_9 (orows_9[n]?.getD []) := by decide
private lemma flen_9 : ∀ n ∈ range 2, (frows_9[n]?.getD []).length = 16 + 9 + 1 := by decide
private lemma olen_9 : ∀ n ∈ range 2, (orows_9[n]?.getD []).length = 16 + 9 + 1 := by decide
private lemma ceq_9 : counts_9 = (List.range (2 + 1)).map (fun k => countsFromMulRows 9 16 k frows_9 orows_9) := by decide

private lemma eps_bound_9 : ∀ d : ℕ, d ∈ Icc 1 9 → min (epsilon8 ((9 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((9 : ℝ) / 16)) ≤ ((epNum_9[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (1 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_9[1 - 1]?.getD 0 = 20399425491 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (2 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_9[2 - 1]?.getD 0 = 22345935557 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (3 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[3 - 1]?.getD 0 = 30482347633 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (4 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[4 - 1]?.getD 0 = 39241642929 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (5 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[5 - 1]?.getD 0 = 48000938226 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (6 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[6 - 1]?.getD 0 = 56760233523 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (7 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[7 - 1]?.getD 0 = 65519528819 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (8 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[8 - 1]?.getD 0 = 74278824116 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((9 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((9 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 16) (1 + (9 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_9[9 - 1]?.getD 0 = 83038119412 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_9 : ∀ r : ℕ, r ∈ range ((K40 9 16 * 16) / (40 * 9) + 1) → ∀ d : ℕ, d ∈ Icc 1 9 → (K40 9 16 * 16 - 40 * r * 9) * 1000000000 ≤ ((ratTable_9[r]?.getD [])[d - 1]?.getD 0) * (K40 9 16 * (d + r * 9)) := by decide
private lemma val_bound_9 : ∀ N : ℕ, N ∈ range (dpNmax8 9 16 + 1) → 1808 * dpTermNat 9 16 N epNum_9 counts_9 ratTable_9 * 1000000000 ≤ 45047606 * 931 * 100000000000000 * 1000000000 := by decide
lemma bound_9 (N : ℕ) :
    lamScale 9 16 * scaleSumK8 9 16 N (fun d => min (epsilon8 ((9 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((9 : ℝ) / 16))) ≤ (45047606 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 9 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 9 16 ≤ (1808 : ℝ) / (931 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 9) / 9), ∀ d ∈ Icc 1 9,
      (counts_9[k]?.getD [])[d - 1]?.getD 0 = E8_count 9 16 k d := by
    have hc' := countsFromMulRows_correct 9 16 2 es_9 eso_9 es_nd_9 es_eq_9 eso_nd_9 eso_eq_9 frows_9 orows_9 f0_9 fs_9 o0_9 os_9 flen_9 olen_9
    rw [ceq_9]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 9 16 100000000000000 1000000000 45047606 1000000000 1808 931 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_9 ratTable_9 epNum_9 hc eps_bound_9 rat_bound_9 val_bound_9 N

private def es_10 : List ℕ := [10, 11, 12, 13, 14, 15, 16]
private def eso_10 : List ℕ := [11, 12, 13, 14, 15, 16]
private def frows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7]]
private def orows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5]]
private def counts_10 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 2, 2, 2, 2, 2]]
private def epNum_10 : List ℕ := [39716875097, 43906418884, 49604198433, 65293120258, 72826941826, 93754223960, 114681506100, 135608788230, 156536070370, 177463352500]
private def ratTable_10 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000], [1163636364, 1066666667, 984615385, 914285715, 853333334, 800000000, 752941177, 711111112, 673684211, 640000000], [457142858, 436363637, 417391305, 400000000, 384000000, 369230770, 355555556, 342857143, 331034483, 320000000], [206451613, 200000000, 193939394, 188235295, 182857143, 177777778, 172972973, 168421053, 164102565, 160000000], [78048781, 76190477, 74418605, 72727273, 71111112, 69565218, 68085107, 66666667, 65306123, 64000000], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_10 : es_10.Nodup := by decide
private lemma eso_nd_10 : eso_10.Nodup := by decide
private lemma es_eq_10 : es_10.toFinset = exponentsFast8 10 16 := by decide
private lemma eso_eq_10 : eso_10.toFinset = (exponentsFast8 10 16).erase 10 := by decide
private lemma f0_10 : frows_10[0]?.getD [] = mulRowBase (16 + 10) := by decide
private lemma fs_10 : ∀ n ∈ range 2, frows_10[n + 1]?.getD [] = mulRowStepFast es_10 (frows_10[n]?.getD []) := by decide
private lemma o0_10 : orows_10[0]?.getD [] = mulRowBase (16 + 10) := by decide
private lemma os_10 : ∀ n ∈ range 2, orows_10[n + 1]?.getD [] = mulRowStepFast eso_10 (orows_10[n]?.getD []) := by decide
private lemma flen_10 : ∀ n ∈ range 2, (frows_10[n]?.getD []).length = 16 + 10 + 1 := by decide
private lemma olen_10 : ∀ n ∈ range 2, (orows_10[n]?.getD []).length = 16 + 10 + 1 := by decide
private lemma ceq_10 : counts_10 = (List.range (2 + 1)).map (fun k => countsFromMulRows 10 16 k frows_10 orows_10) := by decide

private lemma eps_bound_10 : ∀ d : ℕ, d ∈ Icc 1 10 → min (epsilon8 ((10 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((10 : ℝ) / 16)) ≤ ((epNum_10[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 7 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((10 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (1 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_10[1 - 1]?.getD 0 = 39716875097 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((10 : ℝ) / 16)) 7 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (2 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 8 hv, show Nat.descFactorial 8 7 = 40320 by decide,
      show epNum_10[2 - 1]?.getD 0 = 43906418884 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((10 : ℝ) / 16)) 7 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (3 : ℝ) / 16) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 7 hv, show Nat.descFactorial 7 7 = 5040 by decide,
      show epNum_10[3 - 1]?.getD 0 = 49604198433 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 8 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (4 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 8 hv, show Nat.descFactorial 8 6 = 20160 by decide,
      show epNum_10[4 - 1]?.getD 0 = 65293120258 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (5 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[5 - 1]?.getD 0 = 72826941826 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (6 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[6 - 1]?.getD 0 = 93754223960 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (7 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[7 - 1]?.getD 0 = 114681506100 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (8 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[8 - 1]?.getD 0 = 135608788230 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (9 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[9 - 1]?.getD 0 = 156536070370 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((10 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((10 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 16) (1 + (10 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_10[10 - 1]?.getD 0 = 177463352500 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_10 : ∀ r : ℕ, r ∈ range ((K40 10 16 * 16) / (40 * 10) + 1) → ∀ d : ℕ, d ∈ Icc 1 10 → (K40 10 16 * 16 - 40 * r * 10) * 1000000000 ≤ ((ratTable_10[r]?.getD [])[d - 1]?.getD 0) * (K40 10 16 * (d + r * 10)) := by decide
private lemma val_bound_10 : ∀ N : ℕ, N ∈ range (dpNmax8 10 16 + 1) → 2160 * dpTermNat 10 16 N epNum_10 counts_10 ratTable_10 * 1000000000 ≤ 62734261 * 1177 * 100000000000000 * 1000000000 := by decide
lemma bound_10 (N : ℕ) :
    lamScale 10 16 * scaleSumK8 10 16 N (fun d => min (epsilon8 ((10 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((10 : ℝ) / 16))) ≤ (62734261 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 10 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 10 16 ≤ (2160 : ℝ) / (1177 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 10) / 10), ∀ d ∈ Icc 1 10,
      (counts_10[k]?.getD [])[d - 1]?.getD 0 = E8_count 10 16 k d := by
    have hc' := countsFromMulRows_correct 10 16 2 es_10 eso_10 es_nd_10 es_eq_10 eso_nd_10 eso_eq_10 frows_10 orows_10 f0_10 fs_10 o0_10 os_10 flen_10 olen_10
    rw [ceq_10]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 10 16 100000000000000 1000000000 62734261 1000000000 2160 1177 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_10 ratTable_10 epNum_10 hc eps_bound_10 rat_bound_10 val_bound_10 N

private def es_11 : List ℕ := [11, 12, 13, 14, 15, 16]
private def eso_11 : List ℕ := [12, 13, 14, 15, 16]
private def frows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6]]
private def orows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4]]
private def counts_11 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2]]
private def epNum_11 : List ℕ := [76547625641, 88360530832, 100173436024, 111986341215, 123799246410, 135612151600, 147425056790, 205072034130, 234965483890, 254437761560, 311231904760]
private def ratTable_11 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000, 1454545455], [1067632851, 985507247, 915113872, 854106281, 800724638, 753623189, 711755234, 674294432, 640579711, 610075915, 582345192], [418399496, 400966184, 384927537, 370122631, 356414386, 343685301, 331834083, 320772947, 310425433, 300724638, 291611770], [189258313, 183850932, 178743962, 173913044, 169336385, 164994426, 160869566, 156945918, 153209110, 149646108, 146245060], [72141707, 70573409, 69071848, 67632851, 66252588, 64927537, 63654448, 62430324, 61252393, 60118090, 59025033], [1035197, 1017036, 999501, 982560, 966184, 950345, 935017, 920175, 905798, 891862, 878349]]

private lemma es_nd_11 : es_11.Nodup := by decide
private lemma eso_nd_11 : eso_11.Nodup := by decide
private lemma es_eq_11 : es_11.toFinset = exponentsFast8 11 16 := by decide
private lemma eso_eq_11 : eso_11.toFinset = (exponentsFast8 11 16).erase 11 := by decide
private lemma f0_11 : frows_11[0]?.getD [] = mulRowBase (16 + 11) := by decide
private lemma fs_11 : ∀ n ∈ range 2, frows_11[n + 1]?.getD [] = mulRowStepFast es_11 (frows_11[n]?.getD []) := by decide
private lemma o0_11 : orows_11[0]?.getD [] = mulRowBase (16 + 11) := by decide
private lemma os_11 : ∀ n ∈ range 2, orows_11[n + 1]?.getD [] = mulRowStepFast eso_11 (orows_11[n]?.getD []) := by decide
private lemma flen_11 : ∀ n ∈ range 2, (frows_11[n]?.getD []).length = 16 + 11 + 1 := by decide
private lemma olen_11 : ∀ n ∈ range 2, (orows_11[n]?.getD []).length = 16 + 11 + 1 := by decide
private lemma ceq_11 : counts_11 = (List.range (2 + 1)).map (fun k => countsFromMulRows 11 16 k frows_11 orows_11) := by decide

private lemma eps_bound_11 : ∀ d : ℕ, d ∈ Icc 1 11 → min (epsilon8 ((11 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((11 : ℝ) / 16)) ≤ ((epNum_11[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (1 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[1 - 1]?.getD 0 = 76547625641 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (2 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[2 - 1]?.getD 0 = 88360530832 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (3 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[3 - 1]?.getD 0 = 100173436024 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (4 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[4 - 1]?.getD 0 = 111986341215 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (5 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[5 - 1]?.getD 0 = 123799246410 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (6 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[6 - 1]?.getD 0 = 135612151600 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (7 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_11[7 - 1]?.getD 0 = 147425056790 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((11 : ℝ) / 16)) 6 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (8 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 6 hv, show Nat.descFactorial 6 6 = 720 by decide,
      show epNum_11[8 - 1]?.getD 0 = 205072034130 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((11 : ℝ) / 16)) 5 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (9 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 7 hv, show Nat.descFactorial 7 5 = 2520 by decide,
      show epNum_11[9 - 1]?.getD 0 = 234965483890 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((11 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (10 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_11[10 - 1]?.getD 0 = 254437761560 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 16)) / ((11 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 16)) / ((11 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 16) (1 + (11 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_11[11 - 1]?.getD 0 = 311231904760 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_11 : ∀ r : ℕ, r ∈ range ((K40 11 16 * 16) / (40 * 11) + 1) → ∀ d : ℕ, d ∈ Icc 1 11 → (K40 11 16 * 16 - 40 * r * 11) * 1000000000 ≤ ((ratTable_11[r]?.getD [])[d - 1]?.getD 0) * (K40 11 16 * (d + r * 11)) := by decide
private lemma val_bound_11 : ∀ N : ℕ, N ∈ range (dpNmax8 11 16 + 1) → 59616 * dpTermNat 11 16 N epNum_11 counts_11 ratTable_11 * 1000000000 ≤ 81962035 * 34097 * 100000000000000 * 1000000000 := by decide
lemma bound_11 (N : ℕ) :
    lamScale 11 16 * scaleSumK8 11 16 N (fun d => min (epsilon8 ((11 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((11 : ℝ) / 16))) ≤ (81962035 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 11 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 11 16 ≤ (59616 : ℝ) / (34097 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 11) / 11), ∀ d ∈ Icc 1 11,
      (counts_11[k]?.getD [])[d - 1]?.getD 0 = E8_count 11 16 k d := by
    have hc' := countsFromMulRows_correct 11 16 2 es_11 eso_11 es_nd_11 es_eq_11 eso_nd_11 eso_eq_11 frows_11 orows_11 f0_11 fs_11 o0_11 os_11 flen_11 olen_11
    rw [ceq_11]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 11 16 100000000000000 1000000000 81962035 1000000000 59616 34097 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_11 ratTable_11 epNum_11 hc eps_bound_11 rat_bound_11 val_bound_11 N

private def es_12 : List ℕ := [12, 13, 14, 15, 16]
private def eso_12 : List ℕ := [13, 14, 15, 16]
private def frows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5]]
private def orows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]]
private def counts_12 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2]]
private def epNum_12 : List ℕ := [94474639906, 121667637149, 162578704930, 173081205250, 201437956110, 238196707220, 274955458330, 311714209450, 348472960560, 385231711670, 421990462790, 458749213900]
private def ratTable_12 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000, 1454545455, 1333333334], [984615385, 914285715, 853333334, 800000000, 752941177, 711111112, 673684211, 640000000, 609523810, 581818182, 556521740, 533333334], [384000000, 369230770, 355555556, 342857143, 331034483, 320000000, 309677420, 300000000, 290909091, 282352942, 274285715, 266666667], [172972973, 168421053, 164102565, 160000000, 156097561, 152380953, 148837210, 145454546, 142222223, 139130435, 136170213, 133333334], [65306123, 64000000, 62745099, 61538462, 60377359, 59259260, 58181819, 57142858, 56140351, 55172414, 54237289, 53333334], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_12 : es_12.Nodup := by decide
private lemma eso_nd_12 : eso_12.Nodup := by decide
private lemma es_eq_12 : es_12.toFinset = exponentsFast8 12 16 := by decide
private lemma eso_eq_12 : eso_12.toFinset = (exponentsFast8 12 16).erase 12 := by decide
private lemma f0_12 : frows_12[0]?.getD [] = mulRowBase (16 + 12) := by decide
private lemma fs_12 : ∀ n ∈ range 2, frows_12[n + 1]?.getD [] = mulRowStepFast es_12 (frows_12[n]?.getD []) := by decide
private lemma o0_12 : orows_12[0]?.getD [] = mulRowBase (16 + 12) := by decide
private lemma os_12 : ∀ n ∈ range 2, orows_12[n + 1]?.getD [] = mulRowStepFast eso_12 (orows_12[n]?.getD []) := by decide
private lemma flen_12 : ∀ n ∈ range 2, (frows_12[n]?.getD []).length = 16 + 12 + 1 := by decide
private lemma olen_12 : ∀ n ∈ range 2, (orows_12[n]?.getD []).length = 16 + 12 + 1 := by decide
private lemma ceq_12 : counts_12 = (List.range (2 + 1)).map (fun k => countsFromMulRows 12 16 k frows_12 orows_12) := by decide

private lemma eps_bound_12 : ∀ d : ℕ, d ∈ Icc 1 12 → min (epsilon8 ((12 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((12 : ℝ) / 16)) ≤ ((epNum_12[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((12 : ℝ) / 16)) 6 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (1 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 7 hv, show Nat.descFactorial 7 6 = 5040 by decide,
      show epNum_12[1 - 1]?.getD 0 = 94474639906 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((12 : ℝ) / 16)) 6 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (2 : ℝ) / 16) 6 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 6 6 hv, show Nat.descFactorial 6 6 = 720 by decide,
      show epNum_12[2 - 1]?.getD 0 = 121667637149 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (3 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 7 hv, show Nat.descFactorial 7 5 = 2520 by decide,
      show epNum_12[3 - 1]?.getD 0 = 162578704930 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 7 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (4 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 7 hv, show Nat.descFactorial 7 5 = 2520 by decide,
      show epNum_12[4 - 1]?.getD 0 = 173081205250 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (5 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[5 - 1]?.getD 0 = 201437956110 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (6 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[6 - 1]?.getD 0 = 238196707220 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (7 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[7 - 1]?.getD 0 = 274955458330 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (8 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[8 - 1]?.getD 0 = 311714209450 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (9 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[9 - 1]?.getD 0 = 348472960560 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (10 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[10 - 1]?.getD 0 = 385231711670 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (11 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[11 - 1]?.getD 0 = 421990462790 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 16)) / ((12 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 16)) / ((12 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 16) (1 + (12 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_12[12 - 1]?.getD 0 = 458749213900 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_12 : ∀ r : ℕ, r ∈ range ((K40 12 16 * 16) / (40 * 12) + 1) → ∀ d : ℕ, d ∈ Icc 1 12 → (K40 12 16 * 16 - 40 * r * 12) * 1000000000 ≤ ((ratTable_12[r]?.getD [])[d - 1]?.getD 0) * (K40 12 16 * (d + r * 12)) := by decide
private lemma val_bound_12 : ∀ N : ℕ, N ∈ range (dpNmax8 12 16 + 1) → 1440 * dpTermNat 12 16 N epNum_12 counts_12 ratTable_12 * 1000000000 ≤ 102889845 * 853 * 100000000000000 * 1000000000 := by decide
lemma bound_12 (N : ℕ) :
    lamScale 12 16 * scaleSumK8 12 16 N (fun d => min (epsilon8 ((12 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((12 : ℝ) / 16))) ≤ (102889845 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 12 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 12 16 ≤ (1440 : ℝ) / (853 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 12) / 12), ∀ d ∈ Icc 1 12,
      (counts_12[k]?.getD [])[d - 1]?.getD 0 = E8_count 12 16 k d := by
    have hc' := countsFromMulRows_correct 12 16 2 es_12 eso_12 es_nd_12 es_eq_12 eso_nd_12 eso_eq_12 frows_12 orows_12 f0_12 fs_12 o0_12 os_12 flen_12 olen_12
    rw [ceq_12]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 12 16 100000000000000 1000000000 102889845 1000000000 1440 853 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_12 ratTable_12 epNum_12 hc eps_bound_12 rat_bound_12 val_bound_12 N

private def es_13 : List ℕ := [13, 14, 15, 16]
private def eso_13 : List ℕ := [14, 15, 16]
private def frows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4]]
private def orows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]]
private def counts_13 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2]]
private def epNum_13 : List ℕ := [18426880283, 20890366952, 23353853620, 25817340289, 28280826958, 30744313627, 33207800295, 35671286964, 38134773633, 51437601644, 66218521657, 73906330512, 77905590822]
private def ratTable_13 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000, 1454545455, 1333333334, 1230769231], [913580247, 852674898, 799382717, 752360204, 710562415, 673164393, 639506173, 609053498, 581369249, 556092325, 532921811, 511604939, 491927826], [354823960, 342151676, 330353342, 319341564, 309040224, 299382717, 290310513, 281771969, 273721341, 266117970, 258925593, 252111761, 245647357], [159259260, 155374888, 151675486, 148148149, 144781145, 141563787, 138486313, 135539796, 132716050, 130007559, 127407408, 124909223, 122507123], [59631960, 58527664, 57463525, 56437390, 55447261, 54491273, 53567692, 52674898, 51811375, 50975707, 50166569, 49382717, 48622982]]

private lemma es_nd_13 : es_13.Nodup := by decide
private lemma eso_nd_13 : eso_13.Nodup := by decide
private lemma es_eq_13 : es_13.toFinset = exponentsFast8 13 16 := by decide
private lemma eso_eq_13 : eso_13.toFinset = (exponentsFast8 13 16).erase 13 := by decide
private lemma f0_13 : frows_13[0]?.getD [] = mulRowBase (16 + 13) := by decide
private lemma fs_13 : ∀ n ∈ range 2, frows_13[n + 1]?.getD [] = mulRowStepFast es_13 (frows_13[n]?.getD []) := by decide
private lemma o0_13 : orows_13[0]?.getD [] = mulRowBase (16 + 13) := by decide
private lemma os_13 : ∀ n ∈ range 2, orows_13[n + 1]?.getD [] = mulRowStepFast eso_13 (orows_13[n]?.getD []) := by decide
private lemma flen_13 : ∀ n ∈ range 2, (frows_13[n]?.getD []).length = 16 + 13 + 1 := by decide
private lemma olen_13 : ∀ n ∈ range 2, (orows_13[n]?.getD []).length = 16 + 13 + 1 := by decide
private lemma ceq_13 : counts_13 = (List.range (2 + 1)).map (fun k => countsFromMulRows 13 16 k frows_13 orows_13) := by decide

private lemma eps_bound_13 : ∀ d : ℕ, d ∈ Icc 1 13 → min (epsilon8 ((13 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((13 : ℝ) / 16)) ≤ ((epNum_13[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (1 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[1 - 1]?.getD 0 = 18426880283 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (2 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[2 - 1]?.getD 0 = 20890366952 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (3 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[3 - 1]?.getD 0 = 23353853620 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (4 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[4 - 1]?.getD 0 = 25817340289 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (5 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[5 - 1]?.getD 0 = 28280826958 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (6 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[6 - 1]?.getD 0 = 30744313627 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (7 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[7 - 1]?.getD 0 = 33207800295 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (8 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[8 - 1]?.getD 0 = 35671286964 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (9 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_13[9 - 1]?.getD 0 = 38134773633 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (10 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_13[10 - 1]?.getD 0 = 51437601644 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 16)) / ((13 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (11 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_13[11 - 1]?.getD 0 = 66218521657 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 16)) / ((13 : ℝ) / 16)) 4 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (12 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 6 hv, show Nat.descFactorial 6 4 = 360 by decide,
      show epNum_13[12 - 1]?.getD 0 = 73906330512 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 16)) / ((13 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 16)) / ((13 : ℝ) / 16)) 4 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 16) (1 + (13 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 6 hv, show Nat.descFactorial 6 4 = 360 by decide,
      show epNum_13[13 - 1]?.getD 0 = 77905590822 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_13 : ∀ r : ℕ, r ∈ range ((K40 13 16 * 16) / (40 * 13) + 1) → ∀ d : ℕ, d ∈ Icc 1 13 → (K40 13 16 * 16 - 40 * r * 13) * 1000000000 ≤ ((ratTable_13[r]?.getD [])[d - 1]?.getD 0) * (K40 13 16 * (d + r * 13)) := by decide
private lemma val_bound_13 : ∀ N : ℕ, N ∈ range (dpNmax8 13 16 + 1) → 69984 * dpTermNat 13 16 N epNum_13 counts_13 ratTable_13 * 1000000000 ≤ 123714972 * 42673 * 10000000000000 * 1000000000 := by decide
lemma bound_13 (N : ℕ) :
    lamScale 13 16 * scaleSumK8 13 16 N (fun d => min (epsilon8 ((13 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((13 : ℝ) / 16))) ≤ (123714972 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 13 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 13 16 ≤ (69984 : ℝ) / (42673 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 13) / 13), ∀ d ∈ Icc 1 13,
      (counts_13[k]?.getD [])[d - 1]?.getD 0 = E8_count 13 16 k d := by
    have hc' := countsFromMulRows_correct 13 16 2 es_13 eso_13 es_nd_13 es_eq_13 eso_nd_13 eso_eq_13 frows_13 orows_13 f0_13 fs_13 o0_13 os_13 flen_13 olen_13
    rw [ceq_13]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 13 16 10000000000000 1000000000 123714972 1000000000 69984 42673 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_13 ratTable_13 epNum_13 hc eps_bound_13 rat_bound_13 val_bound_13 N

private def es_14 : List ℕ := [14, 15, 16]
private def eso_14 : List ℕ := [15, 16]
private def frows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]]
private def orows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def counts_14 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2]]
private def epNum_14 : List ℕ := [22925387850, 24626084278, 26326780706, 28027477134, 35510541418, 45714719986, 55918898554, 60893493678, 66721191315, 75641136678, 84561082041, 93481027410, 102400972767, 111320918130]
private def ratTable_14 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000, 1454545455, 1333333334, 1230769231, 1142857143], [853333334, 800000000, 752941177, 711111112, 673684211, 640000000, 609523810, 581818182, 556521740, 533333334, 512000000, 492307693, 474074075, 457142858], [331034483, 320000000, 309677420, 300000000, 290909091, 282352942, 274285715, 266666667, 259459460, 252631579, 246153847, 240000000, 234146342, 228571429], [148837210, 145454546, 142222223, 139130435, 136170213, 133333334, 130612245, 128000000, 125490197, 123076924, 120754717, 118518519, 116363637, 114285715], [56140351, 55172414, 54237289, 53333334, 52459017, 51612904, 50793651, 50000000, 49230770, 48484849, 47761195, 47058824, 46376812, 45714286], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_14 : es_14.Nodup := by decide
private lemma eso_nd_14 : eso_14.Nodup := by decide
private lemma es_eq_14 : es_14.toFinset = exponentsFast8 14 16 := by decide
private lemma eso_eq_14 : eso_14.toFinset = (exponentsFast8 14 16).erase 14 := by decide
private lemma f0_14 : frows_14[0]?.getD [] = mulRowBase (16 + 14) := by decide
private lemma fs_14 : ∀ n ∈ range 2, frows_14[n + 1]?.getD [] = mulRowStepFast es_14 (frows_14[n]?.getD []) := by decide
private lemma o0_14 : orows_14[0]?.getD [] = mulRowBase (16 + 14) := by decide
private lemma os_14 : ∀ n ∈ range 2, orows_14[n + 1]?.getD [] = mulRowStepFast eso_14 (orows_14[n]?.getD []) := by decide
private lemma flen_14 : ∀ n ∈ range 2, (frows_14[n]?.getD []).length = 16 + 14 + 1 := by decide
private lemma olen_14 : ∀ n ∈ range 2, (orows_14[n]?.getD []).length = 16 + 14 + 1 := by decide
private lemma ceq_14 : counts_14 = (List.range (2 + 1)).map (fun k => countsFromMulRows 14 16 k frows_14 orows_14) := by decide

private lemma eps_bound_14 : ∀ d : ℕ, d ∈ Icc 1 14 → min (epsilon8 ((14 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((14 : ℝ) / 16)) ≤ ((epNum_14[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (1 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_14[1 - 1]?.getD 0 = 22925387850 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (2 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_14[2 - 1]?.getD 0 = 24626084278 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (3 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_14[3 - 1]?.getD 0 = 26326780706 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (4 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 6 hv, show Nat.descFactorial 6 5 = 720 by decide,
      show epNum_14[4 - 1]?.getD 0 = 28027477134 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (5 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_14[5 - 1]?.getD 0 = 35510541418 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (6 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_14[6 - 1]?.getD 0 = 45714719986 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((14 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (7 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_14[7 - 1]?.getD 0 = 55918898554 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (8 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 6 hv, show Nat.descFactorial 6 4 = 360 by decide,
      show epNum_14[8 - 1]?.getD 0 = 60893493678 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (9 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[9 - 1]?.getD 0 = 66721191315 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (10 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[10 - 1]?.getD 0 = 75641136678 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (11 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[11 - 1]?.getD 0 = 84561082041 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (12 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[12 - 1]?.getD 0 = 93481027410 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (13 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[13 - 1]?.getD 0 = 102400972767 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 16)) / ((14 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 16)) / ((14 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 16) (1 + (14 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_14[14 - 1]?.getD 0 = 111320918130 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_14 : ∀ r : ℕ, r ∈ range ((K40 14 16 * 16) / (40 * 14) + 1) → ∀ d : ℕ, d ∈ Icc 1 14 → (K40 14 16 * 16 - 40 * r * 14) * 1000000000 ≤ ((ratTable_14[r]?.getD [])[d - 1]?.getD 0) * (K40 14 16 * (d + r * 14)) := by decide
private lemma val_bound_14 : ∀ N : ℕ, N ∈ range (dpNmax8 14 16 + 1) → 15120 * dpTermNat 14 16 N epNum_14 counts_14 ratTable_14 * 1000000000 ≤ 117312221 * 9469 * 10000000000000 * 1000000000 := by decide
lemma bound_14 (N : ℕ) :
    lamScale 14 16 * scaleSumK8 14 16 N (fun d => min (epsilon8 ((14 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((14 : ℝ) / 16))) ≤ (117312221 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 14 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 14 16 ≤ (15120 : ℝ) / (9469 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 14) / 14), ∀ d ∈ Icc 1 14,
      (counts_14[k]?.getD [])[d - 1]?.getD 0 = E8_count 14 16 k d := by
    have hc' := countsFromMulRows_correct 14 16 2 es_14 eso_14 es_nd_14 es_eq_14 eso_nd_14 eso_eq_14 frows_14 orows_14 f0_14 fs_14 o0_14 os_14 flen_14 olen_14
    rw [ceq_14]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 14 16 10000000000000 1000000000 117312221 1000000000 15120 9469 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_14 ratTable_14 epNum_14 hc eps_bound_14 rat_bound_14 val_bound_14 N

private def es_15 : List ℕ := [15, 16]
private def eso_15 : List ℕ := [16]
private def frows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]]
private def orows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_15 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]]
private def epNum_15 : List ℕ := [32377249135, 39604313674, 46831378213, 50720596554, 57399109267, 64167872152, 70936635037, 77705397923, 84474160808, 91242923700, 98011686580, 104780449470, 111549212350, 118317975240, 125086738120]
private def ratTable_15 : List (List ℕ) := [[16000000000, 8000000000, 5333333334, 4000000000, 3200000000, 2666666667, 2285714286, 2000000000, 1777777778, 1600000000, 1454545455, 1333333334, 1230769231, 1142857143, 1066666667], [799465241, 752437874, 710635770, 673233887, 639572193, 609116374, 581429266, 556149733, 532976828, 511657755, 491978610, 473757180, 456837281, 441084271, 426381462], [309125410, 299465241, 290390537, 281849639, 273796792, 266191326, 258996965, 252181256, 245715070, 239572193, 233728969, 228163993, 222857854, 217792903, 212953061], [138572426, 135624076, 132798574, 130088399, 127486632, 124986894, 122583300, 120270407, 118043177, 115896938, 113827350, 111830379, 109902269, 108039518, 106238860], [51897958, 51060894, 50250404, 49465241, 48704237, 47966294, 47250380, 46555521, 45880803, 45225363, 44588386, 43969103, 43366787, 42780749, 42210339]]

private lemma es_nd_15 : es_15.Nodup := by decide
private lemma eso_nd_15 : eso_15.Nodup := by decide
private lemma es_eq_15 : es_15.toFinset = exponentsFast8 15 16 := by decide
private lemma eso_eq_15 : eso_15.toFinset = (exponentsFast8 15 16).erase 15 := by decide
private lemma f0_15 : frows_15[0]?.getD [] = mulRowBase (16 + 15) := by decide
private lemma fs_15 : ∀ n ∈ range 2, frows_15[n + 1]?.getD [] = mulRowStepFast es_15 (frows_15[n]?.getD []) := by decide
private lemma o0_15 : orows_15[0]?.getD [] = mulRowBase (16 + 15) := by decide
private lemma os_15 : ∀ n ∈ range 2, orows_15[n + 1]?.getD [] = mulRowStepFast eso_15 (orows_15[n]?.getD []) := by decide
private lemma flen_15 : ∀ n ∈ range 2, (frows_15[n]?.getD []).length = 16 + 15 + 1 := by decide
private lemma olen_15 : ∀ n ∈ range 2, (orows_15[n]?.getD []).length = 16 + 15 + 1 := by decide
private lemma ceq_15 : counts_15 = (List.range (2 + 1)).map (fun k => countsFromMulRows 15 16 k frows_15 orows_15) := by decide

private lemma eps_bound_15 : ∀ d : ℕ, d ∈ Icc 1 15 → min (epsilon8 ((15 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((15 : ℝ) / 16)) ≤ ((epNum_15[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 16)) / ((15 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (1 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_15[1 - 1]?.getD 0 = 32377249135 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 16)) / ((15 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (2 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_15[2 - 1]?.getD 0 = 39604313674 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 16)) / ((15 : ℝ) / 16)) 5 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (3 : ℝ) / 16) 5 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 5 5 hv, show Nat.descFactorial 5 5 = 120 by decide,
      show epNum_15[3 - 1]?.getD 0 = 46831378213 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 6 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (4 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 6 hv, show Nat.descFactorial 6 4 = 360 by decide,
      show epNum_15[4 - 1]?.getD 0 = 50720596554 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (5 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[5 - 1]?.getD 0 = 57399109267 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (6 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[6 - 1]?.getD 0 = 64167872152 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (7 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[7 - 1]?.getD 0 = 70936635037 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (8 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[8 - 1]?.getD 0 = 77705397923 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (9 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[9 - 1]?.getD 0 = 84474160808 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (10 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[10 - 1]?.getD 0 = 91242923700 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (11 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[11 - 1]?.getD 0 = 98011686580 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (12 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[12 - 1]?.getD 0 = 104780449470 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (13 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[13 - 1]?.getD 0 = 111549212350 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (14 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[14 - 1]?.getD 0 = 118317975240 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (15 : ℝ) / 16)) / ((15 : ℝ) / 16)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (15 : ℝ) / 16)) / ((15 : ℝ) / 16)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 16) (1 + (15 : ℝ) / 16) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_15[15 - 1]?.getD 0 = 125086738120 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_15 : ∀ r : ℕ, r ∈ range ((K40 15 16 * 16) / (40 * 15) + 1) → ∀ d : ℕ, d ∈ Icc 1 15 → (K40 15 16 * 16 - 40 * r * 15) * 1000000000 ≤ ((ratTable_15[r]?.getD [])[d - 1]?.getD 0) * (K40 15 16 * (d + r * 15)) := by decide
private lemma val_bound_15 : ∀ N : ℕ, N ∈ range (dpNmax8 15 16 + 1) → 8976 * dpTermNat 15 16 N epNum_15 counts_15 ratTable_15 * 1000000000 ≤ 74563633 * 5737 * 10000000000000 * 1000000000 := by decide
lemma bound_15 (N : ℕ) :
    lamScale 15 16 * scaleSumK8 15 16 N (fun d => min (epsilon8 ((15 : ℝ) / 16) (1 + (d : ℝ) / 16)) (tailEpsilon8 ((15 : ℝ) / 16))) ≤ (74563633 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 15 16 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 15 16 ≤ (8976 : ℝ) / (5737 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((16 + 15) / 15), ∀ d ∈ Icc 1 15,
      (counts_15[k]?.getD [])[d - 1]?.getD 0 = E8_count 15 16 k d := by
    have hc' := countsFromMulRows_correct 15 16 2 es_15 eso_15 es_nd_15 es_eq_15 eso_nd_15 eso_eq_15 frows_15 orows_15 f0_15 fs_15 o0_15 os_15 flen_15 olen_15
    rw [ceq_15]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 15 16 10000000000000 1000000000 74563633 1000000000 8976 5737 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_15 ratTable_15 epNum_15 hc eps_bound_15 rat_bound_15 val_bound_15 N

end Erdos708H883Split.NumericL16
