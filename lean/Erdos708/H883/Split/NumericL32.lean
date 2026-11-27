import Erdos708.H883.Split.NumericDefs

open Finset BigOperators

namespace Erdos708H883Split.NumericL32
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private def es_8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_8 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 10, 8, 11, 8, 12, 8, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 52, 60, 66, 73, 78, 84, 88, 93], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def orows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 8, 8, 9, 8, 10, 8, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 42, 49, 54, 60, 64, 69], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_8 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 2, 0, 2, 0, 2], [24, 24, 24, 24, 24, 24, 24, 24], [4, 10, 20, 34, 52, 74, 100, 130], [0, 0, 0, 0, 0, 0, 0, 1]]
private def epNum_8 : List ℕ := [33454495586, 47179850420, 63118989075, 79058127730, 94997266385, 110936405040, 126875543695, 142814682350]
private def ratTable_8 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000], [2972677596, 2675409837, 2432190761, 2229508197, 2058007567, 1911007026, 1783606558, 1672131148], [1265188043, 1194899818, 1132010354, 1075409837, 1024199844, 977645306, 935138988, 896174864], [650491804, 625472888, 602307226, 580796253, 560768796, 542076503, 524590164, 508196722], [333830105, 324011572, 314754099, 306010929, 297740364, 289905091, 282471627, 275409837], [140743703, 137392662, 134197484, 131147541, 128233152, 125445474, 122776422, 120218580], [10705922, 10491804, 10286082, 10088273, 9897928, 9714633, 9538003, 9367682]]

private lemma es_nd_8 : es_8.Nodup := by decide
private lemma eso_nd_8 : eso_8.Nodup := by decide
private lemma es_eq_8 : es_8.toFinset = exponentsFast8 8 32 := by decide
private lemma eso_eq_8 : eso_8.toFinset = (exponentsFast8 8 32).erase 8 := by decide
private lemma f0_8 : frows_8[0]?.getD [] = mulRowBase (32 + 8) := by decide
private lemma fs_8 : ∀ n ∈ range 5, frows_8[n + 1]?.getD [] = mulRowStepFast es_8 (frows_8[n]?.getD []) := by decide
private lemma o0_8 : orows_8[0]?.getD [] = mulRowBase (32 + 8) := by decide
private lemma os_8 : ∀ n ∈ range 5, orows_8[n + 1]?.getD [] = mulRowStepFast eso_8 (orows_8[n]?.getD []) := by decide
private lemma flen_8 : ∀ n ∈ range 5, (frows_8[n]?.getD []).length = 32 + 8 + 1 := by decide
private lemma olen_8 : ∀ n ∈ range 5, (orows_8[n]?.getD []).length = 32 + 8 + 1 := by decide
private lemma ceq_8 : counts_8 = (List.range (5 + 1)).map (fun k => countsFromMulRows 8 32 k frows_8 orows_8) := by decide

private lemma eps_bound_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((8 : ℝ) / 32)) ≤ ((epNum_8[d - 1]?.getD 0 : ℕ) : ℝ) / (500000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((8 : ℝ) / 32)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (1 : ℝ) / 32) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_8[1 - 1]?.getD 0 = 33454495586 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (2 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[2 - 1]?.getD 0 = 47179850420 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (3 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[3 - 1]?.getD 0 = 63118989075 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (4 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[4 - 1]?.getD 0 = 79058127730 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (5 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[5 - 1]?.getD 0 = 94997266385 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (6 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[6 - 1]?.getD 0 = 110936405040 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 17 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (7 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[7 - 1]?.getD 0 = 126875543695 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((8 : ℝ) / 32)⌋₊ = 16 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((8 : ℝ) / 32)) 14 = 18 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 32) (1 + (8 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 18 hv, show Nat.descFactorial 18 14 = 266765571072000 by decide,
      show epNum_8[8 - 1]?.getD 0 = 142814682350 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_8 : ∀ r : ℕ, r ∈ range ((K40 8 32 * 32) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 32 * 32 - 40 * r * 8) * 1000000000 ≤ ((ratTable_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 32 * (d + r * 8)) := by decide
private lemma val_bound_8 : ∀ N : ℕ, N ∈ range (dpNmax8 8 32 + 1) → 26352 * dpTermNat 8 32 N epNum_8 counts_8 ratTable_8 * 1000000000 ≤ 8574706 * 6769 * 500000000000000000 * 1000000000 := by decide
lemma bound_8 (N : ℕ) :
    lamScale 8 32 * scaleSumK8 8 32 N (fun d => min (epsilon8 ((8 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((8 : ℝ) / 32))) ≤ (8574706 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 32 ≤ (26352 : ℝ) / (6769 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 8) / 8), ∀ d ∈ Icc 1 8,
      (counts_8[k]?.getD [])[d - 1]?.getD 0 = E8_count 8 32 k d := by
    have hc' := countsFromMulRows_correct 8 32 5 es_8 eso_8 es_nd_8 es_eq_8 eso_nd_8 eso_eq_8 frows_8 orows_8 f0_8 fs_8 o0_8 os_8 flen_8 olen_8
    rw [ceq_8]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 8 32 500000000000000000 1000000000 8574706 1000000000 26352 6769 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_8 ratTable_8 epNum_8 hc eps_bound_8 rat_bound_8 val_bound_8 N

private def es_9 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_9 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 8, 8, 9, 8, 10, 8, 11, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 42, 49, 54, 60, 64, 69, 72], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56]]
private def orows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 6, 7, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 33, 39, 43, 48, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4]]
private def counts_9 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 2, 0, 2, 0, 2], [18, 21, 21, 21, 21, 21, 21, 21, 21], [0, 0, 0, 1, 4, 10, 20, 34, 52]]
private def epNum_9 : List ℕ := [30630619595, 38992519550, 52165668047, 65338816543, 78511965040, 91685113536, 104858262040, 118031410529, 131204559025]
private def ratTable_9 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556], [2700000000, 2454545455, 2250000000, 2076923077, 1928571429, 1800000000, 1687500000, 1588235295, 1500000000], [1157894737, 1100000000, 1047619048, 1000000000, 956521740, 916666667, 880000000, 846153847, 814814815], [607142858, 586206897, 566666667, 548387097, 531250000, 515151516, 500000000, 485714286, 472222223], [324324325, 315789474, 307692308, 300000000, 292682927, 285714286, 279069768, 272727273, 266666667], [152173914, 148936171, 145833334, 142857143, 140000000, 137254902, 134615385, 132075472, 129629630], [36363637, 35714286, 35087720, 34482759, 33898306, 33333334, 32786886, 32258065, 31746032]]

private lemma es_nd_9 : es_9.Nodup := by decide
private lemma eso_nd_9 : eso_9.Nodup := by decide
private lemma es_eq_9 : es_9.toFinset = exponentsFast8 9 32 := by decide
private lemma eso_eq_9 : eso_9.toFinset = (exponentsFast8 9 32).erase 9 := by decide
private lemma f0_9 : frows_9[0]?.getD [] = mulRowBase (32 + 9) := by decide
private lemma fs_9 : ∀ n ∈ range 4, frows_9[n + 1]?.getD [] = mulRowStepFast es_9 (frows_9[n]?.getD []) := by decide
private lemma o0_9 : orows_9[0]?.getD [] = mulRowBase (32 + 9) := by decide
private lemma os_9 : ∀ n ∈ range 4, orows_9[n + 1]?.getD [] = mulRowStepFast eso_9 (orows_9[n]?.getD []) := by decide
private lemma flen_9 : ∀ n ∈ range 4, (frows_9[n]?.getD []).length = 32 + 9 + 1 := by decide
private lemma olen_9 : ∀ n ∈ range 4, (orows_9[n]?.getD []).length = 32 + 9 + 1 := by decide
private lemma ceq_9 : counts_9 = (List.range (4 + 1)).map (fun k => countsFromMulRows 9 32 k frows_9 orows_9) := by decide

private lemma eps_bound_9 : ∀ d : ℕ, d ∈ Icc 1 9 → min (epsilon8 ((9 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((9 : ℝ) / 32)) ≤ ((epNum_9[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((9 : ℝ) / 32)) 14 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (1 : ℝ) / 32) 14 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 14 16 hv, show Nat.descFactorial 16 14 = 10461394944000 by decide,
      show epNum_9[1 - 1]?.getD 0 = 30630619595 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (2 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[2 - 1]?.getD 0 = 38992519550 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (3 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[3 - 1]?.getD 0 = 52165668047 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (4 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[4 - 1]?.getD 0 = 65338816543 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (5 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[5 - 1]?.getD 0 = 78511965040 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (6 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[6 - 1]?.getD 0 = 91685113536 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (7 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[7 - 1]?.getD 0 = 104858262040 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 15 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (8 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[8 - 1]?.getD 0 = 118031410529 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((9 : ℝ) / 32)⌋₊ = 14 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((9 : ℝ) / 32)) 13 = 16 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 32) (1 + (9 : ℝ) / 32) 13 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 13 16 hv, show Nat.descFactorial 16 13 = 3487131648000 by decide,
      show epNum_9[9 - 1]?.getD 0 = 131204559025 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_9 : ∀ r : ℕ, r ∈ range ((K40 9 32 * 32) / (40 * 9) + 1) → ∀ d : ℕ, d ∈ Icc 1 9 → (K40 9 32 * 32 - 40 * r * 9) * 1000000000 ≤ ((ratTable_9[r]?.getD [])[d - 1]?.getD 0) * (K40 9 32 * (d + r * 9)) := by decide
private lemma val_bound_9 : ∀ N : ℕ, N ∈ range (dpNmax8 9 32 + 1) → 10368 * dpTermNat 9 32 N epNum_9 counts_9 ratTable_9 * 1000000000 ≤ 11259101 * 3611 * 100000000000000000 * 1000000000 := by decide
lemma bound_9 (N : ℕ) :
    lamScale 9 32 * scaleSumK8 9 32 N (fun d => min (epsilon8 ((9 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((9 : ℝ) / 32))) ≤ (11259101 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 9 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 9 32 ≤ (10368 : ℝ) / (3611 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 9) / 9), ∀ d ∈ Icc 1 9,
      (counts_9[k]?.getD [])[d - 1]?.getD 0 = E8_count 9 32 k d := by
    have hc' := countsFromMulRows_correct 9 32 4 es_9 eso_9 es_nd_9 es_eq_9 eso_nd_9 eso_eq_9 frows_9 orows_9 f0_9 fs_9 o0_9 os_9 flen_9 olen_9
    rw [ceq_9]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 9 32 100000000000000000 1000000000 11259101 1000000000 10368 3611 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_9 ratTable_9 epNum_9 hc eps_bound_9 rat_bound_9 val_bound_9 N

private def es_10 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_10 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 6, 7, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 6, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 33, 39, 43, 48, 51, 55], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10]]
private def orows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6, 7, 6, 8, 6, 9, 6, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 25, 30, 33, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_10 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [9, 12, 15, 18, 18, 18, 18, 18, 18, 18], [0, 0, 0, 0, 0, 0, 0, 1, 4, 10]]
private def epNum_10 : List ℕ := [66568899580, 74931826665, 83294753744, 91657680830, 100020607910, 123771320825, 155085383405, 194248359010, 233411334620, 272574310225]
private def ratTable_10 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000], [2442890443, 2239316240, 2067061144, 1919413920, 1791452992, 1679487180, 1580693816, 1492877493, 1414304994, 1343589744], [1035409036, 988344989, 945373468, 905982906, 869743590, 836291914, 805318139, 776556777, 749778957, 724786325], [535980149, 519230770, 503496504, 488687783, 474725275, 461538462, 449064450, 437246964, 426035503, 415384616], [280175110, 273504274, 267143710, 261072262, 255270656, 249721294, 244408075, 239316240, 234432235, 229743590], [124685772, 122287969, 119980649, 117758785, 115617716, 113553114, 111560954, 109637489, 107779227, 105982906], [20176545, 19851117, 19536020, 19230770, 18934912, 18648019, 18369691, 18099548, 17837236, 17582418]]

private lemma es_nd_10 : es_10.Nodup := by decide
private lemma eso_nd_10 : eso_10.Nodup := by decide
private lemma es_eq_10 : es_10.toFinset = exponentsFast8 10 32 := by decide
private lemma eso_eq_10 : eso_10.toFinset = (exponentsFast8 10 32).erase 10 := by decide
private lemma f0_10 : frows_10[0]?.getD [] = mulRowBase (32 + 10) := by decide
private lemma fs_10 : ∀ n ∈ range 4, frows_10[n + 1]?.getD [] = mulRowStepFast es_10 (frows_10[n]?.getD []) := by decide
private lemma o0_10 : orows_10[0]?.getD [] = mulRowBase (32 + 10) := by decide
private lemma os_10 : ∀ n ∈ range 4, orows_10[n + 1]?.getD [] = mulRowStepFast eso_10 (orows_10[n]?.getD []) := by decide
private lemma flen_10 : ∀ n ∈ range 4, (frows_10[n]?.getD []).length = 32 + 10 + 1 := by decide
private lemma olen_10 : ∀ n ∈ range 4, (orows_10[n]?.getD []).length = 32 + 10 + 1 := by decide
private lemma ceq_10 : counts_10 = (List.range (4 + 1)).map (fun k => countsFromMulRows 10 32 k frows_10 orows_10) := by decide

private lemma eps_bound_10 : ∀ d : ℕ, d ∈ Icc 1 10 → min (epsilon8 ((10 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((10 : ℝ) / 32)) ≤ ((epNum_10[d - 1]?.getD 0 : ℕ) : ℝ) / (50000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 14 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 15 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (1 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 15 hv, show Nat.descFactorial 15 12 = 217945728000 by decide,
      show epNum_10[1 - 1]?.getD 0 = 66568899580 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 14 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 15 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (2 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 15 hv, show Nat.descFactorial 15 12 = 217945728000 by decide,
      show epNum_10[2 - 1]?.getD 0 = 74931826665 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 14 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 15 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (3 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 15 hv, show Nat.descFactorial 15 12 = 217945728000 by decide,
      show epNum_10[3 - 1]?.getD 0 = 83294753744 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 15 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (4 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 15 hv, show Nat.descFactorial 15 12 = 217945728000 by decide,
      show epNum_10[4 - 1]?.getD 0 = 91657680830 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 15 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (5 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 15 hv, show Nat.descFactorial 15 12 = 217945728000 by decide,
      show epNum_10[5 - 1]?.getD 0 = 100020607910 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((10 : ℝ) / 32)) 12 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (6 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 14 hv, show Nat.descFactorial 14 12 = 43589145600 by decide,
      show epNum_10[6 - 1]?.getD 0 = 123771320825 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((10 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (7 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_10[7 - 1]?.getD 0 = 155085383405 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((10 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (8 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_10[8 - 1]?.getD 0 = 194248359010 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((10 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (9 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_10[9 - 1]?.getD 0 = 233411334620 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((10 : ℝ) / 32)⌋₊ = 13 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((10 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 32) (1 + (10 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_10[10 - 1]?.getD 0 = 272574310225 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_10 : ∀ r : ℕ, r ∈ range ((K40 10 32 * 32) / (40 * 10) + 1) → ∀ d : ℕ, d ∈ Icc 1 10 → (K40 10 32 * 32 - 40 * r * 10) * 1000000000 ≤ ((ratTable_10[r]?.getD [])[d - 1]?.getD 0) * (K40 10 32 * (d + r * 10)) := by decide
private lemma val_bound_10 : ∀ N : ℕ, N ∈ range (dpNmax8 10 32 + 1) → 33696 * dpTermNat 10 32 N epNum_10 counts_10 ratTable_10 * 1000000000 ≤ 13707316 * 12977 * 50000000000000000 * 1000000000 := by decide
lemma bound_10 (N : ℕ) :
    lamScale 10 32 * scaleSumK8 10 32 N (fun d => min (epsilon8 ((10 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((10 : ℝ) / 32))) ≤ (13707316 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 10 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 10 32 ≤ (33696 : ℝ) / (12977 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 10) / 10), ∀ d ∈ Icc 1 10,
      (counts_10[k]?.getD [])[d - 1]?.getD 0 = E8_count 10 32 k d := by
    have hc' := countsFromMulRows_correct 10 32 4 es_10 eso_10 es_nd_10 es_eq_10 eso_nd_10 eso_eq_10 frows_10 orows_10 f0_10 fs_10 o0_10 os_10 flen_10 olen_10
    rw [ceq_10]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 10 32 50000000000000000 1000000000 13707316 1000000000 33696 12977 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_10 ratTable_10 epNum_10 hc eps_bound_10 rat_bound_10 val_bound_10 N

private def es_11 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_11 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6, 7, 6, 8, 6, 9, 6, 10, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 25, 30, 33, 37, 39]]
private def orows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 4, 5, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 18, 22, 24]]
private def counts_11 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [1, 3, 6, 9, 12, 15, 15, 15, 15, 15, 15]]
private def epNum_11 : List ℕ := [31869648086, 35578787421, 38324064228, 50732715396, 63544007163, 76355298930, 89166590696, 101977882470, 114789174230, 127600466000, 140411757770]
private def ratTable_11 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000, 2909090910], [2164383562, 1997892519, 1855185910, 1731506850, 1623287672, 1527800162, 1442922375, 1366979092, 1298630137, 1236790607, 1180572852], [867182847, 831050229, 797808220, 767123288, 738711315, 712328768, 687765707, 664840183, 643393726, 623287672, 604400167], [409347301, 397651664, 386605784, 376156979, 366258112, 356866878, 347945206, 339458738, 331376387, 323669959, 316313824], [175342466, 171530674, 167881085, 164383562, 161028796, 157808220, 154713941, 151738673, 148875679, 146118722, 143462018], [33268102, 32684451, 32120926, 31576504, 31050229, 30541209, 30048609, 29571647, 29109590, 28661750, 28227481]]

private lemma es_nd_11 : es_11.Nodup := by decide
private lemma eso_nd_11 : eso_11.Nodup := by decide
private lemma es_eq_11 : es_11.toFinset = exponentsFast8 11 32 := by decide
private lemma eso_eq_11 : eso_11.toFinset = (exponentsFast8 11 32).erase 11 := by decide
private lemma f0_11 : frows_11[0]?.getD [] = mulRowBase (32 + 11) := by decide
private lemma fs_11 : ∀ n ∈ range 3, frows_11[n + 1]?.getD [] = mulRowStepFast es_11 (frows_11[n]?.getD []) := by decide
private lemma o0_11 : orows_11[0]?.getD [] = mulRowBase (32 + 11) := by decide
private lemma os_11 : ∀ n ∈ range 3, orows_11[n + 1]?.getD [] = mulRowStepFast eso_11 (orows_11[n]?.getD []) := by decide
private lemma flen_11 : ∀ n ∈ range 3, (frows_11[n]?.getD []).length = 32 + 11 + 1 := by decide
private lemma olen_11 : ∀ n ∈ range 3, (orows_11[n]?.getD []).length = 32 + 11 + 1 := by decide
private lemma ceq_11 : counts_11 = (List.range (3 + 1)).map (fun k => countsFromMulRows 11 32 k frows_11 orows_11) := by decide

private lemma eps_bound_11 : ∀ d : ℕ, d ∈ Icc 1 11 → min (epsilon8 ((11 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((11 : ℝ) / 32)) ≤ ((epNum_11[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((11 : ℝ) / 32)) 12 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (1 : ℝ) / 32) 12 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 12 14 hv, show Nat.descFactorial 14 12 = 43589145600 by decide,
      show epNum_11[1 - 1]?.getD 0 = 31869648086 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (2 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_11[2 - 1]?.getD 0 = 35578787421 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 14 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (3 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 14 hv, show Nat.descFactorial 14 11 = 14529715200 by decide,
      show epNum_11[3 - 1]?.getD 0 = 38324064228 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (4 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[4 - 1]?.getD 0 = 50732715396 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (5 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[5 - 1]?.getD 0 = 63544007163 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (6 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[6 - 1]?.getD 0 = 76355298930 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (7 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[7 - 1]?.getD 0 = 89166590696 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (8 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[8 - 1]?.getD 0 = 101977882470 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (9 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[9 - 1]?.getD 0 = 114789174230 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (10 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[10 - 1]?.getD 0 = 127600466000 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 32)) / ((11 : ℝ) / 32)⌋₊ = 12 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 32)) / ((11 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 32) (1 + (11 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_11[11 - 1]?.getD 0 = 140411757770 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_11 : ∀ r : ℕ, r ∈ range ((K40 11 32 * 32) / (40 * 11) + 1) → ∀ d : ℕ, d ∈ Icc 1 11 → (K40 11 32 * 32 - 40 * r * 11) * 1000000000 ≤ ((ratTable_11[r]?.getD [])[d - 1]?.getD 0) * (K40 11 32 * (d + r * 11)) := by decide
private lemma val_bound_11 : ∀ N : ℕ, N ∈ range (dpNmax8 11 32 + 1) → 31536 * dpTermNat 11 32 N epNum_11 counts_11 ratTable_11 * 1000000000 ≤ 22891636 * 10897 * 10000000000000000 * 1000000000 := by decide
lemma bound_11 (N : ℕ) :
    lamScale 11 32 * scaleSumK8 11 32 N (fun d => min (epsilon8 ((11 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((11 : ℝ) / 32))) ≤ (22891636 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 11 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 11 32 ≤ (31536 : ℝ) / (10897 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 11) / 11), ∀ d ∈ Icc 1 11,
      (counts_11[k]?.getD [])[d - 1]?.getD 0 = E8_count 11 32 k d := by
    have hc' := countsFromMulRows_correct 11 32 3 es_11 eso_11 es_nd_11 es_eq_11 eso_nd_11 eso_eq_11 frows_11 orows_11 f0_11 fs_11 o0_11 os_11 flen_11 olen_11
    rw [ceq_11]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 11 32 10000000000000000 1000000000 22891636 1000000000 31536 10897 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_11 ratTable_11 epNum_11 hc eps_bound_11 rat_bound_11 val_bound_11 N

private def es_12 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_12 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 4, 5, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 4, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 18, 22, 24, 27]]
private def orows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 3, 4, 3, 4, 4, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 12, 15]]
private def counts_12 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [0, 0, 0, 1, 3, 6, 9, 12, 12, 12, 12, 12]]
private def epNum_12 : List ℕ := [68675870103, 82713987790, 94877809524, 118836852333, 142795895142, 166754937950, 190713980760, 214673023570, 238632066380, 262591109190, 286550152000, 310509194810]
private def ratTable_12 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000, 2909090910, 2666666667], [1994157741, 1851717903, 1728270043, 1620253165, 1524944155, 1440225036, 1364423718, 1296202532, 1234478602, 1178365938, 1127132637, 1080168777], [793924051, 763388511, 735114862, 708860760, 684417286, 661603376, 640261332, 620253165, 601457615, 583767685, 567088608, 551336147], [372220322, 362425050, 353132100, 344303798, 335906144, 327908379, 320282603, 313003453, 306047820, 299394607, 293024509, 286919832], [157065358, 153924051, 150905932, 148003895, 145211369, 142522270, 139930956, 137432189, 135021098, 132693148, 130444111, 128270043], [26561528, 26133116, 25718305, 25316456, 24926972, 24549291, 24182884, 23827253, 23481930, 23146474, 22820468, 22503517]]

private lemma es_nd_12 : es_12.Nodup := by decide
private lemma eso_nd_12 : eso_12.Nodup := by decide
private lemma es_eq_12 : es_12.toFinset = exponentsFast8 12 32 := by decide
private lemma eso_eq_12 : eso_12.toFinset = (exponentsFast8 12 32).erase 12 := by decide
private lemma f0_12 : frows_12[0]?.getD [] = mulRowBase (32 + 12) := by decide
private lemma fs_12 : ∀ n ∈ range 3, frows_12[n + 1]?.getD [] = mulRowStepFast es_12 (frows_12[n]?.getD []) := by decide
private lemma o0_12 : orows_12[0]?.getD [] = mulRowBase (32 + 12) := by decide
private lemma os_12 : ∀ n ∈ range 3, orows_12[n + 1]?.getD [] = mulRowStepFast eso_12 (orows_12[n]?.getD []) := by decide
private lemma flen_12 : ∀ n ∈ range 3, (frows_12[n]?.getD []).length = 32 + 12 + 1 := by decide
private lemma olen_12 : ∀ n ∈ range 3, (orows_12[n]?.getD []).length = 32 + 12 + 1 := by decide
private lemma ceq_12 : counts_12 = (List.range (3 + 1)).map (fun k => countsFromMulRows 12 32 k frows_12 orows_12) := by decide

private lemma eps_bound_12 : ∀ d : ℕ, d ∈ Icc 1 12 → min (epsilon8 ((12 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((12 : ℝ) / 32)) ≤ ((epNum_12[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((12 : ℝ) / 32)) 11 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (1 : ℝ) / 32) 11 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 11 13 hv, show Nat.descFactorial 13 11 = 3113510400 by decide,
      show epNum_12[1 - 1]?.getD 0 = 68675870103 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 13 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (2 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 13 hv, show Nat.descFactorial 13 10 = 1037836800 by decide,
      show epNum_12[2 - 1]?.getD 0 = 82713987790 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (3 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[3 - 1]?.getD 0 = 94877809524 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (4 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[4 - 1]?.getD 0 = 118836852333 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (5 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[5 - 1]?.getD 0 = 142795895142 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (6 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[6 - 1]?.getD 0 = 166754937950 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (7 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[7 - 1]?.getD 0 = 190713980760 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (8 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[8 - 1]?.getD 0 = 214673023570 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (9 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[9 - 1]?.getD 0 = 238632066380 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (10 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[10 - 1]?.getD 0 = 262591109190 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 11 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (11 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[11 - 1]?.getD 0 = 286550152000 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 32)) / ((12 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 32)) / ((12 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 32) (1 + (12 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_12[12 - 1]?.getD 0 = 310509194810 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_12 : ∀ r : ℕ, r ∈ range ((K40 12 32 * 32) / (40 * 12) + 1) → ∀ d : ℕ, d ∈ Icc 1 12 → (K40 12 32 * 32 - 40 * r * 12) * 1000000000 ≤ ((ratTable_12[r]?.getD [])[d - 1]?.getD 0) * (K40 12 32 * (d + r * 12)) := by decide
private lemma val_bound_12 : ∀ N : ℕ, N ∈ range (dpNmax8 12 32 + 1) → 1264 * dpTermNat 12 32 N epNum_12 counts_12 ratTable_12 * 1000000000 ≤ 31464665 * 483 * 10000000000000000 * 1000000000 := by decide
lemma bound_12 (N : ℕ) :
    lamScale 12 32 * scaleSumK8 12 32 N (fun d => min (epsilon8 ((12 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((12 : ℝ) / 32))) ≤ (31464665 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 12 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 12 32 ≤ (1264 : ℝ) / (483 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 12) / 12), ∀ d ∈ Icc 1 12,
      (counts_12[k]?.getD [])[d - 1]?.getD 0 = E8_count 12 32 k d := by
    have hc' := countsFromMulRows_correct 12 32 3 es_12 eso_12 es_nd_12 es_eq_12 eso_nd_12 eso_eq_12 frows_12 orows_12 f0_12 fs_12 o0_12 os_12 flen_12 olen_12
    rw [ceq_12]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 12 32 10000000000000000 1000000000 31464665 1000000000 1264 483 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_12 ratTable_12 epNum_12 hc eps_bound_12 rat_bound_12 val_bound_12 N

private def es_13 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_13 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 3, 4, 3, 4, 4, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 12, 15, 16]]
private def orows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 7]]
private def counts_13 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 1, 3, 6, 9, 9, 9, 9]]
private def epNum_13 : List ℕ := [15022209668, 16098299185, 19111349835, 22221070068, 25994459324, 31235277737, 36476096149, 41716914561, 46957732973, 52198551385, 57439369797, 62680188209, 67921006621]
private def ratTable_13 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000, 2909090910, 2666666667, 2461538462], [1858784894, 1734865901, 1626436782, 1530764030, 1445721584, 1369630974, 1301149426, 1239189929, 1182863114, 1131434283, 1084291188, 1040919541, 1000884174], [742443594, 715927751, 691240587, 668199234, 646644420, 626436782, 607453849, 589587560, 572742201, 556832695, 541783163, 527525711, 513999411], [351724138, 343145501, 334975370, 327185245, 319749217, 312643679, 305847077, 299339692, 293103449, 287121746, 281379311, 275862069, 270557030], [152678378, 149851001, 147126437, 144499179, 141964106, 139516449, 137151764, 134865901, 132654984, 130515388, 128443715, 126436782, 124491601], [32044584, 31566307, 31102097, 30651341, 30213465, 29787923, 29374202, 28971816, 28580305, 28199234, 27828192, 27466787, 27114648]]

private lemma es_nd_13 : es_13.Nodup := by decide
private lemma eso_nd_13 : eso_13.Nodup := by decide
private lemma es_eq_13 : es_13.toFinset = exponentsFast8 13 32 := by decide
private lemma eso_eq_13 : eso_13.toFinset = (exponentsFast8 13 32).erase 13 := by decide
private lemma f0_13 : frows_13[0]?.getD [] = mulRowBase (32 + 13) := by decide
private lemma fs_13 : ∀ n ∈ range 3, frows_13[n + 1]?.getD [] = mulRowStepFast es_13 (frows_13[n]?.getD []) := by decide
private lemma o0_13 : orows_13[0]?.getD [] = mulRowBase (32 + 13) := by decide
private lemma os_13 : ∀ n ∈ range 3, orows_13[n + 1]?.getD [] = mulRowStepFast eso_13 (orows_13[n]?.getD []) := by decide
private lemma flen_13 : ∀ n ∈ range 3, (frows_13[n]?.getD []).length = 32 + 13 + 1 := by decide
private lemma olen_13 : ∀ n ∈ range 3, (orows_13[n]?.getD []).length = 32 + 13 + 1 := by decide
private lemma ceq_13 : counts_13 = (List.range (3 + 1)).map (fun k => countsFromMulRows 13 32 k frows_13 orows_13) := by decide

private lemma eps_bound_13 : ∀ d : ℕ, d ∈ Icc 1 13 → min (epsilon8 ((13 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((13 : ℝ) / 32)) ≤ ((epNum_13[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((13 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (1 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_13[1 - 1]?.getD 0 = 15022209668 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((13 : ℝ) / 32)) 10 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (2 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 12 hv, show Nat.descFactorial 12 10 = 239500800 by decide,
      show epNum_13[2 - 1]?.getD 0 = 16098299185 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((13 : ℝ) / 32)) 10 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (3 : ℝ) / 32) 10 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 10 11 hv, show Nat.descFactorial 11 10 = 39916800 by decide,
      show epNum_13[3 - 1]?.getD 0 = 19111349835 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 12 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (4 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 12 hv, show Nat.descFactorial 12 9 = 79833600 by decide,
      show epNum_13[4 - 1]?.getD 0 = 22221070068 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (5 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[5 - 1]?.getD 0 = 25994459324 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (6 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[6 - 1]?.getD 0 = 31235277737 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (7 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[7 - 1]?.getD 0 = 36476096149 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (8 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[8 - 1]?.getD 0 = 41716914561 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (9 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[9 - 1]?.getD 0 = 46957732973 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (10 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[10 - 1]?.getD 0 = 52198551385 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (11 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[11 - 1]?.getD 0 = 57439369797 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (12 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[12 - 1]?.getD 0 = 62680188209 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 32)) / ((13 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 32)) / ((13 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 32) (1 + (13 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_13[13 - 1]?.getD 0 = 67921006621 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_13 : ∀ r : ℕ, r ∈ range ((K40 13 32 * 32) / (40 * 13) + 1) → ∀ d : ℕ, d ∈ Icc 1 13 → (K40 13 32 * 32 - 40 * r * 13) * 1000000000 ≤ ((ratTable_13[r]?.getD [])[d - 1]?.getD 0) * (K40 13 32 * (d + r * 13)) := by decide
private lemma val_bound_13 : ∀ N : ℕ, N ∈ range (dpNmax8 13 32 + 1) → 37584 * dpTermNat 13 32 N epNum_13 counts_13 ratTable_13 * 1000000000 ≤ 37051351 * 15953 * 1000000000000000 * 1000000000 := by decide
lemma bound_13 (N : ℕ) :
    lamScale 13 32 * scaleSumK8 13 32 N (fun d => min (epsilon8 ((13 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((13 : ℝ) / 32))) ≤ (37051351 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 13 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 13 32 ≤ (37584 : ℝ) / (15953 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 13) / 13), ∀ d ∈ Icc 1 13,
      (counts_13[k]?.getD [])[d - 1]?.getD 0 = E8_count 13 32 k d := by
    have hc' := countsFromMulRows_correct 13 32 3 es_13 eso_13 es_nd_13 es_eq_13 eso_nd_13 eso_eq_13 frows_13 orows_13 f0_13 fs_13 o0_13 os_13 flen_13 olen_13
    rw [ceq_13]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 13 32 1000000000000000 1000000000 37051351 1000000000 37584 15953 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_13 ratTable_13 epNum_13 hc eps_bound_13 rat_bound_13 val_bound_13 N

private def es_14 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_14 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 2, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 7, 9]]
private def orows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3]]
private def counts_14 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 6, 6]]
private def epNum_14 : List ℕ := [32171265257, 34861170378, 37551075500, 40240980622, 42930885744, 45620790865, 58586133552, 66872983310, 77077932237, 90010471203, 102943010170, 115875549140, 128808088100, 141740627070]
private def ratTable_14 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000, 2909090910, 2666666667, 2461538462, 2285714286], [1748453609, 1639175258, 1542753184, 1457044674, 1380358112, 1311340207, 1248895435, 1192127461, 1140295832, 1092783506, 1049072165, 1008723236, 971363116, 936671576], [705296837, 681786942, 659793815, 639175258, 619806311, 601576714, 584388808, 568155785, 552800223, 538252849, 524451494, 511340207, 498868494, 486990673], [341404939, 333645736, 326231387, 319139400, 312349200, 305841925, 299600253, 293608248, 287851223, 282315623, 276988913, 271859489, 266916589, 262150221], [156266957, 153572699, 150969772, 148453609, 146019943, 143664783, 141384389, 139175258, 137034100, 134957826, 132943530, 130988478, 129090095, 127245950], [44141136, 43528065, 42931790, 42351630, 41786942, 41237114, 40701567, 40179752, 39671148, 39175258, 38691613, 38219764, 37759285, 37309770]]

private lemma es_nd_14 : es_14.Nodup := by decide
private lemma eso_nd_14 : eso_14.Nodup := by decide
private lemma es_eq_14 : es_14.toFinset = exponentsFast8 14 32 := by decide
private lemma eso_eq_14 : eso_14.toFinset = (exponentsFast8 14 32).erase 14 := by decide
private lemma f0_14 : frows_14[0]?.getD [] = mulRowBase (32 + 14) := by decide
private lemma fs_14 : ∀ n ∈ range 3, frows_14[n + 1]?.getD [] = mulRowStepFast es_14 (frows_14[n]?.getD []) := by decide
private lemma o0_14 : orows_14[0]?.getD [] = mulRowBase (32 + 14) := by decide
private lemma os_14 : ∀ n ∈ range 3, orows_14[n + 1]?.getD [] = mulRowStepFast eso_14 (orows_14[n]?.getD []) := by decide
private lemma flen_14 : ∀ n ∈ range 3, (frows_14[n]?.getD []).length = 32 + 14 + 1 := by decide
private lemma olen_14 : ∀ n ∈ range 3, (orows_14[n]?.getD []).length = 32 + 14 + 1 := by decide
private lemma ceq_14 : counts_14 = (List.range (3 + 1)).map (fun k => countsFromMulRows 14 32 k frows_14 orows_14) := by decide

private lemma eps_bound_14 : ∀ d : ℕ, d ∈ Icc 1 14 → min (epsilon8 ((14 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((14 : ℝ) / 32)) ≤ ((epNum_14[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (1 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[1 - 1]?.getD 0 = 32171265257 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (2 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[2 - 1]?.getD 0 = 34861170378 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 10 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (3 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[3 - 1]?.getD 0 = 37551075500 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (4 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[4 - 1]?.getD 0 = 40240980622 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (5 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[5 - 1]?.getD 0 = 42930885744 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (6 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 11 hv, show Nat.descFactorial 11 9 = 19958400 by decide,
      show epNum_14[6 - 1]?.getD 0 = 45620790865 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((14 : ℝ) / 32)) 9 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (7 : ℝ) / 32) 9 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 9 10 hv, show Nat.descFactorial 10 9 = 3628800 by decide,
      show epNum_14[7 - 1]?.getD 0 = 58586133552 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 11 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (8 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 11 hv, show Nat.descFactorial 11 8 = 6652800 by decide,
      show epNum_14[8 - 1]?.getD 0 = 66872983310 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (9 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[9 - 1]?.getD 0 = 77077932237 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (10 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[10 - 1]?.getD 0 = 90010471203 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (11 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[11 - 1]?.getD 0 = 102943010170 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (12 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[12 - 1]?.getD 0 = 115875549140 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (13 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[13 - 1]?.getD 0 = 128808088100 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 32)) / ((14 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 32)) / ((14 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 32) (1 + (14 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_14[14 - 1]?.getD 0 = 141740627070 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_14 : ∀ r : ℕ, r ∈ range ((K40 14 32 * 32) / (40 * 14) + 1) → ∀ d : ℕ, d ∈ Icc 1 14 → (K40 14 32 * 32 - 40 * r * 14) * 1000000000 ≤ ((ratTable_14[r]?.getD [])[d - 1]?.getD 0) * (K40 14 32 * (d + r * 14)) := by decide
private lemma val_bound_14 : ∀ N : ℕ, N ∈ range (dpNmax8 14 32 + 1) → 41904 * dpTermNat 14 32 N epNum_14 counts_14 ratTable_14 * 1000000000 ≤ 35772863 * 19633 * 1000000000000000 * 1000000000 := by decide
lemma bound_14 (N : ℕ) :
    lamScale 14 32 * scaleSumK8 14 32 N (fun d => min (epsilon8 ((14 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((14 : ℝ) / 32))) ≤ (35772863 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 14 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 14 32 ≤ (41904 : ℝ) / (19633 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 14) / 14), ∀ d ∈ Icc 1 14,
      (counts_14[k]?.getD [])[d - 1]?.getD 0 = E8_count 14 32 k d := by
    have hc' := countsFromMulRows_correct 14 32 3 es_14 eso_14 es_nd_14 es_eq_14 eso_nd_14 eso_eq_14 frows_14 orows_14 f0_14 fs_14 o0_14 os_14 flen_14 olen_14
    rw [ceq_14]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 14 32 1000000000000000 1000000000 35772863 1000000000 41904 19633 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_14 ratTable_14 epNum_14 hc eps_bound_14 rat_bound_14 val_bound_14 N

private def es_15 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def eso_15 : List ℕ := [16, 18, 20, 22, 24, 26, 28, 30, 32]
private def frows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3]]
private def orows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_15 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3]]
private def epNum_15 : List ℕ := [29638831700, 33362303019, 37085774338, 40809245660, 44532716980, 48256188295, 51979659615, 55703130935, 59426602255, 63150073575, 66873544895, 73724732120, 92342088715, 109642244625, 121359736420]
private def ratTable_15 : List (List ℕ) := [[32000000000, 16000000000, 10666666667, 8000000000, 6400000000, 5333333334, 4571428572, 4000000000, 3555555556, 3200000000, 2909090910, 2666666667, 2461538462, 2285714286, 2133333334], [1587912088, 1494505495, 1411477412, 1337189127, 1270329671, 1209837782, 1154845155, 1104634496, 1058608059, 1016263737, 977176670, 940984941, 907378336, 876089428, 846886447], [606876994, 587912088, 570096571, 553329024, 537519624, 522588523, 508464509, 495083864, 482389406, 470329671, 458858215, 447933020, 437515973, 427572428, 418070819], [265647397, 259995324, 254578755, 249383270, 244395605, 239603534, 234995774, 230561891, 226292227, 222177823, 218210362, 214382110, 210685866, 207114919, 203663004], [92235634, 90747962, 89307518, 87912088, 86559595, 85248086, 83975726, 82740789, 81541647, 80376767, 79244699, 78144079, 77073612, 76032077, 75018316]]

private lemma es_nd_15 : es_15.Nodup := by decide
private lemma eso_nd_15 : eso_15.Nodup := by decide
private lemma es_eq_15 : es_15.toFinset = exponentsFast8 15 32 := by decide
private lemma eso_eq_15 : eso_15.toFinset = (exponentsFast8 15 32).erase 15 := by decide
private lemma f0_15 : frows_15[0]?.getD [] = mulRowBase (32 + 15) := by decide
private lemma fs_15 : ∀ n ∈ range 3, frows_15[n + 1]?.getD [] = mulRowStepFast es_15 (frows_15[n]?.getD []) := by decide
private lemma o0_15 : orows_15[0]?.getD [] = mulRowBase (32 + 15) := by decide
private lemma os_15 : ∀ n ∈ range 3, orows_15[n + 1]?.getD [] = mulRowStepFast eso_15 (orows_15[n]?.getD []) := by decide
private lemma flen_15 : ∀ n ∈ range 3, (frows_15[n]?.getD []).length = 32 + 15 + 1 := by decide
private lemma olen_15 : ∀ n ∈ range 3, (orows_15[n]?.getD []).length = 32 + 15 + 1 := by decide
private lemma ceq_15 : counts_15 = (List.range (3 + 1)).map (fun k => countsFromMulRows 15 32 k frows_15 orows_15) := by decide

private lemma eps_bound_15 : ∀ d : ℕ, d ∈ Icc 1 15 → min (epsilon8 ((15 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((15 : ℝ) / 32)) ≤ ((epNum_15[d - 1]?.getD 0 : ℕ) : ℝ) / (500000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (1 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[1 - 1]?.getD 0 = 29638831700 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (2 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[2 - 1]?.getD 0 = 33362303019 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (3 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[3 - 1]?.getD 0 = 37085774338 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (4 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[4 - 1]?.getD 0 = 40809245660 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (5 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[5 - 1]?.getD 0 = 44532716980 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (6 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[6 - 1]?.getD 0 = 48256188295 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (7 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[7 - 1]?.getD 0 = 51979659615 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 9 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (8 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[8 - 1]?.getD 0 = 55703130935 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (9 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[9 - 1]?.getD 0 = 59426602255 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (10 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[10 - 1]?.getD 0 = 63150073575 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (11 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 10 hv, show Nat.descFactorial 10 8 = 1814400 by decide,
      show epNum_15[11 - 1]?.getD 0 = 66873544895 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (12 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 9 hv, show Nat.descFactorial 9 8 = 362880 by decide,
      show epNum_15[12 - 1]?.getD 0 = 73724732120 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 32)) / ((15 : ℝ) / 32)) 8 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (13 : ℝ) / 32) 8 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 8 9 hv, show Nat.descFactorial 9 8 = 362880 by decide,
      show epNum_15[13 - 1]?.getD 0 = 92342088715 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 32)) / ((15 : ℝ) / 32)) 7 = 10 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (14 : ℝ) / 32) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 10 hv, show Nat.descFactorial 10 7 = 604800 by decide,
      show epNum_15[14 - 1]?.getD 0 = 109642244625 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (15 : ℝ) / 32)) / ((15 : ℝ) / 32)⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (15 : ℝ) / 32)) / ((15 : ℝ) / 32)) 7 = 9 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 32) (1 + (15 : ℝ) / 32) 7 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 7 9 hv, show Nat.descFactorial 9 7 = 181440 by decide,
      show epNum_15[15 - 1]?.getD 0 = 121359736420 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_15 : ∀ r : ℕ, r ∈ range ((K40 15 32 * 32) / (40 * 15) + 1) → ∀ d : ℕ, d ∈ Icc 1 15 → (K40 15 32 * 32 - 40 * r * 15) * 1000000000 ≤ ((ratTable_15[r]?.getD [])[d - 1]?.getD 0) * (K40 15 32 * (d + r * 15)) := by decide
private lemma val_bound_15 : ∀ N : ℕ, N ∈ range (dpNmax8 15 32 + 1) → 13104 * dpTermNat 15 32 N epNum_15 counts_15 ratTable_15 * 1000000000 ≤ 25649368 * 5723 * 500000000000000 * 1000000000 := by decide
lemma bound_15 (N : ℕ) :
    lamScale 15 32 * scaleSumK8 15 32 N (fun d => min (epsilon8 ((15 : ℝ) / 32) (1 + (d : ℝ) / 32)) (tailEpsilon8 ((15 : ℝ) / 32))) ≤ (25649368 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 15 32 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 15 32 ≤ (13104 : ℝ) / (5723 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((32 + 15) / 15), ∀ d ∈ Icc 1 15,
      (counts_15[k]?.getD [])[d - 1]?.getD 0 = E8_count 15 32 k d := by
    have hc' := countsFromMulRows_correct 15 32 3 es_15 eso_15 es_nd_15 es_eq_15 eso_nd_15 eso_eq_15 frows_15 orows_15 f0_15 fs_15 o0_15 os_15 flen_15 olen_15
    rw [ceq_15]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 15 32 500000000000000 1000000000 25649368 1000000000 13104 5723 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_15 ratTable_15 epNum_15 hc eps_bound_15 rat_bound_15 val_bound_15 N

end Erdos708H883Split.NumericL32
