import Erdos708.H883.Split.NumericDefs

open Finset BigOperators

namespace Erdos708H883Split.NumericL8
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private def es_8 : List ℕ := [8]
private def eso_8 : List ℕ := []
private def frows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def orows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_8 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1]]
private def epNum_8 : List ℕ := [54796862011, 65254278426, 75711694840, 86169111254, 96626527669, 117123063850, 169410145920, 221697227990]
private def ratTable_8 : List (List ℕ) := [[8000000000, 4000000000, 2666666667, 2000000000, 1600000000, 1333333334, 1142857143, 1000000000], [711111112, 640000000, 581818182, 533333334, 492307693, 457142858, 426666667, 400000000], [282352942, 266666667, 252631579, 240000000, 228571429, 218181819, 208695653, 200000000], [128000000, 123076924, 118518519, 114285715, 110344828, 106666667, 103225807, 100000000], [48484849, 47058824, 45714286, 44444445, 43243244, 42105264, 41025642, 40000000], [0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_8 : es_8.Nodup := by decide
private lemma eso_nd_8 : eso_8.Nodup := by decide
private lemma es_eq_8 : es_8.toFinset = exponentsFast8 8 8 := by decide
private lemma eso_eq_8 : eso_8.toFinset = (exponentsFast8 8 8).erase 8 := by decide
private lemma f0_8 : frows_8[0]?.getD [] = mulRowBase (8 + 8) := by decide
private lemma fs_8 : ∀ n ∈ range 2, frows_8[n + 1]?.getD [] = mulRowStepFast es_8 (frows_8[n]?.getD []) := by decide
private lemma o0_8 : orows_8[0]?.getD [] = mulRowBase (8 + 8) := by decide
private lemma os_8 : ∀ n ∈ range 2, orows_8[n + 1]?.getD [] = mulRowStepFast eso_8 (orows_8[n]?.getD []) := by decide
private lemma flen_8 : ∀ n ∈ range 2, (frows_8[n]?.getD []).length = 8 + 8 + 1 := by decide
private lemma olen_8 : ∀ n ∈ range 2, (orows_8[n]?.getD []).length = 8 + 8 + 1 := by decide
private lemma ceq_8 : counts_8 = (List.range (2 + 1)).map (fun k => countsFromMulRows 8 8 k frows_8 orows_8) := by decide

private lemma eps_bound_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 8) (1 + (d : ℝ) / 8)) (tailEpsilon8 ((8 : ℝ) / 8)) ≤ ((epNum_8[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (1 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_8[1 - 1]?.getD 0 = 54796862011 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (2 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_8[2 - 1]?.getD 0 = 65254278426 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 4 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (3 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_8[3 - 1]?.getD 0 = 75711694840 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (4 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_8[4 - 1]?.getD 0 = 86169111254 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 5 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (5 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 5 hv, show Nat.descFactorial 5 4 = 120 by decide,
      show epNum_8[5 - 1]?.getD 0 = 96626527669 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 4 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (6 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 4 hv, show Nat.descFactorial 4 4 = 24 by decide,
      show epNum_8[6 - 1]?.getD 0 = 117123063850 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 4 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (7 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 4 hv, show Nat.descFactorial 4 4 = 24 by decide,
      show epNum_8[7 - 1]?.getD 0 = 169410145920 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 8)) / ((8 : ℝ) / 8)⌋₊ = 3 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 8)) / ((8 : ℝ) / 8)) 4 = 4 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 8) (1 + (8 : ℝ) / 8) 4 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 4 4 hv, show Nat.descFactorial 4 4 = 24 by decide,
      show epNum_8[8 - 1]?.getD 0 = 221697227990 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_8 : ∀ r : ℕ, r ∈ range ((K40 8 8 * 8) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 8 * 8 - 40 * r * 8) * 1000000000 ≤ ((ratTable_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 8 * (d + r * 8)) := by decide
private lemma val_bound_8 : ∀ N : ℕ, N ∈ range (dpNmax8 8 8 + 1) → 17280 * dpTermNat 8 8 N epNum_8 counts_8 ratTable_8 * 1000000000 ≤ 40823317 * 11261 * 10000000000000 * 1000000000 := by decide
lemma bound_8 (N : ℕ) :
    lamScale 8 8 * scaleSumK8 8 8 N (fun d => min (epsilon8 ((8 : ℝ) / 8) (1 + (d : ℝ) / 8)) (tailEpsilon8 ((8 : ℝ) / 8))) ≤ (40823317 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 8 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 8 ≤ (17280 : ℝ) / (11261 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((8 + 8) / 8), ∀ d ∈ Icc 1 8,
      (counts_8[k]?.getD [])[d - 1]?.getD 0 = E8_count 8 8 k d := by
    have hc' := countsFromMulRows_correct 8 8 2 es_8 eso_8 es_nd_8 es_eq_8 eso_nd_8 eso_eq_8 frows_8 orows_8 f0_8 fs_8 o0_8 os_8 flen_8 olen_8
    rw [ceq_8]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 8 8 10000000000000 1000000000 40823317 1000000000 17280 11261 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_8 ratTable_8 epNum_8 hc eps_bound_8 rat_bound_8 val_bound_8 N

end Erdos708H883Split.NumericL8
