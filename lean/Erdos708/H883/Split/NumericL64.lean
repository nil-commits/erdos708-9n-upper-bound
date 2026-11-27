import Erdos708.H883.Split.NumericDefs

open Finset BigOperators

namespace Erdos708H883Split.NumericL64
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private def es_8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_8 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 10, 8, 11, 8, 12, 8, 13, 8, 12, 6, 13, 6, 12, 4, 13, 4, 12, 4, 13, 4, 12, 4, 13, 4, 12, 4, 13, 4, 12, 4, 13, 4, 12, 4, 14, 4, 12, 4, 15], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 52, 60, 66, 73, 78, 84, 88, 93, 96, 103, 105, 114, 115, 126, 126, 139, 138, 150, 144, 159, 150, 166, 150, 171, 150, 174, 150, 181, 150, 186, 150, 195, 150, 202, 150, 210, 150, 216, 150, 223], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 216, 274, 336, 403, 472, 544, 616, 689, 760, 836, 908, 989, 1064, 1152, 1232, 1329, 1416, 1520, 1604, 1713, 1792, 1904, 1968, 2081, 2128, 2240, 2272, 2394, 2408, 2540, 2536, 2691], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 330, 495, 710, 981, 1310, 1700, 2150, 2660, 3226, 3845, 4510, 5225, 5980, 6786, 7630, 8530, 9470, 10475, 11526, 12650, 13810, 15050, 16310, 17656, 18990, 20415], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 792, 1287, 1996, 2973, 4272, 5948, 8052, 10632, 13728, 17373, 21588, 26398, 31812, 37854, 44528, 51864, 59868, 68583], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 3003, 4998, 7966, 12222, 18130, 26096, 36562, 49994, 66871], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 36, 120, 330, 792, 1716, 3432, 6435], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def orows_8 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 8, 8, 9, 8, 10, 8, 11, 8, 12, 6, 11, 6, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 12, 4, 12, 4, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 42, 49, 54, 60, 64, 69, 72, 76, 81, 84, 91, 93, 102, 103, 114, 114, 126, 123, 132, 130, 138, 135, 138, 138, 138, 145, 138, 150, 138, 159, 138, 166, 138, 174, 138, 180, 138, 187], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 161, 208, 258, 312, 367, 424, 480, 536, 595, 652, 716, 776, 847, 912, 992, 1064, 1151, 1228, 1312, 1392, 1471, 1552, 1616, 1696, 1744, 1832, 1868, 1960, 1985], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 330, 490, 695, 946, 1245, 1590, 1980, 2410, 2876, 3380, 3915, 4490, 5095, 5746, 6430, 7170, 7950, 8790, 9676, 10610, 11595], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 792, 1281, 1972, 2907, 4128, 5672, 7572, 9852, 12528, 15618, 19128, 23077], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 2996, 4963], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_8 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 2], [12, 36, 12, 36, 12, 36, 12, 36], [576, 624, 576, 650, 576, 672, 576, 706], [5780, 6220, 6640, 7100, 7520, 7980, 8380, 8820], [17460, 20726, 24240, 28002, 32000, 36246, 40740, 45506], [4970, 7882, 12012, 17668, 25172, 34846, 46998, 61908], [8, 36, 120, 330, 792, 1716, 3432, 6434], [0, 0, 0, 0, 0, 0, 0, 1]]
private def epNum_8 : List ℕ := [9830539049, 13197162011, 16563784972, 19930407934, 23297030896, 26663653858, 30030276819, 33396899781]
private def ratTable_8 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000], [6400000000, 5760000000, 5236363637, 4800000000, 4430769231, 4114285715, 3840000000, 3600000000], [3011764706, 2844444445, 2694736843, 2560000000, 2438095239, 2327272728, 2226086957, 2133333334], [1792000000, 1723076924, 1659259260, 1600000000, 1544827587, 1493333334, 1445161291, 1400000000], [1163636364, 1129411765, 1097142858, 1066666667, 1037837838, 1010526316, 984615385, 960000000], [780487805, 761904762, 744186047, 727272728, 711111112, 695652174, 680851064, 666666667], [522448980, 512000000, 501960785, 492307693, 483018868, 474074075, 465454546, 457142858], [336842106, 331034483, 325423729, 320000000, 314754099, 309677420, 304761905, 300000000], [196923077, 193939394, 191044777, 188235295, 185507247, 182857143, 180281691, 177777778], [87671233, 86486487, 85333334, 84210527, 83116884, 82051283, 81012659, 80000000], [0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_8 : es_8.Nodup := by decide
private lemma eso_nd_8 : eso_8.Nodup := by decide
private lemma es_eq_8 : es_8.toFinset = exponentsFast8 8 64 := by decide
private lemma eso_eq_8 : eso_8.toFinset = (exponentsFast8 8 64).erase 8 := by decide
private lemma f0_8 : frows_8[0]?.getD [] = mulRowBase (64 + 8) := by decide
private lemma fs_8 : ∀ n ∈ range 9, frows_8[n + 1]?.getD [] = mulRowStepFast es_8 (frows_8[n]?.getD []) := by decide
private lemma o0_8 : orows_8[0]?.getD [] = mulRowBase (64 + 8) := by decide
private lemma os_8 : ∀ n ∈ range 9, orows_8[n + 1]?.getD [] = mulRowStepFast eso_8 (orows_8[n]?.getD []) := by decide
private lemma flen_8 : ∀ n ∈ range 9, (frows_8[n]?.getD []).length = 64 + 8 + 1 := by decide
private lemma olen_8 : ∀ n ∈ range 9, (orows_8[n]?.getD []).length = 64 + 8 + 1 := by decide
private lemma ceq_8 : counts_8 = (List.range (9 + 1)).map (fun k => countsFromMulRows 8 64 k frows_8 orows_8) := by decide

private lemma eps_bound_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((8 : ℝ) / 64)) ≤ ((epNum_8[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (1 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[1 - 1]?.getD 0 = 9830539049 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (2 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[2 - 1]?.getD 0 = 13197162011 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (3 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[3 - 1]?.getD 0 = 16563784972 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (4 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[4 - 1]?.getD 0 = 19930407934 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (5 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[5 - 1]?.getD 0 = 23297030896 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 35 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (6 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[6 - 1]?.getD 0 = 26663653858 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 34 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (7 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[7 - 1]?.getD 0 = 30030276819 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((8 : ℝ) / 64)⌋₊ = 34 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((8 : ℝ) / 64)) 28 = 36 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 64) (1 + (8 : ℝ) / 64) 28 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 28 36 hv, show Nat.descFactorial 36 28 = 9226024969987629401488081551360000000 by decide,
      show epNum_8[8 - 1]?.getD 0 = 33396899781 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_8 : ∀ r : ℕ, r ∈ range ((K40 8 64 * 64) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 64 * 64 - 40 * r * 8) * 1000000000 ≤ ((ratTable_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 64 * (d + r * 8)) := by decide
private lemma val_bound_8 : ∀ N : ℕ, N ∈ range (dpNmax8 8 64 + 1) → 4320 * dpTermNat 8 64 N epNum_8 counts_8 ratTable_8 * 1000000000 ≤ 678133 * 637 * 100000000000000000000000 * 1000000000 := by decide
lemma bound_8 (N : ℕ) :
    lamScale 8 64 * scaleSumK8 8 64 N (fun d => min (epsilon8 ((8 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((8 : ℝ) / 64))) ≤ (678133 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 64 ≤ (4320 : ℝ) / (637 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 8) / 8), ∀ d ∈ Icc 1 8,
      (counts_8[k]?.getD [])[d - 1]?.getD 0 = E8_count 8 64 k d := by
    have hc' := countsFromMulRows_correct 8 64 9 es_8 eso_8 es_nd_8 es_eq_8 eso_nd_8 eso_eq_8 frows_8 orows_8 f0_8 fs_8 o0_8 os_8 flen_8 olen_8
    rw [ceq_8]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 8 64 100000000000000000000000 1000000000 678133 1000000000 4320 637 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_8 ratTable_8 epNum_8 hc eps_bound_8 rat_bound_8 val_bound_8 N

private def es_9 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_9 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 8, 8, 9, 8, 10, 8, 11, 8, 12, 6, 11, 6, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 11, 4, 12, 4, 12, 4, 12, 4, 13, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 42, 49, 54, 60, 64, 69, 72, 76, 81, 84, 91, 93, 102, 103, 114, 114, 126, 123, 132, 130, 138, 135, 138, 138, 138, 145, 138, 150, 138, 159, 138, 166, 138, 174, 138, 180, 138, 187, 138], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 161, 208, 258, 312, 367, 424, 480, 536, 595, 652, 716, 776, 847, 912, 992, 1064, 1151, 1228, 1312, 1392, 1471, 1552, 1616, 1696, 1744, 1832, 1868, 1960, 1985, 2088], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 330, 490, 695, 946, 1245, 1590, 1980, 2410, 2876, 3380, 3915, 4490, 5095, 5746, 6430, 7170, 7950, 8790, 9676, 10610, 11595, 12610], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 792, 1281, 1972, 2907, 4128, 5672, 7572, 9852, 12528, 15618, 19128, 23077, 27468], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 2996, 4963, 7854], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8]]
private def orows_9 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 6, 7, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 6, 12, 6, 11, 4, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 12, 2, 12, 4, 13, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 33, 39, 43, 48, 51, 55, 57, 63, 64, 72, 72, 82, 81, 93, 90, 105, 99, 115, 102, 123, 105, 129, 102, 133, 105, 141, 102, 147, 105, 157, 102, 162, 105, 171, 102, 175, 105], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 116, 153, 192, 234, 276, 319, 360, 406, 448, 499, 544, 602, 652, 719, 772, 850, 904, 991, 1036, 1130, 1164, 1264, 1276, 1382, 1380, 1505, 1476], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 325, 475, 660, 881, 1135, 1420, 1730, 2070, 2431, 2825, 3240, 3695, 4175, 4706, 5260, 5880, 6515], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 786, 1257, 1906, 2763, 3852, 5192, 6792], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 28, 84], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_9 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 2, 0, 0, 0, 2], [33, 9, 36, 12, 33, 9, 36, 12, 33], [516, 486, 532, 480, 556, 486, 580, 480, 612], [3315, 3605, 3930, 4255, 4615, 4970, 5350, 5715, 6095], [3876, 5210, 6786, 8595, 10622, 12855, 15276, 17885, 20676], [28, 84, 210, 462, 924, 1715, 2989, 4935, 7770], [0, 0, 0, 0, 0, 0, 0, 1, 8]]
private def epNum_9 : List ℕ := [17803115085, 23900072305, 29997029526, 36093986746, 42190943967, 48287901187, 54384858408, 60481815628, 66578772849]
private def ratTable_9 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112], [5733333334, 5212121213, 4777777778, 4410256411, 4095238096, 3822222223, 3583333334, 3372549020, 3185185186], [2666666667, 2533333334, 2412698413, 2303030304, 2202898551, 2111111112, 2026666667, 1948717949, 1876543210], [1571428572, 1517241380, 1466666667, 1419354839, 1375000000, 1333333334, 1294117648, 1257142858, 1222222223], [1009009010, 982456141, 957264958, 933333334, 910569106, 888888889, 868217055, 848484849, 829629630], [666666667, 652482270, 638888889, 625850341, 613333334, 601307190, 589743590, 578616353, 567901235], [436363637, 428571429, 421052632, 413793104, 406779662, 400000000, 393442623, 387096775, 380952381], [270833334, 266666667, 262626263, 258706468, 254901961, 251207730, 247619048, 244131456, 240740741], [146118722, 144144145, 142222223, 140350878, 138528139, 136752137, 135021098, 133333334, 131687243], [48780488, 48192772, 47619048, 47058824, 46511628, 45977012, 45454546, 44943821, 44444445]]

private lemma es_nd_9 : es_9.Nodup := by decide
private lemma eso_nd_9 : eso_9.Nodup := by decide
private lemma es_eq_9 : es_9.toFinset = exponentsFast8 9 64 := by decide
private lemma eso_eq_9 : eso_9.toFinset = (exponentsFast8 9 64).erase 9 := by decide
private lemma f0_9 : frows_9[0]?.getD [] = mulRowBase (64 + 9) := by decide
private lemma fs_9 : ∀ n ∈ range 8, frows_9[n + 1]?.getD [] = mulRowStepFast es_9 (frows_9[n]?.getD []) := by decide
private lemma o0_9 : orows_9[0]?.getD [] = mulRowBase (64 + 9) := by decide
private lemma os_9 : ∀ n ∈ range 8, orows_9[n + 1]?.getD [] = mulRowStepFast eso_9 (orows_9[n]?.getD []) := by decide
private lemma flen_9 : ∀ n ∈ range 8, (frows_9[n]?.getD []).length = 64 + 9 + 1 := by decide
private lemma olen_9 : ∀ n ∈ range 8, (orows_9[n]?.getD []).length = 64 + 9 + 1 := by decide
private lemma ceq_9 : counts_9 = (List.range (8 + 1)).map (fun k => countsFromMulRows 9 64 k frows_9 orows_9) := by decide

private lemma eps_bound_9 : ∀ d : ℕ, d ∈ Icc 1 9 → min (epsilon8 ((9 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((9 : ℝ) / 64)) ≤ ((epNum_9[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (1 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[1 - 1]?.getD 0 = 17803115085 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (2 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[2 - 1]?.getD 0 = 23900072305 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (3 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[3 - 1]?.getD 0 = 29997029526 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (4 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[4 - 1]?.getD 0 = 36093986746 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (5 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[5 - 1]?.getD 0 = 42190943967 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (6 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[6 - 1]?.getD 0 = 48287901187 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 31 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (7 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[7 - 1]?.getD 0 = 54384858408 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 30 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (8 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[8 - 1]?.getD 0 = 60481815628 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((9 : ℝ) / 64)⌋₊ = 30 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((9 : ℝ) / 64)) 25 = 32 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 64) (1 + (9 : ℝ) / 64) 25 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 25 32 hv, show Nat.descFactorial 32 25 = 52208499391605859160162304000000 by decide,
      show epNum_9[9 - 1]?.getD 0 = 66578772849 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_9 : ∀ r : ℕ, r ∈ range ((K40 9 64 * 64) / (40 * 9) + 1) → ∀ d : ℕ, d ∈ Icc 1 9 → (K40 9 64 * 64 - 40 * r * 9) * 1000000000 ≤ ((ratTable_9[r]?.getD [])[d - 1]?.getD 0) * (K40 9 64 * (d + r * 9)) := by decide
private lemma val_bound_9 : ∀ N : ℕ, N ∈ range (dpNmax8 9 64 + 1) → 7776 * dpTermNat 9 64 N epNum_9 counts_9 ratTable_9 * 1000000000 ≤ 1630879 * 1547 * 10000000000000000000000 * 1000000000 := by decide
lemma bound_9 (N : ℕ) :
    lamScale 9 64 * scaleSumK8 9 64 N (fun d => min (epsilon8 ((9 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((9 : ℝ) / 64))) ≤ (1630879 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 9 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 9 64 ≤ (7776 : ℝ) / (1547 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 9) / 9), ∀ d ∈ Icc 1 9,
      (counts_9[k]?.getD [])[d - 1]?.getD 0 = E8_count 9 64 k d := by
    have hc' := countsFromMulRows_correct 9 64 8 es_9 eso_9 es_nd_9 es_eq_9 eso_nd_9 eso_eq_9 frows_9 orows_9 f0_9 fs_9 o0_9 os_9 flen_9 olen_9
    rw [ceq_9]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 9 64 10000000000000000000000 1000000000 1630879 1000000000 7776 1547 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_9 ratTable_9 epNum_9 hc eps_bound_9 rat_bound_9 val_bound_9 N

private def es_10 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_10 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 6, 7, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 6, 12, 6, 11, 4, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 11, 2, 12, 4, 12, 2, 12, 4, 13, 2, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 33, 39, 43, 48, 51, 55, 57, 63, 64, 72, 72, 82, 81, 93, 90, 105, 99, 115, 102, 123, 105, 129, 102, 133, 105, 141, 102, 147, 105, 157, 102, 162, 105, 171, 102, 175, 105, 183], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 116, 153, 192, 234, 276, 319, 360, 406, 448, 499, 544, 602, 652, 719, 772, 850, 904, 991, 1036, 1130, 1164, 1264, 1276, 1382, 1380, 1505, 1476, 1622], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 325, 475, 660, 881, 1135, 1420, 1730, 2070, 2431, 2825, 3240, 3695, 4175, 4706, 5260, 5880, 6515, 7230], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 786, 1257, 1906, 2763, 3852, 5192, 6792, 8667], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 28, 84, 210]]
private def orows_10 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 4, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 12, 2, 10, 4, 13, 2, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 25, 30, 33, 37, 39, 42, 46, 48, 54, 55, 63, 63, 72, 72, 81, 82, 90, 90, 93, 96, 96, 100, 93, 108, 96, 114, 93, 124, 96, 129, 93, 138, 96, 142, 93, 150], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 80, 108, 137, 168, 198, 228, 261, 292, 330, 364, 409, 448, 498, 544, 597, 652, 706, 768, 814, 880, 918, 984, 1007, 1080, 1102], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 205, 310, 440, 595, 771, 965, 1180, 1410, 1665, 1936, 2240, 2565, 2925, 3315], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 456, 762, 1191], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_10 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [12, 33, 6, 33, 12, 33, 6, 33, 12, 33], [384, 424, 396, 450, 396, 464, 396, 498, 396, 520], [1660, 1860, 2060, 2285, 2510, 2770, 3020, 3315, 3590, 3915], [252, 461, 780, 1236, 1850, 2637, 3600, 4736, 6030, 7476], [0, 0, 0, 0, 0, 1, 7, 28, 84, 210]]
private def epNum_10 : List ℕ := [22308383817, 26842608170, 31376832523, 35911056876, 40445281229, 44979505582, 49513729934, 54047954287, 63993019701, 80460585279]
private def ratTable_10 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000], [5180223286, 4748538012, 4383265857, 4070175439, 3798830410, 3561403509, 3351909185, 3165692008, 2999076639, 2849122808], [2379281538, 2271132377, 2172387491, 2081871346, 1998596492, 1921727396, 1850552307, 1784461153, 1722928010, 1665497077], [1385398982, 1342105264, 1301435407, 1263157895, 1227067670, 1192982457, 1160739688, 1130193906, 1101214575, 1073684211], [876337185, 855472014, 835577316, 816586922, 798440546, 781083143, 764464353, 748538012, 733261726, 718596492], [566907465, 556005399, 545514731, 535412606, 525677831, 516290727, 507232995, 498487599, 490038656, 481871346], [358930113, 353140917, 347535506, 342105264, 336842106, 331738438, 326787118, 321981425, 317315027, 312781955], [209537930, 206627681, 203797165, 201043149, 198362574, 195752540, 193210299, 190733244, 188318899, 185964913], [97032706, 95849380, 94694568, 93567252, 92466461, 91391269, 90340795, 89314195, 88310665, 87329435], [9253904, 9153319, 9054896, 8958567, 8864266, 8771930, 8681498, 8592911, 8506114, 8421053]]

private lemma es_nd_10 : es_10.Nodup := by decide
private lemma eso_nd_10 : eso_10.Nodup := by decide
private lemma es_eq_10 : es_10.toFinset = exponentsFast8 10 64 := by decide
private lemma eso_eq_10 : eso_10.toFinset = (exponentsFast8 10 64).erase 10 := by decide
private lemma f0_10 : frows_10[0]?.getD [] = mulRowBase (64 + 10) := by decide
private lemma fs_10 : ∀ n ∈ range 7, frows_10[n + 1]?.getD [] = mulRowStepFast es_10 (frows_10[n]?.getD []) := by decide
private lemma o0_10 : orows_10[0]?.getD [] = mulRowBase (64 + 10) := by decide
private lemma os_10 : ∀ n ∈ range 7, orows_10[n + 1]?.getD [] = mulRowStepFast eso_10 (orows_10[n]?.getD []) := by decide
private lemma flen_10 : ∀ n ∈ range 7, (frows_10[n]?.getD []).length = 64 + 10 + 1 := by decide
private lemma olen_10 : ∀ n ∈ range 7, (orows_10[n]?.getD []).length = 64 + 10 + 1 := by decide
private lemma ceq_10 : counts_10 = (List.range (7 + 1)).map (fun k => countsFromMulRows 10 64 k frows_10 orows_10) := by decide

private lemma eps_bound_10 : ∀ d : ℕ, d ∈ Icc 1 10 → min (epsilon8 ((10 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((10 : ℝ) / 64)) ≤ ((epNum_10[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (1 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[1 - 1]?.getD 0 = 22308383817 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (2 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[2 - 1]?.getD 0 = 26842608170 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (3 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[3 - 1]?.getD 0 = 31376832523 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (4 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[4 - 1]?.getD 0 = 35911056876 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (5 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[5 - 1]?.getD 0 = 40445281229 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 28 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (6 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[6 - 1]?.getD 0 = 44979505582 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 27 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (7 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[7 - 1]?.getD 0 = 49513729934 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 27 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 29 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (8 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 29 hv, show Nat.descFactorial 29 23 = 12280224991305141603532800000 by decide,
      show epNum_10[8 - 1]?.getD 0 = 54047954287 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 27 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((10 : ℝ) / 64)) 23 = 28 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (9 : ℝ) / 64) 23 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 23 28 hv, show Nat.descFactorial 28 23 = 2540736205097615504179200000 by decide,
      show epNum_10[9 - 1]?.getD 0 = 63993019701 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((10 : ℝ) / 64)⌋₊ = 27 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((10 : ℝ) / 64)) 22 = 28 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 64) (1 + (10 : ℝ) / 64) 22 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 22 28 hv, show Nat.descFactorial 28 22 = 423456034182935917363200000 by decide,
      show epNum_10[10 - 1]?.getD 0 = 80460585279 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_10 : ∀ r : ℕ, r ∈ range ((K40 10 64 * 64) / (40 * 10) + 1) → ∀ d : ℕ, d ∈ Icc 1 10 → (K40 10 64 * 64 - 40 * r * 10) * 1000000000 ≤ ((ratTable_10[r]?.getD [])[d - 1]?.getD 0) * (K40 10 64 * (d + r * 10)) := by decide
private lemma val_bound_10 : ∀ N : ℕ, N ∈ range (dpNmax8 10 64 + 1) → 24624 * dpTermNat 10 64 N epNum_10 counts_10 ratTable_10 * 1000000000 ≤ 3130642 * 5713 * 1000000000000000000000 * 1000000000 := by decide
lemma bound_10 (N : ℕ) :
    lamScale 10 64 * scaleSumK8 10 64 N (fun d => min (epsilon8 ((10 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((10 : ℝ) / 64))) ≤ (3130642 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 10 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 10 64 ≤ (24624 : ℝ) / (5713 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 10) / 10), ∀ d ∈ Icc 1 10,
      (counts_10[k]?.getD [])[d - 1]?.getD 0 = E8_count 10 64 k d := by
    have hc' := countsFromMulRows_correct 10 64 7 es_10 eso_10 es_nd_10 es_eq_10 eso_nd_10 eso_eq_10 frows_10 orows_10 f0_10 fs_10 o0_10 os_10 flen_10 olen_10
    rw [ceq_10]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 10 64 1000000000000000000000 1000000000 3130642 1000000000 24624 5713 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_10 ratTable_10 epNum_10 hc eps_bound_10 rat_bound_10 val_bound_10 N

private def es_11 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_11 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6, 7, 6, 8, 6, 9, 6, 10, 6, 11, 4, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 11, 2, 10, 4, 12, 2, 10, 4, 13, 2, 10, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 25, 30, 33, 37, 39, 42, 46, 48, 54, 55, 63, 63, 72, 72, 81, 82, 90, 90, 93, 96, 96, 100, 93, 108, 96, 114, 93, 124, 96, 129, 93, 138, 96, 142, 93, 150, 96], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 56, 80, 108, 137, 168, 198, 228, 261, 292, 330, 364, 409, 448, 498, 544, 597, 652, 706, 768, 814, 880, 918, 984, 1007, 1080, 1102, 1176], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 205, 310, 440, 595, 771, 965, 1180, 1410, 1665, 1936, 2240, 2565, 2925, 3315, 3736], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 456, 762, 1191, 1762]]
private def orows_11 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 4, 5, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 4, 11, 4, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 12, 2, 10, 2, 13, 2, 10, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 18, 22, 24, 27, 28, 33, 33, 40, 39, 48, 45, 57, 51, 67, 57, 78, 63, 87, 63, 94, 63, 99, 63, 108, 63, 115, 63, 123, 63, 129, 63, 136, 63, 141, 63], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 52, 72, 92, 113, 132, 156, 176, 205, 228, 264, 288, 333, 356, 412, 432, 502, 516, 600, 596, 695, 668, 784, 732], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 121, 190, 275, 375, 485, 611, 745, 900, 1065, 1260, 1461], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56]]
private def counts_11 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [30, 9, 33, 6, 30, 9, 33, 6, 30, 9, 33], [296, 294, 336, 312, 364, 318, 388, 312, 412, 318, 444], [650, 775, 905, 1035, 1180, 1325, 1495, 1665, 1860, 2055, 2275], [0, 1, 6, 21, 56, 126, 252, 455, 756, 1170, 1706]]
private def epNum_11 : List ℕ := [14026234105, 15202931597, 16875012993, 21384714741, 26839999114, 32295283487, 37750567860, 43205852232, 48661136605, 54116420978, 59571705350]
private def ratTable_11 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000, 5818181819], [4701149426, 4339522547, 4029556651, 3760919541, 3525862069, 3318458418, 3134099617, 2969147006, 2820689656, 2686371101, 2564263323], [2122938531, 2034482759, 1953103449, 1877984085, 1808429119, 1743842365, 1683709870, 1627586207, 1575083427, 1525862069, 1479623825], [1212981745, 1178325124, 1145593870, 1114631874, 1085299456, 1057471265, 1031034483, 1005887301, 981937603, 959101845, 937304076], [747892721, 731634183, 716067499, 701149426, 686840254, 673103449, 659905342, 647214855, 635003254, 623243934, 611912226], [465517242, 457350273, 449464923, 441846874, 434482759, 427360091, 420467186, 413793104, 407327587, 401061008, 394984327], [275862069, 271805274, 267866067, 264039409, 260320544, 256704981, 253188475, 249767009, 246436782, 243194193, 240035827], [139699382, 137931035, 136206897, 134525330, 132884778, 131283756, 129720854, 128194727, 126704090, 125247721, 123824452], [37194886, 36781610, 36377416, 35982009, 35595106, 35216435, 34845736, 34482759, 34127267, 33779029, 33437827]]

private lemma es_nd_11 : es_11.Nodup := by decide
private lemma eso_nd_11 : eso_11.Nodup := by decide
private lemma es_eq_11 : es_11.toFinset = exponentsFast8 11 64 := by decide
private lemma eso_eq_11 : eso_11.toFinset = (exponentsFast8 11 64).erase 11 := by decide
private lemma f0_11 : frows_11[0]?.getD [] = mulRowBase (64 + 11) := by decide
private lemma fs_11 : ∀ n ∈ range 6, frows_11[n + 1]?.getD [] = mulRowStepFast es_11 (frows_11[n]?.getD []) := by decide
private lemma o0_11 : orows_11[0]?.getD [] = mulRowBase (64 + 11) := by decide
private lemma os_11 : ∀ n ∈ range 6, orows_11[n + 1]?.getD [] = mulRowStepFast eso_11 (orows_11[n]?.getD []) := by decide
private lemma flen_11 : ∀ n ∈ range 6, (frows_11[n]?.getD []).length = 64 + 11 + 1 := by decide
private lemma olen_11 : ∀ n ∈ range 6, (orows_11[n]?.getD []).length = 64 + 11 + 1 := by decide
private lemma ceq_11 : counts_11 = (List.range (6 + 1)).map (fun k => countsFromMulRows 11 64 k frows_11 orows_11) := by decide

private lemma eps_bound_11 : ∀ d : ℕ, d ∈ Icc 1 11 → min (epsilon8 ((11 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((11 : ℝ) / 64)) ≤ ((epNum_11[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((11 : ℝ) / 64)) 22 = 27 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (1 : ℝ) / 64) 22 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 22 27 hv, show Nat.descFactorial 27 22 = 90740578753486268006400000 by decide,
      show epNum_11[1 - 1]?.getD 0 = 14026234105 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((11 : ℝ) / 64)) 22 = 27 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (2 : ℝ) / 64) 22 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 22 27 hv, show Nat.descFactorial 27 22 = 90740578753486268006400000 by decide,
      show epNum_11[2 - 1]?.getD 0 = 15202931597 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 27 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (3 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 27 hv, show Nat.descFactorial 27 21 = 15123429792247711334400000 by decide,
      show epNum_11[3 - 1]?.getD 0 = 16875012993 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (4 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[4 - 1]?.getD 0 = 21384714741 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (5 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[5 - 1]?.getD 0 = 26839999114 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (6 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[6 - 1]?.getD 0 = 32295283487 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (7 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[7 - 1]?.getD 0 = 37750567860 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (8 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[8 - 1]?.getD 0 = 43205852232 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (9 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[9 - 1]?.getD 0 = 48661136605 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (10 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[10 - 1]?.getD 0 = 54116420978 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 64)) / ((11 : ℝ) / 64)⌋₊ = 25 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 64)) / ((11 : ℝ) / 64)) 21 = 26 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 64) (1 + (11 : ℝ) / 64) 21 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 21 26 hv, show Nat.descFactorial 26 21 = 3360762176055046963200000 by decide,
      show epNum_11[11 - 1]?.getD 0 = 59571705350 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_11 : ∀ r : ℕ, r ∈ range ((K40 11 64 * 64) / (40 * 11) + 1) → ∀ d : ℕ, d ∈ Icc 1 11 → (K40 11 64 * 64 - 40 * r * 11) * 1000000000 ≤ ((ratTable_11[r]?.getD [])[d - 1]?.getD 0) * (K40 11 64 * (d + r * 11)) := by decide
private lemma val_bound_11 : ∀ N : ℕ, N ∈ range (dpNmax8 11 64 + 1) → 25056 * dpTermNat 11 64 N epNum_11 counts_11 ratTable_11 * 1000000000 ≤ 4937332 * 6017 * 100000000000000000000 * 1000000000 := by decide
lemma bound_11 (N : ℕ) :
    lamScale 11 64 * scaleSumK8 11 64 N (fun d => min (epsilon8 ((11 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((11 : ℝ) / 64))) ≤ (4937332 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 11 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 11 64 ≤ (25056 : ℝ) / (6017 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 11) / 11), ∀ d ∈ Icc 1 11,
      (counts_11[k]?.getD [])[d - 1]?.getD 0 = E8_count 11 64 k d := by
    have hc' := countsFromMulRows_correct 11 64 6 es_11 eso_11 es_nd_11 es_eq_11 eso_nd_11 eso_eq_11 frows_11 orows_11 f0_11 fs_11 o0_11 os_11 flen_11 olen_11
    rw [ceq_11]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 11 64 100000000000000000000 1000000000 4937332 1000000000 25056 6017 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_11 ratTable_11 epNum_11 hc eps_bound_11 rat_bound_11 val_bound_11 N

private def es_12 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_12 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 4, 5, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 4, 11, 4, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 11, 2, 10, 2, 12, 2, 10, 2, 13, 2, 10, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 18, 22, 24, 27, 28, 33, 33, 40, 39, 48, 45, 57, 51, 67, 57, 78, 63, 87, 63, 94, 63, 99, 63, 108, 63, 115, 63, 123, 63, 129, 63, 136, 63, 141, 63, 147], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 35, 52, 72, 92, 113, 132, 156, 176, 205, 228, 264, 288, 333, 356, 412, 432, 502, 516, 600, 596, 695, 668, 784, 732, 880], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 70, 121, 190, 275, 375, 485, 611, 745, 900, 1065, 1260, 1461, 1705], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126]]
private def orows_12 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 3, 4, 3, 4, 4, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 10, 2, 10, 2, 11, 2, 10, 2, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 12, 15, 16, 18, 21, 22, 27, 27, 33, 33, 39, 40, 45, 48, 51, 57, 57, 64, 57, 69, 57, 78, 57, 85, 57, 93, 57, 99, 57, 106, 57, 111, 57, 117], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 31, 44, 56, 68, 83, 96, 116, 132, 155, 176, 200, 228, 252, 288, 312, 356, 381, 428, 448, 492, 510], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 65, 106, 155, 210, 275, 345, 431, 525], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_12 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [6, 30, 6, 30, 6, 30, 6, 30, 6, 30, 6, 30], [180, 212, 204, 250, 228, 288, 240, 314, 240, 336, 240, 370], [120, 185, 260, 340, 420, 505, 590, 690, 790, 915, 1030, 1180], [0, 0, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126]]
private def epNum_12 : List ℕ := [63764234479, 78453399330, 98467021608, 118480643885, 138494266163, 158507888450, 178521510720, 198535133000, 218548755280, 238562377560, 258575999830, 278589622110]
private def ratTable_12 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000, 5818181819, 5333333334], [4307692308, 4000000000, 3733333334, 3500000000, 3294117648, 3111111112, 2947368422, 2800000000, 2666666667, 2545454546, 2434782609, 2333333334], [1920000000, 1846153847, 1777777778, 1714285715, 1655172414, 1600000000, 1548387097, 1500000000, 1454545455, 1411764706, 1371428572, 1333333334], [1081081082, 1052631579, 1025641026, 1000000000, 975609757, 952380953, 930232559, 909090910, 888888889, 869565218, 851063830, 833333334], [653061225, 640000000, 627450981, 615384616, 603773585, 592592593, 581818182, 571428572, 561403509, 551724138, 542372882, 533333334], [393442623, 387096775, 380952381, 375000000, 369230770, 363636364, 358208956, 352941177, 347826087, 342857143, 338028170, 333333334], [219178083, 216216217, 213333334, 210526316, 207792208, 205128206, 202531646, 200000000, 197530865, 195121952, 192771085, 190476191], [94117648, 93023256, 91954023, 90909091, 89887641, 88888889, 87912088, 86956522, 86021506, 85106383, 84210527, 83333334], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private lemma es_nd_12 : es_12.Nodup := by decide
private lemma eso_nd_12 : eso_12.Nodup := by decide
private lemma es_eq_12 : es_12.toFinset = exponentsFast8 12 64 := by decide
private lemma eso_eq_12 : eso_12.toFinset = (exponentsFast8 12 64).erase 12 := by decide
private lemma f0_12 : frows_12[0]?.getD [] = mulRowBase (64 + 12) := by decide
private lemma fs_12 : ∀ n ∈ range 6, frows_12[n + 1]?.getD [] = mulRowStepFast es_12 (frows_12[n]?.getD []) := by decide
private lemma o0_12 : orows_12[0]?.getD [] = mulRowBase (64 + 12) := by decide
private lemma os_12 : ∀ n ∈ range 6, orows_12[n + 1]?.getD [] = mulRowStepFast eso_12 (orows_12[n]?.getD []) := by decide
private lemma flen_12 : ∀ n ∈ range 6, (frows_12[n]?.getD []).length = 64 + 12 + 1 := by decide
private lemma olen_12 : ∀ n ∈ range 6, (orows_12[n]?.getD []).length = 64 + 12 + 1 := by decide
private lemma ceq_12 : counts_12 = (List.range (6 + 1)).map (fun k => countsFromMulRows 12 64 k frows_12 orows_12) := by decide

private lemma eps_bound_12 : ∀ d : ℕ, d ∈ Icc 1 12 → min (epsilon8 ((12 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((12 : ℝ) / 64)) ≤ ((epNum_12[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((12 : ℝ) / 64)) 20 = 25 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (1 : ℝ) / 64) 20 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 20 25 hv, show Nat.descFactorial 25 20 = 129260083694424883200000 by decide,
      show epNum_12[1 - 1]?.getD 0 = 63764234479 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (2 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[2 - 1]?.getD 0 = 78453399330 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (3 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[3 - 1]?.getD 0 = 98467021608 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (4 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[4 - 1]?.getD 0 = 118480643885 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (5 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[5 - 1]?.getD 0 = 138494266163 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (6 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[6 - 1]?.getD 0 = 158507888450 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (7 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[7 - 1]?.getD 0 = 178521510720 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (8 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[8 - 1]?.getD 0 = 198535133000 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (9 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[9 - 1]?.getD 0 = 218548755280 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 23 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (10 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[10 - 1]?.getD 0 = 238562377560 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 22 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (11 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[11 - 1]?.getD 0 = 258575999830 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 64)) / ((12 : ℝ) / 64)⌋₊ = 22 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 64)) / ((12 : ℝ) / 64)) 19 = 24 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 64) (1 + (12 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 24 hv, show Nat.descFactorial 24 19 = 5170403347776995328000 by decide,
      show epNum_12[12 - 1]?.getD 0 = 278589622110 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_12 : ∀ r : ℕ, r ∈ range ((K40 12 64 * 64) / (40 * 12) + 1) → ∀ d : ℕ, d ∈ Icc 1 12 → (K40 12 64 * 64 - 40 * r * 12) * 1000000000 ≤ ((ratTable_12[r]?.getD [])[d - 1]?.getD 0) * (K40 12 64 * (d + r * 12)) := by decide
private lemma val_bound_12 : ∀ N : ℕ, N ∈ range (dpNmax8 12 64 + 1) → 576 * dpTermNat 12 64 N epNum_12 counts_12 ratTable_12 * 1000000000 ≤ 6080097 * 149 * 100000000000000000000 * 1000000000 := by decide
lemma bound_12 (N : ℕ) :
    lamScale 12 64 * scaleSumK8 12 64 N (fun d => min (epsilon8 ((12 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((12 : ℝ) / 64))) ≤ (6080097 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 12 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 12 64 ≤ (576 : ℝ) / (149 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 12) / 12), ∀ d ∈ Icc 1 12,
      (counts_12[k]?.getD [])[d - 1]?.getD 0 = E8_count 12 64 k d := by
    have hc' := countsFromMulRows_correct 12 64 6 es_12 eso_12 es_nd_12 es_eq_12 eso_nd_12 eso_eq_12 frows_12 orows_12 f0_12 fs_12 o0_12 os_12 flen_12 olen_12
    rw [ceq_12]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 12 64 100000000000000000000 1000000000 6080097 1000000000 576 149 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_12 ratTable_12 epNum_12 hc eps_bound_12 rat_bound_12 val_bound_12 N

private def es_13 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_13 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 3, 4, 3, 4, 4, 4, 5, 4, 6, 4, 7, 4, 8, 4, 9, 4, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 9, 2, 10, 2, 10, 2, 10, 2, 11, 2, 10, 2, 12, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 12, 15, 16, 18, 21, 22, 27, 27, 33, 33, 39, 40, 45, 48, 51, 57, 57, 64, 57, 69, 57, 78, 57, 85, 57, 93, 57, 99, 57, 106, 57, 111, 57, 117, 57], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 20, 31, 44, 56, 68, 83, 96, 116, 132, 155, 176, 200, 228, 252, 288, 312, 356, 381, 428, 448, 492, 510, 556], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 35, 65, 106, 155, 210, 275, 345, 431, 525, 635]]
private def orows_13 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 2, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 10, 0, 10, 2, 11, 0, 10, 2, 12, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 7, 9, 9, 13, 12, 18, 15, 24, 18, 31, 21, 39, 24, 48, 27, 58, 30, 66, 27, 72, 30, 82, 27, 87, 30, 96, 27, 100, 30, 108, 27, 111, 30], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 16, 23, 28, 38, 44, 59, 64, 86, 88, 120, 116, 162, 148, 213, 184, 274, 224, 342, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 30, 50, 71, 100, 130]]
private def counts_13 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [27, 3, 30, 6, 27, 3, 30, 6, 27, 3, 30, 6, 27], [112, 114, 140, 132, 172, 150, 208, 168, 244, 174, 268, 168, 300], [1, 5, 15, 35, 65, 105, 150, 195, 245, 295, 360, 425, 505]]
private def epNum_13 : List ℕ := [29223091152, 31322451149, 33910910820, 38409644718, 48208023473, 58006402227, 67804780982, 77603159736, 87401538490, 97199917250, 106998296000, 116796674760, 126595053510]
private def ratTable_13 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000, 5818181819, 5333333334, 4923076924], [3931034483, 3668965518, 3439655173, 3237322516, 3057471265, 2896551725, 2751724138, 2620689656, 2501567399, 2392803599, 2293103449, 2201379311, 2116710876], [1706257983, 1645320198, 1588585018, 1535632184, 1486095662, 1439655173, 1396029259, 1354969575, 1316256158, 1279693487, 1245107177, 1212341198, 1181255527], [927586207, 904962154, 883415436, 862870891, 843260189, 824521073, 806596702, 789435070, 772988506, 757213231, 742068966, 727518594, 713527852], [530904360, 521072797, 511598747, 502463055, 493647913, 485136742, 476914086, 468965518, 461277558, 453837598, 446633826, 439655173, 432891247], [290491119, 286155430, 281947262, 277861070, 273891626, 270033998, 266283525, 262635806, 259086673, 255632184, 252268603, 248992387, 245800177], [129201223, 127586207, 126011069, 124474349, 122974658, 121510674, 120081136, 118684844, 117320651, 115987461, 114684231, 113409962, 112163699], [13493254, 13348165, 13206163, 13067151, 12931035, 12797725, 12667136, 12539185, 12413794, 12290885, 12170386, 12052227, 11936340]]

private lemma es_nd_13 : es_13.Nodup := by decide
private lemma eso_nd_13 : eso_13.Nodup := by decide
private lemma es_eq_13 : es_13.toFinset = exponentsFast8 13 64 := by decide
private lemma eso_eq_13 : eso_13.toFinset = (exponentsFast8 13 64).erase 13 := by decide
private lemma f0_13 : frows_13[0]?.getD [] = mulRowBase (64 + 13) := by decide
private lemma fs_13 : ∀ n ∈ range 5, frows_13[n + 1]?.getD [] = mulRowStepFast es_13 (frows_13[n]?.getD []) := by decide
private lemma o0_13 : orows_13[0]?.getD [] = mulRowBase (64 + 13) := by decide
private lemma os_13 : ∀ n ∈ range 5, orows_13[n + 1]?.getD [] = mulRowStepFast eso_13 (orows_13[n]?.getD []) := by decide
private lemma flen_13 : ∀ n ∈ range 5, (frows_13[n]?.getD []).length = 64 + 13 + 1 := by decide
private lemma olen_13 : ∀ n ∈ range 5, (orows_13[n]?.getD []).length = 64 + 13 + 1 := by decide
private lemma ceq_13 : counts_13 = (List.range (5 + 1)).map (fun k => countsFromMulRows 13 64 k frows_13 orows_13) := by decide

private lemma eps_bound_13 : ∀ d : ℕ, d ∈ Icc 1 13 → min (epsilon8 ((13 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((13 : ℝ) / 64)) ≤ ((epNum_13[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((13 : ℝ) / 64)) 19 = 23 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (1 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 23 hv, show Nat.descFactorial 23 19 = 1077167364120207360000 by decide,
      show epNum_13[1 - 1]?.getD 0 = 29223091152 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((13 : ℝ) / 64)) 19 = 23 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (2 : ℝ) / 64) 19 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 19 23 hv, show Nat.descFactorial 23 19 = 1077167364120207360000 by decide,
      show epNum_13[2 - 1]?.getD 0 = 31322451149 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 23 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (3 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 23 hv, show Nat.descFactorial 23 18 = 215433472824041472000 by decide,
      show epNum_13[3 - 1]?.getD 0 = 33910910820 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (4 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[4 - 1]?.getD 0 = 38409644718 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (5 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[5 - 1]?.getD 0 = 48208023473 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (6 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[6 - 1]?.getD 0 = 58006402227 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (7 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[7 - 1]?.getD 0 = 67804780982 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (8 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[8 - 1]?.getD 0 = 77603159736 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (9 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[9 - 1]?.getD 0 = 87401538490 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (10 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[10 - 1]?.getD 0 = 97199917250 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (11 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[11 - 1]?.getD 0 = 106998296000 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (12 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[12 - 1]?.getD 0 = 116796674760 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 64)) / ((13 : ℝ) / 64)⌋₊ = 21 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 64)) / ((13 : ℝ) / 64)) 18 = 22 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 64) (1 + (13 : ℝ) / 64) 18 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 18 22 hv, show Nat.descFactorial 22 18 = 46833363657400320000 by decide,
      show epNum_13[13 - 1]?.getD 0 = 126595053510 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_13 : ∀ r : ℕ, r ∈ range ((K40 13 64 * 64) / (40 * 13) + 1) → ∀ d : ℕ, d ∈ Icc 1 13 → (K40 13 64 * 64 - 40 * r * 13) * 1000000000 ≤ ((ratTable_13[r]?.getD [])[d - 1]?.getD 0) * (K40 13 64 * (d + r * 13)) := by decide
private lemma val_bound_13 : ∀ N : ℕ, N ∈ range (dpNmax8 13 64 + 1) → 25056 * dpTermNat 13 64 N epNum_13 counts_13 ratTable_13 * 1000000000 ≤ 8470484 * 5857 * 10000000000000000000 * 1000000000 := by decide
lemma bound_13 (N : ℕ) :
    lamScale 13 64 * scaleSumK8 13 64 N (fun d => min (epsilon8 ((13 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((13 : ℝ) / 64))) ≤ (8470484 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 13 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 13 64 ≤ (25056 : ℝ) / (5857 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 13) / 13), ∀ d ∈ Icc 1 13,
      (counts_13[k]?.getD [])[d - 1]?.getD 0 = E8_count 13 64 k d := by
    have hc' := countsFromMulRows_correct 13 64 5 es_13 eso_13 es_nd_13 es_eq_13 eso_nd_13 eso_eq_13 frows_13 orows_13 f0_13 fs_13 o0_13 os_13 flen_13 olen_13
    rw [ceq_13]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 13 64 10000000000000000000 1000000000 8470484 1000000000 25056 5857 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_13 ratTable_13 epNum_13 hc eps_bound_13 rat_bound_13 val_bound_13 N

private def es_14 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_14 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 2, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 9, 0, 10, 2, 10, 0, 10, 2, 11, 0, 10, 2, 12, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 7, 9, 9, 13, 12, 18, 15, 24, 18, 31, 21, 39, 24, 48, 27, 58, 30, 66, 27, 72, 30, 82, 27, 87, 30, 96, 27, 100, 30, 108, 27, 111, 30, 118], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 16, 23, 28, 38, 44, 59, 64, 86, 88, 120, 116, 162, 148, 213, 184, 274, 224, 342, 256, 406], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 15, 30, 50, 71, 100, 130, 175]]
private def orows_14 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 10, 0, 8, 2, 11, 0, 8, 2, 12, 0, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 4, 6, 6, 9, 9, 12, 13, 15, 18, 18, 24, 21, 31, 24, 39, 27, 45, 24, 55, 27, 60, 24, 69, 27, 73, 24, 81, 27, 84, 24, 91], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 6, 8, 13, 16, 22, 28, 34, 44, 50, 64, 71, 88, 98, 116, 132, 148, 174], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 15]]
private def counts_14 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [6, 27, 0, 27, 6, 27, 0, 27, 6, 27, 0, 27, 6, 27], [48, 64, 60, 86, 72, 112, 84, 142, 96, 176, 108, 210, 108, 232], [0, 0, 0, 0, 0, 1, 5, 15, 30, 50, 70, 95, 120, 160]]
private def epNum_14 : List ℕ := [110698467981, 123108610140, 135518752290, 147928894440, 160339036590, 172749178740, 185159320890, 197569463040, 209979605190, 243001480020, 280211081650, 337164553520, 394118025400, 451071497280]
private def ratTable_14 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000, 5818181819, 5333333334, 4923076924, 4571428572], [3611695907, 3385964913, 3186790506, 3009746589, 2851338874, 2708771930, 2579782791, 2462519937, 2355453853, 2257309942, 2167017544, 2083670716, 2006497726, 1934837093], [1529340593, 1478362574, 1430673458, 1385964913, 1343965976, 1304437565, 1267167920, 1231968811, 1198672357, 1167128348, 1137201980, 1108771930, 1081728713, 1055973267], [802937577, 784688996, 767251462, 750572083, 734602464, 719298246, 704618690, 690526316, 676986585, 663967612, 651439921, 639376219, 627751197, 616541354], [433364113, 425892317, 418673804, 411695907, 404946794, 398415394, 392091340, 385964913, 380026991, 374269006, 368682902, 363261094, 357996441, 352882206], [209537930, 206627681, 203797165, 201043149, 198362574, 195752540, 193210299, 190733244, 188318899, 185964913, 183669050, 181429183, 179243289, 177109441], [59442725, 58751530, 58076226, 57416268, 56771142, 56140351, 55523424, 54919909, 54329372, 53751400, 53185596, 52631579, 52088986, 51557466]]

private lemma es_nd_14 : es_14.Nodup := by decide
private lemma eso_nd_14 : eso_14.Nodup := by decide
private lemma es_eq_14 : es_14.toFinset = exponentsFast8 14 64 := by decide
private lemma eso_eq_14 : eso_14.toFinset = (exponentsFast8 14 64).erase 14 := by decide
private lemma f0_14 : frows_14[0]?.getD [] = mulRowBase (64 + 14) := by decide
private lemma fs_14 : ∀ n ∈ range 5, frows_14[n + 1]?.getD [] = mulRowStepFast es_14 (frows_14[n]?.getD []) := by decide
private lemma o0_14 : orows_14[0]?.getD [] = mulRowBase (64 + 14) := by decide
private lemma os_14 : ∀ n ∈ range 5, orows_14[n + 1]?.getD [] = mulRowStepFast eso_14 (orows_14[n]?.getD []) := by decide
private lemma flen_14 : ∀ n ∈ range 5, (frows_14[n]?.getD []).length = 64 + 14 + 1 := by decide
private lemma olen_14 : ∀ n ∈ range 5, (orows_14[n]?.getD []).length = 64 + 14 + 1 := by decide
private lemma ceq_14 : counts_14 = (List.range (5 + 1)).map (fun k => countsFromMulRows 14 64 k frows_14 orows_14) := by decide

private lemma eps_bound_14 : ∀ d : ℕ, d ∈ Icc 1 14 → min (epsilon8 ((14 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((14 : ℝ) / 64)) ≤ ((epNum_14[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (1 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[1 - 1]?.getD 0 = 110698467981 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (2 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[2 - 1]?.getD 0 = 123108610140 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (3 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[3 - 1]?.getD 0 = 135518752290 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (4 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[4 - 1]?.getD 0 = 147928894440 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (5 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[5 - 1]?.getD 0 = 160339036590 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 20 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (6 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[6 - 1]?.getD 0 = 172749178740 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (7 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[7 - 1]?.getD 0 = 185159320890 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (8 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[8 - 1]?.getD 0 = 197569463040 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((14 : ℝ) / 64)) 17 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (9 : ℝ) / 64) 17 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 17 21 hv, show Nat.descFactorial 21 17 = 2128789257154560000 by decide,
      show epNum_14[9 - 1]?.getD 0 = 209979605190 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((14 : ℝ) / 64)) 16 = 21 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (10 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 21 hv, show Nat.descFactorial 21 16 = 425757851430912000 by decide,
      show epNum_14[10 - 1]?.getD 0 = 243001480020 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 64)) / ((14 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (11 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_14[11 - 1]?.getD 0 = 280211081650 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 64)) / ((14 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (12 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_14[12 - 1]?.getD 0 = 337164553520 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 64)) / ((14 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (13 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_14[13 - 1]?.getD 0 = 394118025400 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 64)) / ((14 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 64)) / ((14 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 64) (1 + (14 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_14[14 - 1]?.getD 0 = 451071497280 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_14 : ∀ r : ℕ, r ∈ range ((K40 14 64 * 64) / (40 * 14) + 1) → ∀ d : ℕ, d ∈ Icc 1 14 → (K40 14 64 * 64 - 40 * r * 14) * 1000000000 ≤ ((ratTable_14[r]?.getD [])[d - 1]?.getD 0) * (K40 14 64 * (d + r * 14)) := by decide
private lemma val_bound_14 : ∀ N : ℕ, N ∈ range (dpNmax8 14 64 + 1) → 24624 * dpTermNat 14 64 N epNum_14 counts_14 ratTable_14 * 1000000000 ≤ 8589718 * 5393 * 10000000000000000000 * 1000000000 := by decide
lemma bound_14 (N : ℕ) :
    lamScale 14 64 * scaleSumK8 14 64 N (fun d => min (epsilon8 ((14 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((14 : ℝ) / 64))) ≤ (8589718 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 14 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 14 64 ≤ (24624 : ℝ) / (5393 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 14) / 14), ∀ d ∈ Icc 1 14,
      (counts_14[k]?.getD [])[d - 1]?.getD 0 = E8_count 14 64 k d := by
    have hc' := countsFromMulRows_correct 14 64 5 es_14 eso_14 es_nd_14 es_eq_14 eso_nd_14 eso_eq_14 frows_14 orows_14 f0_14 fs_14 o0_14 os_14 flen_14 olen_14
    rw [ceq_14]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 14 64 10000000000000000000 1000000000 8589718 1000000000 24624 5393 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_14 ratTable_14 epNum_14 hc eps_bound_14 rat_bound_14 val_bound_14 N

private def es_15 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def eso_15 : List ℕ := [16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64]
private def frows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 9, 0, 8, 2, 10, 0, 8, 2, 11, 0, 8, 2, 12, 0, 8, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 4, 6, 6, 9, 9, 12, 13, 15, 18, 18, 24, 21, 31, 24, 39, 27, 45, 24, 55, 27, 60, 24, 69, 27, 73, 24, 81, 27, 84, 24, 91, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 6, 8, 13, 16, 22, 28, 34, 44, 50, 64, 71, 88, 98, 116, 132, 148, 174, 180], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 15, 25]]
private def orows_15 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 8, 0, 9, 0, 8, 0, 9, 0, 8, 0, 9, 0, 8, 0, 9, 0, 8, 0, 10, 0, 8, 0, 11, 0, 8, 0, 12, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 0, 10, 0, 15, 0, 21, 0, 28, 0, 36, 0, 45, 0, 52, 0, 60, 0, 66, 0, 73, 0, 78, 0, 84, 0, 88, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 10, 0, 20, 0, 35, 0, 56, 0, 84, 0, 120, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def counts_15 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2], [24, 3, 27, 0, 24, 3, 27, 0, 24, 3, 27, 0, 24, 3, 27], [16, 18, 28, 24, 44, 30, 64, 36, 88, 42, 116, 48, 148, 54, 180], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 15, 25]]
private def epNum_15 : List ℕ := [28175877658, 30064341307, 31952804957, 33841268607, 37013887539, 44040814721, 52353739587, 61197276680, 70040813772, 78884350870, 87727887960, 96571425050, 105414962150, 114258499240, 123102036330]
private def ratTable_15 : List (List ℕ) := [[64000000000, 32000000000, 21333333334, 16000000000, 12800000000, 10666666667, 9142857143, 8000000000, 7111111112, 6400000000, 5818181819, 5333333334, 4923076924, 4571428572, 4266666667], [3431818182, 3229946525, 3050505051, 2889952154, 2745454546, 2614718615, 2495867769, 2387351779, 2287878788, 2196363637, 2111888112, 2033670034, 1961038962, 1893416928, 1830303031], [1478005866, 1431818182, 1388429753, 1347593583, 1309090910, 1272727273, 1238329239, 1205741627, 1174825175, 1145454546, 1117516630, 1090909091, 1065539113, 1041322315, 1018181819], [798418973, 781431335, 765151516, 749536179, 734545455, 720142603, 706293707, 692967410, 680134681, 667768596, 655844156, 644338119, 633228841, 622496148, 612121213], [453055142, 445747801, 438672439, 431818182, 425174826, 418732783, 412483040, 406417113, 400527010, 394805195, 389244559, 383838384, 378580324, 373464374, 368484849], [244019139, 240850060, 237762238, 234752590, 231818182, 228956229, 226164080, 223439212, 220779221, 218181819, 215644821, 213166145, 210743802, 208375894, 206060607], [103896104, 102766799, 101661780, 100580271, 99521532, 98484849, 97469541, 96474954, 95500460, 94545455, 93609361, 92691623, 91791704, 90909091, 90043291], [3430532, 3398471, 3367004, 3336114, 3305786, 3276004, 3246754, 3218021, 3189793, 3162056, 3134797, 3108004, 3081665, 3055768, 3030304]]

private lemma es_nd_15 : es_15.Nodup := by decide
private lemma eso_nd_15 : eso_15.Nodup := by decide
private lemma es_eq_15 : es_15.toFinset = exponentsFast8 15 64 := by decide
private lemma eso_eq_15 : eso_15.toFinset = (exponentsFast8 15 64).erase 15 := by decide
private lemma f0_15 : frows_15[0]?.getD [] = mulRowBase (64 + 15) := by decide
private lemma fs_15 : ∀ n ∈ range 5, frows_15[n + 1]?.getD [] = mulRowStepFast es_15 (frows_15[n]?.getD []) := by decide
private lemma o0_15 : orows_15[0]?.getD [] = mulRowBase (64 + 15) := by decide
private lemma os_15 : ∀ n ∈ range 5, orows_15[n + 1]?.getD [] = mulRowStepFast eso_15 (orows_15[n]?.getD []) := by decide
private lemma flen_15 : ∀ n ∈ range 5, (frows_15[n]?.getD []).length = 64 + 15 + 1 := by decide
private lemma olen_15 : ∀ n ∈ range 5, (orows_15[n]?.getD []).length = 64 + 15 + 1 := by decide
private lemma ceq_15 : counts_15 = (List.range (5 + 1)).map (fun k => countsFromMulRows 15 64 k frows_15 orows_15) := by decide

private lemma eps_bound_15 : ∀ d : ℕ, d ∈ Icc 1 15 → min (epsilon8 ((15 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((15 : ℝ) / 64)) ≤ ((epNum_15[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000000 : ℝ) := by
  intro d hd
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 19 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 64)) / ((15 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (1 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_15[1 - 1]?.getD 0 = 28175877658 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 64)) / ((15 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (2 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_15[2 - 1]?.getD 0 = 30064341307 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 64)) / ((15 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (3 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_15[3 - 1]?.getD 0 = 31952804957 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 64)) / ((15 : ℝ) / 64)) 16 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (4 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 20 hv, show Nat.descFactorial 20 16 = 101370917007360000 by decide,
      show epNum_15[4 - 1]?.getD 0 = 33841268607 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 64)) / ((15 : ℝ) / 64)) 16 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (5 : ℝ) / 64) 16 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 16 19 hv, show Nat.descFactorial 19 16 = 20274183401472000 by decide,
      show epNum_15[5 - 1]?.getD 0 = 37013887539 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 20 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (6 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 20 hv, show Nat.descFactorial 20 15 = 20274183401472000 by decide,
      show epNum_15[6 - 1]?.getD 0 = 44040814721 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (7 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[7 - 1]?.getD 0 = 52353739587 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (8 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[8 - 1]?.getD 0 = 61197276680 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (9 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[9 - 1]?.getD 0 = 70040813772 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (10 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[10 - 1]?.getD 0 = 78884350870 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (11 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[11 - 1]?.getD 0 = 87727887960 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (12 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[12 - 1]?.getD 0 = 96571425050 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (13 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[13 - 1]?.getD 0 = 105414962150 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (14 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[14 - 1]?.getD 0 = 114258499240 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (15 : ℝ) / 64)) / ((15 : ℝ) / 64)⌋₊ = 18 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (15 : ℝ) / 64)) / ((15 : ℝ) / 64)) 15 = 19 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 64) (1 + (15 : ℝ) / 64) 15 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 15 19 hv, show Nat.descFactorial 19 15 = 5068545850368000 by decide,
      show epNum_15[15 - 1]?.getD 0 = 123102036330 by decide]
    norm_num [T, Hstar]

private lemma rat_bound_15 : ∀ r : ℕ, r ∈ range ((K40 15 64 * 64) / (40 * 15) + 1) → ∀ d : ℕ, d ∈ Icc 1 15 → (K40 15 64 * 64 - 40 * r * 15) * 1000000000 ≤ ((ratTable_15[r]?.getD [])[d - 1]?.getD 0) * (K40 15 64 * (d + r * 15)) := by decide
private lemma val_bound_15 : ∀ N : ℕ, N ∈ range (dpNmax8 15 64 + 1) → 9504 * dpTermNat 15 64 N epNum_15 counts_15 ratTable_15 * 1000000000 ≤ 8311925 * 2923 * 1000000000000000000 * 1000000000 := by decide
lemma bound_15 (N : ℕ) :
    lamScale 15 64 * scaleSumK8 15 64 N (fun d => min (epsilon8 ((15 : ℝ) / 64) (1 + (d : ℝ) / 64)) (tailEpsilon8 ((15 : ℝ) / 64))) ≤ (8311925 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 15 64 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 15 64 ≤ (9504 : ℝ) / (2923 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hc : ∀ k ∈ Icc 1 ((64 + 15) / 15), ∀ d ∈ Icc 1 15,
      (counts_15[k]?.getD [])[d - 1]?.getD 0 = E8_count 15 64 k d := by
    have hc' := countsFromMulRows_correct 15 64 5 es_15 eso_15 es_nd_15 es_eq_15 eso_nd_15 eso_eq_15 frows_15 orows_15 f0_15 fs_15 o0_15 os_15 flen_15 olen_15
    rw [ceq_15]
    intro k hk d hd
    exact hc' k (by simpa using hk) d hd
  exact numeric_dp_scale_bound_nat 15 64 1000000000000000000 1000000000 8311925 1000000000 9504 2923 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le counts_15 ratTable_15 epNum_15 hc eps_bound_15 rat_bound_15 val_bound_15 N

end Erdos708H883Split.NumericL64
