import Erdos708.H883.Split.NumericDefs

open Finset BigOperators

namespace Erdos708H883Split.MidGFData
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private lemma a0_64_le : (a0 : ℝ) ^ 64 ≤ (42 / 10 ^ 90 : ℝ) := by
  norm_num [a0]

private lemma a0_512_le : (a0 : ℝ) ^ 512 ≤ ((42 / 10 ^ 90 : ℝ) ^ 8) := by
  calc (a0 : ℝ) ^ 512 = ((a0 : ℝ) ^ 64) ^ 8 := by ring
    _ ≤ (42 / 10 ^ 90 : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num [a0]) a0_64_le 8

private def es_256_8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_8 : List ℕ := [67672291658, 75468638623, 93932213730, 128981547210, 164030880680, 199080214160, 234129547640, 269178881120]
private def ratTable_256_8 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000], [27617571060, 24855813954, 22596194504, 20713178295, 19119856888, 17754152824, 16570542636, 15534883721], [14183310534, 13395348838, 12690330478, 12055813954, 11481727575, 10959830867, 10483316482, 10046511628], [9346976745, 8987477639, 8654608097, 8345514951, 8057738573, 7789147287, 7537884472, 7302325582], [6855532065, 6653898769, 6463787376, 6284237727, 6114393464, 5953488373, 5800834825, 5655813954], [5336358480, 5209302326, 5088155760, 4972515857, 4862015504, 4756319515, 4655121228, 4558139535], [4313241576, 4226976745, 4144094848, 4064400716, 3987713910, 3913867356, 3842706132, 3774086379], [3577315382, 3515637531, 3456050454, 3398449613, 3342737324, 3288822206, 3236618679, 3186046512], [3022540251, 2976744187, 2932315169, 2889192887, 2847320526, 2806644519, 2767114314, 2728682171], [2589359669, 2554368322, 2520310078, 2487148103, 2454847479, 2423375075, 2392699441, 2362790698], [2241745622, 2214407261, 2187727655, 2161683278, 2136251710, 2111411574, 2087142476, 2063424948], [1956623988, 1934883721, 1913621263, 1892821032, 1872468118, 1852548244, 1833047736, 1813953489], [1718532726, 1700996678, 1683814894, 1666976745, 1650472024, 1634290926, 1618424024, 1602862255], [1516722038, 1502413340, 1488372094, 1474590870, 1461062514, 1447780127, 1434737063, 1421926911], [1343486315, 1331701347, 1320121335, 1308740979, 1297555159, 1286558928, 1275747509, 1265116280], [1193157794, 1183377812, 1173756854, 1164291073, 1154976745, 1145810263, 1136788135, 1127906977], [1061474671, 1053309482, 1045268951, 1037350247, 1029550621, 1021867408, 1014298019, 1006839946], [945170600, 938321537, 931571023, 924916944, 918357249, 911889945, 905513092, 899224807], [841700081, 835935012, 830248379, 824638593, 819104105, 813643411, 808255044, 802937577], [749050008, 744186047, 739384847, 734645200, 729965931, 725345894, 720783970, 716279070], [665607396, 661498709, 657440434, 653431651, 649471459, 645558981, 641693358, 637873755], [590064676, 586593708, 583163335, 579772851, 576421563, 573108795, 569833888, 566596195], [521350677, 518421741, 515525530, 512661499, 509829115, 507027856, 504257212, 501516684], [458579510, 456114029, 453674917, 451261752, 448874124, 446511628, 444173871, 441860466], [401012171, 398945098, 396899225, 394874229, 392869792, 390885601, 388921351, 386976745], [348027306, 346304398, 344598465, 342909257, 341236529, 339580041, 337939558, 336314848], [299098699, 297674419, 296263640, 294866170, 293481822, 292110411, 290751758, 289405685], [253777731, 252613613, 251460126, 250317125, 249184469, 248062016, 246949630, 245847177], [211679587, 210742952, 209814569, 208894329, 207982127, 207077857, 206181416, 205292703], [172472303, 171735242, 171004454, 170279859, 169561378, 168848935, 168142455, 167441861], [135867992, 135306554, 134749737, 134197484, 133649739, 133106448, 132567555, 132033009], [101615766, 101209303, 100806079, 100406054, 100009193, 99615456, 99224807, 98837210], [69495974, 69226609, 68959325, 68694097, 68430901, 68169715, 67910514, 67653277], [39315490, 39167687, 39020992, 38875391, 38730873, 38587425, 38445036, 38303694], [10903825, 10864030, 10824525, 10785306, 10746369, 10707713, 10669335, 10631230]]
private lemma es_nd_256_8 : es_256_8.Nodup := by decide
private lemma es_eq_256_8 : es_256_8.toFinset = exponentsFast8 8 256 := by decide
private lemma p_ub_256_8 : 1000000 * (es_256_8.map (fun e => 19 ^ e * 25 ^ (256 - e))).sum ≤ 441342 * 25 ^ 256 := by decide
private lemma eps_bound_256_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((8 : ℝ) / 256)) ≤ ((epNum_256_8[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((8 : ℝ) / 256)) 112 = 144 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (1 : ℝ) / 256) 112 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 112 144 hv, show Nat.descFactorial 144 112 = 21093285368669754505143832413228341593909720364720577991046239726091595482629841487161132569892981611789114559265771826151579961112463213837545435334134122968598612586524837002217076555776000000000000000000000000000 by decide,
      show epNum_256_8[1 - 1]?.getD 0 = 67672291658 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((8 : ℝ) / 256)) 112 = 144 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (2 : ℝ) / 256) 112 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 112 144 hv, show Nat.descFactorial 144 112 = 21093285368669754505143832413228341593909720364720577991046239726091595482629841487161132569892981611789114559265771826151579961112463213837545435334134122968598612586524837002217076555776000000000000000000000000000 by decide,
      show epNum_256_8[2 - 1]?.getD 0 = 75468638623 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (3 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[3 - 1]?.getD 0 = 93932213730 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (4 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[4 - 1]?.getD 0 = 128981547210 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (5 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[5 - 1]?.getD 0 = 164030880680 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (6 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[6 - 1]?.getD 0 = 199080214160 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (7 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[7 - 1]?.getD 0 = 234129547640 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((8 : ℝ) / 256)⌋₊ = 142 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((8 : ℝ) / 256)) 111 = 143 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((8 : ℝ) / 256) (1 + (8 : ℝ) / 256) 111 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 111 143 hv, show Nat.descFactorial 143 111 = 146481148393539961841276613980752372179928613643892902715598886986747190851596121438618976179812372304091073328234526570497083063280994540538509967598153631726379254073089145848729698304000000000000000000000000000 by decide,
      show epNum_256_8[8 - 1]?.getD 0 = 269178881120 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_8 : ∀ r : ℕ, r ∈ range ((K40 8 256 * 256) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 256 * 256 - 40 * r * 8) * 1000000000 ≤ ((ratTable_256_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 256 * (d + r * 8)) := by decide
private lemma gf_val_256_8 : 18576 * midGFTermNat 8 256 ((K40 8 256 * 256) / (40 * 8)) 19 25 441342 1000000 epNum_256_8 ratTable_256_8 * 1000000000 ≤ 1769 * 977 * (1000000 - 441342) ^ ((K40 8 256 * 256) / (40 * 8)) * 19 ^ (256 + 8) * 10000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_8 (N : ℕ) : lamScale 8 256 * scaleSumK8 8 256 N (fun d => min (epsilon8 ((8 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((8 : ℝ) / 256))) ≤ (1769 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 256 ≤ (18576 : ℝ) / (977 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 8 256 10000000000000000000000000000000000000000000000000000000000 1000000000 1769 1000000000 18576 977 19 25 441342 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_8 es_nd_256_8 es_eq_256_8 p_ub_256_8 ratTable_256_8 epNum_256_8 eps_bound_256_8 rat_bound_256_8 gf_val_256_8 N

private def es_256_9 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_9 : List ℕ := [74198811872, 82747062088, 91295312303, 102991320140, 141420917210, 179850514280, 218280111350, 256709708410, 295139305480]
private def ratTable_256_9 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445], [24762790698, 22511627907, 20635658915, 19048300537, 17687707642, 16508527132, 15476744187, 14566347470, 13757105944], [12592411261, 11962790698, 11393133998, 10875264271, 10402426694, 9968992249, 9570232559, 9202146691, 8861326443], [8245847177, 7961507619, 7696124032, 7447861966, 7215116280, 6996476392, 6790697675, 6596677741, 6413436693], [6013827782, 5855569156, 5705426357, 5562790698, 5427112876, 5297895903, 5174689022, 5057082453, 4944702843], [4655207281, 4556160317, 4461240311, 4370194590, 4282790698, 4198814410, 4118067979, 4040368583, 3965546943], [3741226216, 3674418605, 3609955121, 3547714515, 3487583761, 3429457365, 3373236752, 3318829708, 3266149871], [3084302326, 3036851521, 2990838619, 2946199237, 2902872778, 2860802158, 2819933555, 2780216181, 2741602068], [2589359669, 2554368322, 2520310078, 2487148103, 2454847479, 2423375075, 2392699441, 2362790698, 2333620443], [2203062961, 2176520034, 2150609081, 2125307798, 2100594917, 2076450148, 2052854123, 2029788346, 2007235143], [1893176591, 1872598585, 1852463116, 1832756062, 1813463893, 1794573644, 1776072885, 1757949692, 1740192624], [1639069768, 1622841354, 1606931145, 1591329872, 1576028623, 1561018827, 1546292234, 1531840905, 1517657193], [1426925539, 1413953489, 1401215169, 1388704319, 1376414901, 1364341086, 1352477250, 1340817964, 1329357981], [1247142295, 1236662107, 1226356590, 1216221411, 1206252383, 1196445453, 1186796700, 1177302326, 1167958657], [1092840140, 1084302326, 1075896882, 1067620752, 1059470975, 1051444680, 1043539081, 1035751476, 1028079243], [958960329, 951960618, 945062353, 938263343, 931561462, 924954643, 918440878, 912018215, 905684755], [841700081, 835935012, 830248379, 824638593, 819104105, 813643411, 808255044, 802937577, 797689619], [738145576, 733383346, 728682171, 724040883, 719458346, 714933451, 710465117, 706052290, 701693943], [646026538, 642087352, 638195913, 634351359, 630552848, 626799558, 623090684, 619425445, 615803074], [563547864, 560290362, 557070303, 553887044, 550739958, 547628433, 544551869, 541509680, 538501292], [489271490, 486583185, 483924260, 481294237, 478692647, 476119030, 473572939, 471053934, 468561585], [422031824, 419822234, 417635659, 415471744, 413330137, 411210495, 409112483, 407035770, 404980033], [360874139, 359069768, 357283351, 355514622, 353763318, 352029184, 350311969, 348611425, 346927312], [305008945, 303549572, 302104098, 300672325, 299254059, 297849111, 296457292, 295078421, 293712317], [253777731, 252613613, 251460126, 250317125, 249184469, 248062016, 246949630, 245847177, 244754522], [206626878, 205716628, 204814362, 203919976, 203033368, 202154435, 201283080, 200419204, 199562712], [163087581, 162396532, 161711314, 161031855, 160358082, 159689923, 159027309, 158370172, 157718442], [122760199, 122259137, 121762148, 121269184, 120780196, 120295135, 119813954, 119336608, 118863050], [85301958, 84966124, 84632923, 84302326, 83974301, 83648820, 83325851, 83005367, 82687339], [50417185, 50225485, 50035237, 49846424, 49659032, 49473043, 49288442, 49105214, 48923342], [17849481, 17783858, 17718716, 17654049, 17589853, 17526121, 17462850, 17400034, 17337668]]
private lemma es_nd_256_9 : es_256_9.Nodup := by decide
private lemma es_eq_256_9 : es_256_9.toFinset = exponentsFast8 9 256 := by decide
private lemma p_ub_256_9 : 1000000 * (es_256_9.map (fun e => 39 ^ e * 50 ^ (256 - e))).sum ≤ 448037 * 50 ^ 256 := by decide
private lemma eps_bound_256_9 : ∀ d : ℕ, d ∈ Icc 1 9 → min (epsilon8 ((9 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((9 : ℝ) / 256)) ≤ ((epNum_256_9[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 127 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((9 : ℝ) / 256)) 100 = 128 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (1 : ℝ) / 256) 100 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 100 128 hv, show Nat.descFactorial 128 100 = 1264792469694706785397792950516382638990596952438860915633678815006003916022662068296637536967167465332536415393087410264509532764102136244828497082022973742776320000000000000000000000000 by decide,
      show epNum_256_9[1 - 1]?.getD 0 = 74198811872 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((9 : ℝ) / 256)) 100 = 128 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (2 : ℝ) / 256) 100 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 100 128 hv, show Nat.descFactorial 128 100 = 1264792469694706785397792950516382638990596952438860915633678815006003916022662068296637536967167465332536415393087410264509532764102136244828497082022973742776320000000000000000000000000 by decide,
      show epNum_256_9[2 - 1]?.getD 0 = 82747062088 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((9 : ℝ) / 256)) 100 = 128 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (3 : ℝ) / 256) 100 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 100 128 hv, show Nat.descFactorial 128 100 = 1264792469694706785397792950516382638990596952438860915633678815006003916022662068296637536967167465332536415393087410264509532764102136244828497082022973742776320000000000000000000000000 by decide,
      show epNum_256_9[3 - 1]?.getD 0 = 91295312303 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (4 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[4 - 1]?.getD 0 = 102991320140 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (5 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[5 - 1]?.getD 0 = 141420917210 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (6 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[6 - 1]?.getD 0 = 179850514280 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (7 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[7 - 1]?.getD 0 = 218280111350 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (8 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[8 - 1]?.getD 0 = 256709708410 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((9 : ℝ) / 256)⌋₊ = 126 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((9 : ℝ) / 256)) 99 = 127 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((9 : ℝ) / 256) (1 + (9 : ℝ) / 256) 99 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 99 127 hv, show Nat.descFactorial 127 99 = 9881191169489896760920257425909239367114038690928600903388115742234405593927047408567480757555995822910440745258495392691480724719547939412722633453304482365440000000000000000000000000 by decide,
      show epNum_256_9[9 - 1]?.getD 0 = 295139305480 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_9 : ∀ r : ℕ, r ∈ range ((K40 9 256 * 256) / (40 * 9) + 1) → ∀ d : ℕ, d ∈ Icc 1 9 → (K40 9 256 * 256 - 40 * r * 9) * 1000000000 ≤ ((ratTable_256_9[r]?.getD [])[d - 1]?.getD 0) * (K40 9 256 * (d + r * 9)) := by decide
private lemma gf_val_256_9 : 6192 * midGFTermNat 9 256 ((K40 9 256 * 256) / (40 * 9)) 39 50 448037 1000000 epNum_256_9 ratTable_256_9 * 1000000000 ≤ 47959 * 319 * (1000000 - 448037) ^ ((K40 9 256 * 256) / (40 * 9)) * 39 ^ (256 + 9) * 100000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_9 (N : ℕ) : lamScale 9 256 * scaleSumK8 9 256 N (fun d => min (epsilon8 ((9 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((9 : ℝ) / 256))) ≤ (47959 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 9 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 9 256 ≤ (6192 : ℝ) / (319 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 9 256 100000000000000000000000000000000000000000000000000000 1000000000 47959 1000000000 6192 319 39 50 448037 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_9 es_nd_256_9 es_eq_256_9 p_ub_256_9 ratTable_256_9 epNum_256_9 eps_bound_256_9 rat_bound_256_9 gf_val_256_9 N

private def es_256_10 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_10 : List ℕ := [8332801958, 9580227401, 10827652844, 12075078286, 13322503729, 14569929172, 15817354615, 20601383313, 26199585300, 31797787286]
private def ratTable_256_10 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000], [22427061311, 20558139535, 18976744187, 17621262459, 16446511628, 15418604652, 14511627907, 13705426357, 12984088128, 12334883721], [11304540421, 10790697675, 10321536906, 9891472869, 9495813954, 9130590340, 8792420328, 8478405316, 8186046512, 7913178295], [7357839460, 7127906977, 6911909796, 6708618332, 6516943522, 6335917313, 6164676305, 6002447981, 5848539058, 5702325582], [5336358480, 5209302326, 5088155760, 4972515857, 4862015504, 4756319515, 4655121228, 4558139535, 4465116280, 4375813954], [4107615140, 4028622541, 3952610795, 3879414299, 3808879493, 3740863788, 3675234599, 3611868485, 3550650375, 3491472869], [3281738468, 3228807202, 3177556294, 3127906977, 3079785331, 3033121917, 2987851441, 2943912449, 2901247051, 2859800665], [2688503112, 2651162791, 2614845493, 2579509743, 2545116280, 2511627907, 2479009363, 2447227192, 2416249633, 2386046512], [2241745622, 2214407261, 2187727655, 2161683278, 2136251710, 2111411574, 2087142476, 2063424948, 2040240398, 2017571060], [1893176591, 1872598585, 1852463116, 1832756062, 1813463893, 1794573644, 1776072885, 1757949692, 1740192624, 1722790698], [1613631131, 1597811218, 1582298488, 1567084079, 1552159469, 1537516455, 1523147142, 1509043928, 1495199488, 1481606766], [1384454222, 1372093024, 1359950608, 1348021216, 1336299293, 1324779471, 1313456570, 1302325582, 1291381669, 1280620156], [1193157794, 1183377812, 1173756854, 1164291073, 1154976745, 1145810263, 1136788135, 1127906977, 1119163512, 1110554562], [1031066928, 1023255814, 1015562162, 1007983340, 1000516796, 993160055, 985910712, 978766431, 971724946, 964784054], [891967673, 885686211, 879492601, 873385013, 867361669, 861420835, 855560829, 849780013, 844076792, 838449613], [771292161, 766217871, 761209911, 756266989, 751387847, 746571259, 741816028, 737120990, 732485009, 727906977], [665607396, 661498709, 657440434, 653431651, 649471459, 645558981, 641693358, 637873755, 634099354, 630369358], [572283422, 568956193, 565667429, 562416467, 559202658, 556025370, 552883984, 549777894, 546706510, 543669251], [489271490, 486583185, 483924260, 481294237, 478692647, 476119030, 473572939, 471053934, 468561585, 466095472], [414951906, 412790698, 410651886, 408535124, 406440072, 404366398, 402313777, 400281889, 398270422, 396279070], [348027306, 346304398, 344598465, 342909257, 341236529, 339580041, 337939558, 336314848, 334705686, 333111850], [287446270, 286090391, 284747244, 283416649, 282098432, 280792421, 279498447, 278216344, 276945949, 275687104], [232347680, 231301069, 230263844, 229235881, 228217055, 227207245, 226206332, 225214199, 224230731, 223255814], [182019531, 181234964, 180457132, 179685948, 178921327, 178163185, 177411442, 176666016, 175926827, 175193799], [135867992, 135306554, 134749737, 134197484, 133649739, 133106448, 132567555, 132033009, 131502756, 130976745], [93393867, 93023256, 92655575, 92290790, 91928865, 91569768, 91213465, 90859925, 90509114, 90161002], [54174464, 53967691, 53762491, 53558845, 53356736, 53156147, 52957060, 52759459, 52563327, 52368648], [17849481, 17783858, 17718716, 17654049, 17589853, 17526121, 17462850, 17400034, 17337668, 17275748]]
private lemma es_nd_256_10 : es_256_10.Nodup := by decide
private lemma es_eq_256_10 : es_256_10.toFinset = exponentsFast8 10 256 := by decide
private lemma p_ub_256_10 : 1000000 * (es_256_10.map (fun e => 199 ^ e * 250 ^ (256 - e))).sum ≤ 443457 * 250 ^ 256 := by decide
private lemma eps_bound_256_10 : ∀ d : ℕ, d ∈ Icc 1 10 → min (epsilon8 ((10 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((10 : ℝ) / 256)) ≤ ((epNum_256_10[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 114 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (1 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[1 - 1]?.getD 0 = 8332801958 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 114 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (2 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[2 - 1]?.getD 0 = 9580227401 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 114 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (3 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[3 - 1]?.getD 0 = 10827652844 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 114 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (4 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[4 - 1]?.getD 0 = 12075078286 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (5 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[5 - 1]?.getD 0 = 13322503729 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (6 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[6 - 1]?.getD 0 = 14569929172 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((10 : ℝ) / 256)) 90 = 115 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (7 : ℝ) / 256) 90 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 90 115 hv, show Nat.descFactorial 115 90 = 18857933619116027165623843201037414595189760564088099242372656500040380128661326088282467542638366411392872289580553446057969333789577537650688000000000000000000000 by decide,
      show epNum_256_10[7 - 1]?.getD 0 = 15817354615 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((10 : ℝ) / 256)) 89 = 114 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (8 : ℝ) / 256) 89 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 89 114 hv, show Nat.descFactorial 114 89 = 163982031470574149266294288704673170392954439687722602107588317391655479379663705115499717762072751403416280778961334313547559424257195979571200000000000000000000 by decide,
      show epNum_256_10[8 - 1]?.getD 0 = 20601383313 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((10 : ℝ) / 256)) 89 = 114 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (9 : ℝ) / 256) 89 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 89 114 hv, show Nat.descFactorial 114 89 = 163982031470574149266294288704673170392954439687722602107588317391655479379663705115499717762072751403416280778961334313547559424257195979571200000000000000000000 by decide,
      show epNum_256_10[9 - 1]?.getD 0 = 26199585300 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((10 : ℝ) / 256)⌋₊ = 113 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((10 : ℝ) / 256)) 89 = 114 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((10 : ℝ) / 256) (1 + (10 : ℝ) / 256) 89 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 89 114 hv, show Nat.descFactorial 114 89 = 163982031470574149266294288704673170392954439687722602107588317391655479379663705115499717762072751403416280778961334313547559424257195979571200000000000000000000 by decide,
      show epNum_256_10[10 - 1]?.getD 0 = 31797787286 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_10 : ∀ r : ℕ, r ∈ range ((K40 10 256 * 256) / (40 * 10) + 1) → ∀ d : ℕ, d ∈ Icc 1 10 → (K40 10 256 * 256 - 40 * r * 10) * 1000000000 ≤ ((ratTable_256_10[r]?.getD [])[d - 1]?.getD 0) * (K40 10 256 * (d + r * 10)) := by decide
private lemma gf_val_256_10 : 18576 * midGFTermNat 10 256 ((K40 10 256 * 256) / (40 * 10)) 199 250 443457 1000000 epNum_256_10 ratTable_256_10 * 1000000000 ≤ 464305 * 937 * (1000000 - 443457) ^ ((K40 10 256 * 256) / (40 * 10)) * 199 ^ (256 + 10) * 1000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_10 (N : ℕ) : lamScale 10 256 * scaleSumK8 10 256 N (fun d => min (epsilon8 ((10 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((10 : ℝ) / 256))) ≤ (464305 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 10 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 10 256 ≤ (18576 : ℝ) / (937 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 10 256 1000000000000000000000000000000000000000000000000 1000000000 464305 1000000000 18576 937 199 250 443457 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_10 es_nd_256_10 es_eq_256_10 p_ub_256_10 ratTable_256_10 epNum_256_10 eps_bound_256_10 rat_bound_256_10 gf_val_256_10 N

private def es_256_11 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_11 : List ℕ := [14254425971, 15474839153, 16695252336, 20242904158, 25743693332, 31244482505, 36745271678, 42246060852, 47746850025, 53247639198, 58748428372]
private def ratTable_256_11 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000, 23272727273], [20480620156, 18905187836, 17554817276, 16384496125, 15360465117, 14456908345, 13653746771, 12935128519, 12288372094, 11703211518, 11171247358], [10240647119, 9813953489, 9421395349, 9059033990, 8723514212, 8411960133, 8121892543, 7851162791, 7597899475, 7360465117, 7137420719], [6626538988, 6437209303, 6258397933, 6089252043, 5929008568, 5776982708, 5632558140, 5495178673, 5364341086, 5239588968, 5120507400], [4779328166, 4675429727, 4575952499, 4480620156, 4389178928, 4301395349, 4217054264, 4135957067, 4057920141, 3982773472, 3910359409], [3657807309, 3593635251, 3531676023, 3471817107, 3413953489, 3357987038, 3303825957, 3251384275, 3200581396, 3151341682, 3103594081], [2904547033, 2861833106, 2820357264, 2780066446, 2740910580, 2702842378, 2665817140, 2629792584, 2594728683, 2560587516, 2527333132], [2363744783, 2333823963, 2304651163, 2276198680, 2248440159, 2221350519, 2194905870, 2169083448, 2143861547, 2119219461, 2095137421], [1956623988, 1934883721, 1913621263, 1892821032, 1872468118, 1852548244, 1833047736, 1813953489, 1795252937, 1776934030, 1758985201], [1639069768, 1622841354, 1606931145, 1591329872, 1576028623, 1561018827, 1546292234, 1531840905, 1517657193, 1503733732, 1490063425], [1384454222, 1372093024, 1359950608, 1348021216, 1336299293, 1324779471, 1313456570, 1302325582, 1291381669, 1280620156, 1270036518], [1175752955, 1166193988, 1156789198, 1147534884, 1138427465, 1129463469, 1120639535, 1111952407, 1103398927, 1094976035, 1086680762], [1001573702, 994099272, 986735573, 979480165, 972330674, 965284800, 958340305, 951495017, 944746826, 938093679, 931533583], [854005168, 848115478, 842306468, 836576492, 830923948, 825347277, 819844962, 814415525, 809057528, 803769570, 798550287], [727381846, 722719142, 718115835, 713570798, 709082932, 704651163, 700274448, 695951766, 691682123, 687464550, 683298098], [617539928, 613842084, 610188262, 606577680, 603009576, 599483205, 595997837, 592552763, 589147287, 585780731, 582452432], [521350677, 518421741, 515525530, 512661499, 509829115, 507027856, 504257212, 501516684, 498805783, 496124032, 493470962], [436417616, 434108528, 431823746, 429562889, 427325582, 425111460, 422920164, 420751342, 418604652, 416479755, 414376322], [360874139, 359069768, 357283351, 355514622, 353763318, 352029184, 350311969, 348611425, 346927312, 345259392, 343607433], [293244740, 291854955, 290478280, 289114533, 287763530, 286425095, 285099053, 283785233, 282483465, 281193587, 279915434], [232347680, 231301069, 230263844, 229235881, 228217055, 227207245, 226206332, 225214199, 224230731, 223255814, 222289339], [177225341, 176464718, 175710595, 174962890, 174221522, 173486410, 172757476, 172034641, 171317830, 170606968, 169901980], [127093502, 126572627, 126056004, 125543582, 125035308, 124531133, 124031008, 123534884, 123042713, 122554449, 122070044], [81303791, 80984953, 80668605, 80354720, 80043267, 79734220, 79427550, 79123230, 78821233, 78521532, 78224102], [39315490, 39167687, 39020992, 38875391, 38730873, 38587425, 38445036, 38303694, 38163388, 38024105, 37885836], [674082, 671649, 669233, 666834, 664452, 662088, 659740, 657409, 655094, 652795, 650513]]
private lemma es_nd_256_11 : es_256_11.Nodup := by decide
private lemma es_eq_256_11 : es_256_11.toFinset = exponentsFast8 11 256 := by decide
private lemma p_ub_256_11 : 1000000 * (es_256_11.map (fun e => 203 ^ e * 250 ^ (256 - e))).sum ≤ 451589 * 250 ^ 256 := by decide
private lemma eps_bound_256_11 : ∀ d : ℕ, d ∈ Icc 1 11 → min (epsilon8 ((11 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((11 : ℝ) / 256)) ≤ ((epNum_256_11[d - 1]?.getD 0 : ℕ) : ℝ) / (1000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((11 : ℝ) / 256)) 82 = 105 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (1 : ℝ) / 256) 82 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 82 105 hv, show Nat.descFactorial 105 82 = 41830266828418146273133685536317297367514161013642735781594947461109092426922762502102669984283197802486917209854228511588352000000000000000000000 by decide,
      show epNum_256_11[1 - 1]?.getD 0 = 14254425971 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((11 : ℝ) / 256)) 82 = 105 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (2 : ℝ) / 256) 82 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 82 105 hv, show Nat.descFactorial 105 82 = 41830266828418146273133685536317297367514161013642735781594947461109092426922762502102669984283197802486917209854228511588352000000000000000000000 by decide,
      show epNum_256_11[2 - 1]?.getD 0 = 15474839153 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((11 : ℝ) / 256)) 82 = 105 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (3 : ℝ) / 256) 82 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 82 105 hv, show Nat.descFactorial 105 82 = 41830266828418146273133685536317297367514161013642735781594947461109092426922762502102669984283197802486917209854228511588352000000000000000000000 by decide,
      show epNum_256_11[3 - 1]?.getD 0 = 16695252336 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (4 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[4 - 1]?.getD 0 = 20242904158 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (5 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[5 - 1]?.getD 0 = 25743693332 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (6 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[6 - 1]?.getD 0 = 31244482505 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (7 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[7 - 1]?.getD 0 = 36745271678 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (8 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[8 - 1]?.getD 0 = 42246060852 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (9 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[9 - 1]?.getD 0 = 47746850025 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (10 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[10 - 1]?.getD 0 = 53247639198 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 256)) / ((11 : ℝ) / 256)⌋₊ = 103 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 256)) / ((11 : ℝ) / 256)) 81 = 104 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((11 : ℝ) / 256) (1 + (11 : ℝ) / 256) 81 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 81 104 hv, show Nat.descFactorial 104 81 = 398383493603982345458416052726831403500134866796597483634237594867705642161169166686692095088411407642732544855754557253222400000000000000000000 by decide,
      show epNum_256_11[11 - 1]?.getD 0 = 58748428372 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_11 : ∀ r : ℕ, r ∈ range ((K40 11 256 * 256) / (40 * 11) + 1) → ∀ d : ℕ, d ∈ Icc 1 11 → (K40 11 256 * 256 - 40 * r * 11) * 1000000000 ≤ ((ratTable_256_11[r]?.getD [])[d - 1]?.getD 0) * (K40 11 256 * (d + r * 11)) := by decide
private lemma gf_val_256_11 : 18576 * midGFTermNat 11 256 ((K40 11 256 * 256) / (40 * 11)) 203 250 451589 1000000 epNum_256_11 ratTable_256_11 * 1000000000 ≤ 2208640 * 917 * (1000000 - 451589) ^ ((K40 11 256 * 256) / (40 * 11)) * 203 ^ (256 + 11) * 1000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_11 (N : ℕ) : lamScale 11 256 * scaleSumK8 11 256 N (fun d => min (epsilon8 ((11 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((11 : ℝ) / 256))) ≤ (2208640 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 11 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 11 256 ≤ (18576 : ℝ) / (917 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 11 256 1000000000000000000000000000000000000000000000 1000000000 2208640 1000000000 18576 917 203 250 451589 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_11 es_nd_256_11 es_eq_256_11 p_ub_256_11 ratTable_256_11 epNum_256_11 eps_bound_256_11 rat_bound_256_11 gf_val_256_11 N

private def es_256_12 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_12 : List ℕ := [89835941266, 100185704085, 110535466903, 120885229730, 131234992550, 141584755360, 151934518180, 171224860500, 217753355200, 264281849910, 310810344610, 357338839310]
private def ratTable_256_12 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000, 23272727273, 21333333334], [18853146854, 17506493507, 16339393940, 15318181819, 14417112300, 13616161617, 12899521532, 12254545455, 11670995671, 11140495868, 10656126483, 10212121213], [9367272728, 9006993007, 8673400674, 8363636364, 8075235110, 7806060607, 7554252200, 7318181819, 7096418733, 6887700535, 6690909091, 6505050506], [6034398035, 5875598087, 5724941725, 5581818182, 5445676275, 5316017317, 5192389007, 5074380166, 4961616162, 4853754941, 4750483559, 4651515152], [4333951763, 4247272728, 4163992870, 4083916084, 4006861064, 3932659933, 3861157025, 3792207793, 3725677831, 3661442007, 3599383668, 3539393940], [3302533533, 3249266863, 3197691198, 3147727273, 3099300700, 3052341598, 3006784261, 2962566845, 2919631094, 2877922078, 2837387965, 2797979798], [2610211707, 2574938575, 2540606061, 2507177034, 2474616293, 2442890443, 2411967780, 2381818182, 2352413020, 2323725056, 2295728369, 2268398269], [2113368984, 2088794927, 2064785789, 2041322315, 2018386109, 1995959596, 1974025975, 1952569170, 1931573803, 1911025146, 1890909091, 1871212122], [1739456420, 1721706865, 1704315887, 1687272728, 1670567057, 1654188949, 1638128862, 1622377623, 1606926407, 1591766724, 1576890400, 1562289563], [1447873228, 1434710744, 1421785422, 1409090910, 1396621079, 1384370016, 1372332016, 1360501568, 1348873349, 1337442219, 1326203209, 1315151516], [1214124719, 1204172877, 1194382853, 1184750734, 1175272728, 1165945166, 1156764496, 1147727273, 1138830163, 1130069931, 1121443443, 1112947659], [1022556391, 1014925374, 1007407408, 1000000000, 992700730, 985507247, 978417267, 971428572, 964539008, 957746479, 951048952, 944444445], [862695925, 856787049, 850958566, 845208846, 839536303, 833939394, 828416617, 822966508, 817587642, 812278631, 807038124, 801864802], [727272728, 722669736, 718124643, 713636364, 709203840, 704826039, 700501953, 696230599, 692011020, 687842279, 683723463, 679653680], [611081227, 607486632, 603934078, 600422833, 596952181, 593521422, 590129871, 586776860, 583461737, 580183862, 576942611, 573737374], [510296334, 507492508, 504719325, 501976285, 499262900, 496578691, 493923190, 491295939, 488696489, 486124402, 483579248, 481060607], [422044277, 419868792, 417715618, 415584416, 413474851, 411386594, 409319324, 407272728, 405246495, 403240325, 401253919, 399286988], [344124169, 342453663, 340799298, 339160840, 337538061, 335930736, 334338648, 332761579, 331199318, 329651657, 328118394, 326599327], [274821953, 273561302, 272312163, 271074381, 269847800, 268632269, 267427640, 266233767, 265050506, 263877716, 262715259, 261562999], [212782851, 211857708, 210940575, 210031348, 209129926, 208236209, 207350097, 206471495, 205600307, 204736441, 203879803, 203030304], [156921917, 156273479, 155630378, 154992549, 154359926, 153732447, 153110048, 152492669, 151880249, 151272728, 150670048, 150072151], [106360044, 105941303, 105525847, 105113637, 104704634, 104298802, 103896104, 103496504, 103099966, 102706454, 102315936, 101928375], [60377359, 60150376, 59925094, 59701493, 59479554, 59259260, 59040591, 58823530, 58608059, 58394161, 58181819, 57971015], [18378734, 18312623, 18246986, 18181819, 18117115, 18052870, 17989079, 17925737, 17862839, 17800382, 17738360, 17676768]]
private lemma es_nd_256_12 : es_256_12.Nodup := by decide
private lemma es_eq_256_12 : es_256_12.toFinset = exponentsFast8 12 256 := by decide
private lemma p_ub_256_12 : 1000000 * (es_256_12.map (fun e => 207 ^ e * 250 ^ (256 - e))).sum ≤ 472104 * 250 ^ 256 := by decide
private lemma eps_bound_256_12 : ∀ d : ℕ, d ∈ Icc 1 12 → min (epsilon8 ((12 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((12 : ℝ) / 256)) ≤ ((epNum_256_12[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 95 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (1 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[1 - 1]?.getD 0 = 89835941266 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 95 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (2 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[2 - 1]?.getD 0 = 100185704085 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 95 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (3 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[3 - 1]?.getD 0 = 110535466903 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 95 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (4 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[4 - 1]?.getD 0 = 120885229730 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (5 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[5 - 1]?.getD 0 = 131234992550 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (6 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[6 - 1]?.getD 0 = 141584755360 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((12 : ℝ) / 256)) 75 = 96 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (7 : ℝ) / 256) 75 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 75 96 hv, show Nat.descFactorial 96 75 = 19410053773094655907139096568905453479513194701675409715654183686669020671296655582723776595362586877087893684224000000000000000000 by decide,
      show epNum_256_12[7 - 1]?.getD 0 = 151934518180 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((12 : ℝ) / 256)) 74 = 95 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (8 : ℝ) / 256) 74 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 74 95 hv, show Nat.descFactorial 95 74 = 202188060136402665699365589259431807078262444809118851204731080069468965326006828986706006201693613302998892544000000000000000000 by decide,
      show epNum_256_12[8 - 1]?.getD 0 = 171224860500 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((12 : ℝ) / 256)) 74 = 95 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (9 : ℝ) / 256) 74 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 74 95 hv, show Nat.descFactorial 95 74 = 202188060136402665699365589259431807078262444809118851204731080069468965326006828986706006201693613302998892544000000000000000000 by decide,
      show epNum_256_12[9 - 1]?.getD 0 = 217753355200 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((12 : ℝ) / 256)) 74 = 95 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (10 : ℝ) / 256) 74 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 74 95 hv, show Nat.descFactorial 95 74 = 202188060136402665699365589259431807078262444809118851204731080069468965326006828986706006201693613302998892544000000000000000000 by decide,
      show epNum_256_12[10 - 1]?.getD 0 = 264281849910 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 256)) / ((12 : ℝ) / 256)) 74 = 95 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (11 : ℝ) / 256) 74 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 74 95 hv, show Nat.descFactorial 95 74 = 202188060136402665699365589259431807078262444809118851204731080069468965326006828986706006201693613302998892544000000000000000000 by decide,
      show epNum_256_12[11 - 1]?.getD 0 = 310810344610 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 256)) / ((12 : ℝ) / 256)⌋₊ = 94 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 256)) / ((12 : ℝ) / 256)) 74 = 95 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((12 : ℝ) / 256) (1 + (12 : ℝ) / 256) 74 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 74 95 hv, show Nat.descFactorial 95 74 = 202188060136402665699365589259431807078262444809118851204731080069468965326006828986706006201693613302998892544000000000000000000 by decide,
      show epNum_256_12[12 - 1]?.getD 0 = 357338839310 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_12 : ∀ r : ℕ, r ∈ range ((K40 12 256 * 256) / (40 * 12) + 1) → ∀ d : ℕ, d ∈ Icc 1 12 → (K40 12 256 * 256 - 40 * r * 12) * 1000000000 ≤ ((ratTable_256_12[r]?.getD [])[d - 1]?.getD 0) * (K40 12 256 * (d + r * 12)) := by decide
private lemma gf_val_256_12 : 6336 * midGFTermNat 12 256 ((K40 12 256 * 256) / (40 * 12)) 207 250 472104 1000000 epNum_256_12 ratTable_256_12 * 1000000000 ≤ 5874930 * 427 * (1000000 - 472104) ^ ((K40 12 256 * 256) / (40 * 12)) * 207 ^ (256 + 12) * 10000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_12 (N : ℕ) : lamScale 12 256 * scaleSumK8 12 256 N (fun d => min (epsilon8 ((12 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((12 : ℝ) / 256))) ≤ (5874930 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 12 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 12 256 ≤ (6336 : ℝ) / (427 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 12 256 10000000000000000000000000000000000000000000 1000000000 5874930 1000000000 6336 427 207 250 472104 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_12 es_nd_256_12 es_eq_256_12 p_ub_256_12 ratTable_256_12 epNum_256_12 eps_bound_256_12 rat_bound_256_12 gf_val_256_12 N

private def es_256_13 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_13 : List ℕ := [16814501477, 18043631702, 19272761927, 20801919842, 25972468983, 31522141842, 37071814701, 42621487561, 48171160420, 53720833280, 59270506139, 64820178999, 70369851858]
private def ratTable_256_13 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000, 23272727273, 21333333334, 19692307693], [17441558442, 16278787879, 15261363637, 14363636364, 13565656566, 12851674642, 12209090910, 11627705628, 11099173554, 10616600791, 10174242425, 9767272728, 9391608392], [8606060607, 8298701299, 8012539185, 7745454546, 7495601174, 7261363637, 7041322315, 6834224599, 6638961039, 6454545455, 6280098281, 6114832536, 5958041959], [5513636364, 5379157428, 5251082252, 5128964060, 5012396695, 4901010102, 4794466404, 4692456480, 4594696970, 4500927644, 4410909091, 4324420678, 4241258742], [3938250429, 3865319866, 3795041323, 3727272728, 3661881978, 3598746082, 3537750386, 3478787879, 3421758570, 3366568915, 3313131314, 3261363637, 3211188812], [2983471075, 2938941656, 2895721926, 2853754941, 2812987013, 2773367478, 2734848485, 2697384807, 2660933661, 2625454546, 2590909091, 2557260921, 2524475525], [2342922900, 2313636364, 2285072952, 2257206209, 2230010953, 2203463204, 2177540107, 2152219874, 2127481714, 2103305786, 2079673136, 2056565657, 2033966034], [1883399210, 1863147606, 1843326886, 1823923445, 1804924243, 1786316777, 1768089054, 1750229569, 1732727273, 1715571558, 1698752229, 1682259489, 1666083917], [1537662338, 1523156090, 1508920986, 1494949495, 1481234362, 1467768596, 1454545455, 1441558442, 1428801288, 1416267943, 1403952570, 1391849530, 1379953380], [1268104777, 1257448434, 1246969697, 1236664163, 1226527571, 1216555802, 1206744869, 1197090910, 1187590188, 1178239084, 1169034091, 1159971812, 1151048952], [1052047190, 1044077135, 1036226931, 1028493895, 1020875421, 1013368984, 1005972131, 998682477, 991497711, 984415585, 977433914, 970550577, 963763510], [875000000, 868965518, 863013699, 857142858, 851351352, 845637584, 840000000, 834437087, 828947369, 823529412, 818181819, 812903226, 807692308], [727272728, 722669736, 718124643, 713636364, 709203840, 704826039, 700501953, 696230599, 692011020, 687842279, 683723463, 679653680, 675632061], [602139038, 598617757, 595137421, 591697321, 588296761, 584935065, 581611571, 578325630, 575076609, 571863891, 568686869, 565544953, 562437563], [494783905, 492094862, 489434890, 486803520, 484200292, 481624759, 479076480, 476555024, 474059972, 471590910, 469147433, 466729148, 464335665], [401669759, 399630827, 397612489, 395614436, 393636364, 391677974, 389738974, 387819078, 385918004, 384035477, 382171227, 380324990, 378496504], [320139191, 318614719, 317104697, 315608920, 314127188, 312659304, 311205074, 309764310, 308336825, 306922436, 305520964, 304132232, 302756068], [248157249, 247044436, 245941559, 244848485, 243765085, 242691230, 241626795, 240571656, 239525692, 238488784, 237460816, 236441670, 235431236], [184139265, 183359014, 182585348, 181818182, 181057437, 180303031, 179554885, 178812923, 178077067, 177347243, 176623377, 175905396, 175193228], [126832845, 126323476, 125818182, 125316915, 124819625, 124326267, 123836794, 123351159, 122869319, 122391228, 121916843, 121446122, 120979021], [75235110, 74947953, 74662980, 74380166, 74099486, 73820916, 73544434, 73270014, 72997635, 72727273, 72458907, 72192514, 71928072], [28533511, 28429753, 28326746, 28224484, 28122957, 28022158, 27922078, 27822712, 27724050, 27626085, 27528810, 27432217, 27336301]]
private lemma es_nd_256_13 : es_256_13.Nodup := by decide
private lemma es_eq_256_13 : es_256_13.toFinset = exponentsFast8 13 256 := by decide
private lemma p_ub_256_13 : 1000000 * (es_256_13.map (fun e => 21 ^ e * 25 ^ (256 - e))).sum ≤ 467279 * 25 ^ 256 := by decide
private lemma eps_bound_256_13 : ∀ d : ℕ, d ∈ Icc 1 13 → min (epsilon8 ((13 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((13 : ℝ) / 256)) ≤ ((epNum_256_13[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((13 : ℝ) / 256)) 70 = 89 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (1 : ℝ) / 256) 70 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 70 89 hv, show Nat.descFactorial 89 70 = 135705878045458103517003084262253180479395996671827453334141361274144951353957380835387604178831828582400000000000000000 by decide,
      show epNum_256_13[1 - 1]?.getD 0 = 16814501477 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((13 : ℝ) / 256)) 70 = 89 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (2 : ℝ) / 256) 70 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 70 89 hv, show Nat.descFactorial 89 70 = 135705878045458103517003084262253180479395996671827453334141361274144951353957380835387604178831828582400000000000000000 by decide,
      show epNum_256_13[2 - 1]?.getD 0 = 18043631702 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((13 : ℝ) / 256)) 70 = 89 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (3 : ℝ) / 256) 70 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 70 89 hv, show Nat.descFactorial 89 70 = 135705878045458103517003084262253180479395996671827453334141361274144951353957380835387604178831828582400000000000000000 by decide,
      show epNum_256_13[3 - 1]?.getD 0 = 19272761927 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 89 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (4 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 89 hv, show Nat.descFactorial 89 69 = 6785293902272905175850154213112659023969799833591372666707068063707247567697869041769380208941591429120000000000000000 by decide,
      show epNum_256_13[4 - 1]?.getD 0 = 20801919842 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (5 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[5 - 1]?.getD 0 = 25972468983 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (6 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[6 - 1]?.getD 0 = 31522141842 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (7 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[7 - 1]?.getD 0 = 37071814701 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (8 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[8 - 1]?.getD 0 = 42621487561 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (9 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[9 - 1]?.getD 0 = 48171160420 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (10 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[10 - 1]?.getD 0 = 53720833280 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (11 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[11 - 1]?.getD 0 = 59270506139 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (12 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[12 - 1]?.getD 0 = 64820178999 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 256)) / ((13 : ℝ) / 256)⌋₊ = 87 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 256)) / ((13 : ℝ) / 256)) 69 = 88 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((13 : ℝ) / 256) (1 + (13 : ℝ) / 256) 69 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 69 88 hv, show Nat.descFactorial 88 69 = 1524785146578180938393293081598350342465123558110420823979116418810617430943341357700984316616087961600000000000000000 by decide,
      show epNum_256_13[13 - 1]?.getD 0 = 70369851858 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_13 : ∀ r : ℕ, r ∈ range ((K40 13 256 * 256) / (40 * 13) + 1) → ∀ d : ℕ, d ∈ Icc 1 13 → (K40 13 256 * 256 - 40 * r * 13) * 1000000000 ≤ ((ratTable_256_13[r]?.getD [])[d - 1]?.getD 0) * (K40 13 256 * (d + r * 13)) := by decide
private lemma gf_val_256_13 : 19008 * midGFTermNat 13 256 ((K40 13 256 * 256) / (40 * 13)) 21 25 467279 1000000 epNum_256_13 ratTable_256_13 * 1000000000 ≤ 10162921 * 1261 * (1000000 - 467279) ^ ((K40 13 256 * 256) / (40 * 13)) * 21 ^ (256 + 13) * 10000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_13 (N : ℕ) : lamScale 13 256 * scaleSumK8 13 256 N (fun d => min (epsilon8 ((13 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((13 : ℝ) / 256))) ≤ (10162921 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 13 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 13 256 ≤ (19008 : ℝ) / (1261 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 13 256 10000000000000000000000000000000000000000 1000000000 10162921 1000000000 19008 1261 21 25 467279 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_13 es_nd_256_13 es_eq_256_13 p_ub_256_13 ratTable_256_13 epNum_256_13 eps_bound_256_13 rat_bound_256_13 gf_val_256_13 N

private def es_256_14 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_14 : List ℕ := [15617588332, 18954679855, 22291771379, 25628862903, 28965954426, 32303045950, 35640137474, 38977228998, 42314320521, 45651412045, 48988503569, 52325595093, 55662686616, 58999778140]
private def ratTable_256_14 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000, 23272727273, 21333333334, 19692307693, 18285714286], [16218181819, 15204545455, 14310160428, 13515151516, 12803827752, 12163636364, 11584415585, 11057851240, 10577075099, 10136363637, 9730909091, 9356643357, 9010101011, 8688311689], [7949843261, 7684848485, 7436950147, 7204545455, 6986225896, 6780748664, 6587012988, 6404040405, 6230958231, 6066985646, 5911421912, 5763636364, 5623059867, 5489177490], [5065539113, 4950413224, 4840404041, 4735177866, 4634429401, 4537878788, 4445269017, 4356363637, 4270944742, 4188811189, 4109777016, 4033670034, 3960330579, 3889610390], [3598086125, 3536050157, 3476117104, 3418181819, 3362146051, 3307917889, 3255411256, 3204545455, 3155244756, 3107438017, 3061058345, 3016042781, 2972332016, 2929870130], [2709346992, 2671717172, 2635118307, 2599508600, 2564848485, 2531100479, 2498229044, 2466200467, 2434982739, 2404545455, 2374859709, 2345898005, 2317634174, 2290043291], [2113368984, 2088794927, 2064785789, 2041322315, 2018386109, 1995959596, 1974025975, 1952569170, 1931573803, 1911025146, 1890909091, 1871212122, 1851921275, 1833024119], [1685950414, 1669090910, 1652565257, 1636363637, 1620476611, 1604895105, 1589610390, 1574614066, 1559898046, 1545454546, 1531276064, 1517355372, 1503685504, 1490259741], [1364440869, 1352472090, 1340711463, 1329153606, 1317793318, 1306625578, 1295645531, 1284848485, 1274229903, 1263785395, 1253510717, 1243401760, 1233454546, 1223665224], [1113815319, 1105113637, 1096546864, 1088111889, 1079805691, 1071625345, 1063568011, 1055630937, 1047811448, 1040106952, 1032514931, 1025032939, 1017658601, 1010389611], [912959382, 906530090, 900190719, 893939394, 887774295, 881693649, 875695733, 869778870, 863941428, 858181819, 852498495, 846889953, 841354724, 835891382], [748387097, 743589744, 738853504, 734177216, 729559749, 725000000, 720496895, 716049383, 711656442, 707317074, 703030304, 698795181, 694610779, 690476191], [611081227, 607486632, 603934078, 600422833, 596952181, 593521422, 590129871, 586776860, 583461737, 580183862, 576942611, 573737374, 570567554, 567432568], [494783905, 492094862, 489434890, 486803520, 484200292, 481624759, 479076480, 476555024, 474059972, 471590910, 469147433, 466729148, 464335665, 461966605], [395016152, 393021121, 391046140, 389090910, 387155134, 385238524, 383340798, 381461676, 379600887, 377758165, 375933246, 374125875, 372335799, 370562771], [308487721, 307032591, 305591123, 304163127, 302748415, 301346802, 299958107, 298582152, 297218763, 295867769, 294529001, 293202294, 291887485, 290584416], [232727273, 231697507, 230676813, 229665072, 228662168, 227667985, 226682409, 225705330, 224736637, 223776224, 222823985, 221879816, 220943614, 220015279], [165842526, 165151516, 164466240, 163786627, 163112608, 162444114, 161781077, 161123430, 160471108, 159824047, 159182184, 158545455, 157913800, 157287158], [106360044, 105941303, 105525847, 105113637, 104704634, 104298802, 103896104, 103496504, 103099966, 102706454, 102315936, 101928375, 101543740, 101161996], [53115424, 52917233, 52720514, 52525253, 52331433, 52139038, 51948052, 51758461, 51570248, 51383400, 51197900, 51013735, 50830890, 50649351], [5176319, 5157963, 5139737, 5121639, 5103669, 5085824, 5068103, 5050506, 5033030, 5015674, 4998438, 4981321, 4964319, 4947434]]
private lemma es_nd_256_14 : es_256_14.Nodup := by decide
private lemma es_eq_256_14 : es_256_14.toFinset = exponentsFast8 14 256 := by decide
private lemma p_ub_256_14 : 1000000 * (es_256_14.map (fun e => 213 ^ e * 250 ^ (256 - e))).sum ≤ 468825 * 250 ^ 256 := by decide
private lemma eps_bound_256_14 : ∀ d : ℕ, d ∈ Icc 1 14 → min (epsilon8 ((14 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((14 : ℝ) / 256)) ≤ ((epNum_256_14[d - 1]?.getD 0 : ℕ) : ℝ) / (100000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (1 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[1 - 1]?.getD 0 = 15617588332 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (2 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[2 - 1]?.getD 0 = 18954679855 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (3 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[3 - 1]?.getD 0 = 22291771379 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (4 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[4 - 1]?.getD 0 = 25628862903 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (5 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[5 - 1]?.getD 0 = 28965954426 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (6 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[6 - 1]?.getD 0 = 32303045950 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (7 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[7 - 1]?.getD 0 = 35640137474 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (8 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[8 - 1]?.getD 0 = 38977228998 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (9 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[9 - 1]?.getD 0 = 42314320521 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 81 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (10 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[10 - 1]?.getD 0 = 45651412045 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 80 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (11 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[11 - 1]?.getD 0 = 48988503569 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 80 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (12 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[12 - 1]?.getD 0 = 52325595093 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 80 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (13 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[13 - 1]?.getD 0 = 55662686616 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 256)) / ((14 : ℝ) / 256)⌋₊ = 80 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 256)) / ((14 : ℝ) / 256)) 64 = 82 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((14 : ℝ) / 256) (1 + (14 : ℝ) / 256) 64 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 64 82 hv, show Nat.descFactorial 82 64 = 74248139135644461658519984644039518437162599936946191719226440641697460230922805460462469120000000000000000 by decide,
      show epNum_256_14[14 - 1]?.getD 0 = 58999778140 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_14 : ∀ r : ℕ, r ∈ range ((K40 14 256 * 256) / (40 * 14) + 1) → ∀ d : ℕ, d ∈ Icc 1 14 → (K40 14 256 * 256 - 40 * r * 14) * 1000000000 ≤ ((ratTable_256_14[r]?.getD [])[d - 1]?.getD 0) * (K40 14 256 * (d + r * 14)) := by decide
private lemma gf_val_256_14 : 19008 * midGFTermNat 14 256 ((K40 14 256 * 256) / (40 * 14)) 213 250 468825 1000000 epNum_256_14 ratTable_256_14 * 1000000000 ≤ 11076986 * 1241 * (1000000 - 468825) ^ ((K40 14 256 * 256) / (40 * 14)) * 213 ^ (256 + 14) * 100000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_14 (N : ℕ) : lamScale 14 256 * scaleSumK8 14 256 N (fun d => min (epsilon8 ((14 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((14 : ℝ) / 256))) ≤ (11076986 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 14 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 14 256 ≤ (19008 : ℝ) / (1241 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 14 256 100000000000000000000000000000000000000 1000000000 11076986 1000000000 19008 1241 213 250 468825 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_14 es_nd_256_14 es_eq_256_14 p_ub_256_14 ratTable_256_14 epNum_256_14 eps_bound_256_14 rat_bound_256_14 gf_val_256_14 N

private def es_256_15 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256]
private def epNum_256_15 : List ℕ := [100626473193, 109241753440, 117857033671, 126472313910, 135087594150, 143702874390, 152318154630, 160933434870, 181732822660, 220564622370, 259396422080, 298228221790, 337060021500, 375891821210, 414723620930]
private def ratTable_256_15 : List (List ℕ) := [[256000000000, 128000000000, 85333333334, 64000000000, 51200000000, 42666666667, 36571428572, 32000000000, 28444444445, 25600000000, 23272727273, 21333333334, 19692307693, 18285714286, 17066666667], [15166666667, 14274509804, 13481481482, 12771929825, 12133333334, 11555555556, 11030303031, 10550724638, 10111111112, 9706666667, 9333333334, 8987654321, 8666666667, 8367816092, 8088888889], [7397849463, 7166666667, 6949494950, 6745098040, 6552380953, 6370370371, 6198198199, 6035087720, 5880341881, 5733333334, 5593495935, 5460317461, 5333333334, 5212121213, 5096296297], [4695652174, 4595744681, 4500000000, 4408163266, 4320000000, 4235294118, 4153846154, 4075471699, 4000000000, 3927272728, 3857142858, 3789473685, 3724137932, 3661016950, 3600000000], [3322404372, 3268817205, 3216931217, 3166666667, 3117948718, 3070707071, 3024875622, 2980392157, 2937198068, 2895238096, 2854460094, 2814814815, 2776255708, 2738738739, 2702222223], [2491228071, 2458874459, 2427350428, 2396624473, 2366666667, 2337448560, 2308943090, 2281124498, 2253968254, 2227450981, 2201550388, 2176245211, 2151515152, 2127340824, 2103703704], [1934065935, 1913043479, 1892473119, 1872340426, 1852631579, 1833333334, 1814432990, 1795918368, 1777777778, 1760000000, 1742574258, 1725490197, 1708737865, 1692307693, 1676190477], [1534591195, 1520249222, 1506172840, 1492354741, 1478787879, 1465465466, 1452380953, 1439528024, 1426900585, 1414492754, 1402298851, 1390313391, 1378531074, 1366946779, 1355555556], [1234159780, 1224043716, 1214092141, 1204301076, 1194666667, 1185185186, 1175853019, 1166666667, 1157622740, 1148717949, 1139949110, 1131313132, 1122807018, 1114427861, 1106172840], [1000000000, 992700730, 985507247, 978417267, 971428572, 964539008, 957746479, 951048952, 944444445, 937931035, 931506850, 925170069, 918918919, 912751678, 906666667], [812362031, 807017544, 801742920, 796536797, 791397850, 786324787, 781316349, 776371309, 771488470, 766666667, 761904762, 757201647, 752556238, 747967480, 743434344], [658634539, 654690619, 650793651, 646942801, 643137255, 639376219, 635658915, 631984586, 628352491, 624761905, 621212122, 617702449, 614232210, 610800745, 607407408], [530386741, 527472528, 524590164, 521739131, 518918919, 516129033, 513368984, 510638298, 507936508, 505263158, 502617802, 500000000, 497409327, 494845361, 492307693], [421768708, 419627750, 417508418, 415410386, 413333334, 411276949, 409240925, 407224959, 405228759, 403252033, 401294499, 399355878, 397435898, 395534291, 393650794], [328593997, 327044026, 325508608, 323987539, 322480621, 320987655, 319508449, 318042814, 316590564, 315151516, 313725491, 312312313, 310911809, 309523810, 308148149], [247787611, 246696036, 245614036, 244541485, 243478261, 242424243, 241379311, 240343348, 239316240, 238297873, 237288136, 236286920, 235294118, 234309624, 233333334], [177040111, 176308540, 175582991, 174863388, 174149660, 173441735, 172739542, 172043011, 171352075, 170666667, 169986720, 169312170, 168642952, 167979003, 167320262], [114583334, 114137484, 113695091, 113256114, 112820513, 112388251, 111959288, 111533587, 111111112, 110691824, 110275690, 109862672, 109452737, 109045849, 108641976], [59040591, 58823530, 58608059, 58394161, 58181819, 57971015, 57761733, 57553957, 57347671, 57142858, 56939502, 56737589, 56537103, 56338029, 56140351], [9324010, 9291522, 9259260, 9227221, 9195403, 9163803, 9132421, 9101252, 9070295, 9039549, 9009010, 8978676, 8948546, 8918618, 8888889]]
private lemma es_nd_256_15 : es_256_15.Nodup := by decide
private lemma es_eq_256_15 : es_256_15.toFinset = exponentsFast8 15 256 := by decide
private lemma p_ub_256_15 : 1000000 * (es_256_15.map (fun e => 108 ^ e * 125 ^ (256 - e))).sum ≤ 476258 * 125 ^ 256 := by decide
private lemma eps_bound_256_15 : ∀ d : ℕ, d ∈ Icc 1 15 → min (epsilon8 ((15 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((15 : ℝ) / 256)) ≤ ((epNum_256_15[d - 1]?.getD 0 : ℕ) : ℝ) / (10000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (1 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 76 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (1 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (1 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[1 - 1]?.getD 0 = 100626473193 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (2 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 76 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (2 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (2 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[2 - 1]?.getD 0 = 109241753440 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (3 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 76 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (3 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (3 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[3 - 1]?.getD 0 = 117857033671 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (4 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 76 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (4 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (4 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[4 - 1]?.getD 0 = 126472313910 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (5 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (5 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (5 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[5 - 1]?.getD 0 = 135087594150 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (6 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (6 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (6 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[6 - 1]?.getD 0 = 143702874390 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (7 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (7 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (7 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[7 - 1]?.getD 0 = 152318154630 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (8 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (8 : ℝ) / 256)) / ((15 : ℝ) / 256)) 60 = 77 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (8 : ℝ) / 256) 60 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 60 77 hv, show Nat.descFactorial 77 60 = 408176057291237654129602717613810134702918446397065763012189628020509589276760997888000000000000000 by decide,
      show epNum_256_15[8 - 1]?.getD 0 = 160933434870 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (9 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (9 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (9 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[9 - 1]?.getD 0 = 181732822660 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (10 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (10 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (10 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[10 - 1]?.getD 0 = 220564622370 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (11 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (11 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (11 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[11 - 1]?.getD 0 = 259396422080 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (12 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (12 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (12 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[12 - 1]?.getD 0 = 298228221790 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (13 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (13 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (13 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[13 - 1]?.getD 0 = 337060021500 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (14 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (14 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (14 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[14 - 1]?.getD 0 = 375891821210 by decide]
    norm_num [T, Hstar]
  · apply min_le_of_left_le
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have ha : ⌊(T - (1 + (15 : ℝ) / 256)) / ((15 : ℝ) / 256)⌋₊ = 75 :=
      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    have hv : Erdos708H97.maximizingVertex ((T - (1 + (15 : ℝ) / 256)) / ((15 : ℝ) / 256)) 59 = 76 := by
      unfold Erdos708H97.maximizingVertex
      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])
    apply (epsilon8_le_moment ((15 : ℝ) / 256) (1 + (15 : ℝ) / 256) 59 (by rw [momentRange8, ha]; norm_num)).trans
    rw [momentBound8_eq_desc _ _ 59 76 hv, show Nat.descFactorial 76 59 = 5300987757029060443241593735244287463674265537624230688469995169097527133464428544000000000000000 by decide,
      show epNum_256_15[15 - 1]?.getD 0 = 414723620930 by decide]
    norm_num [T, Hstar]
private lemma rat_bound_256_15 : ∀ r : ℕ, r ∈ range ((K40 15 256 * 256) / (40 * 15) + 1) → ∀ d : ℕ, d ∈ Icc 1 15 → (K40 15 256 * 256 - 40 * r * 15) * 1000000000 ≤ ((ratTable_256_15[r]?.getD [])[d - 1]?.getD 0) * (K40 15 256 * (d + r * 15)) := by decide
private lemma gf_val_256_15 : 1296 * midGFTermNat 15 256 ((K40 15 256 * 256) / (40 * 15)) 108 125 476258 1000000 epNum_256_15 ratTable_256_15 * 1000000000 ≤ 10892499 * 107 * (1000000 - 476258) ^ ((K40 15 256 * 256) / (40 * 15)) * 108 ^ (256 + 15) * 10000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_256_15 (N : ℕ) : lamScale 15 256 * scaleSumK8 15 256 N (fun d => min (epsilon8 ((15 : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 ((15 : ℝ) / 256))) ≤ (10892499 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 15 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 15 256 ≤ (1296 : ℝ) / (107 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  exact numeric_midgf_scale_bound_nat 15 256 10000000000000000000000000000000000000 1000000000 10892499 1000000000 1296 107 108 125 476258 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_256_15 es_nd_256_15 es_eq_256_15 p_ub_256_15 ratTable_256_15 epNum_256_15 eps_bound_256_15 rat_bound_256_15 gf_val_256_15 N

private def es_512_8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_8 : List ℕ := List.replicate 8 3024000
private def ratTable_512_8 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000], [56021680217, 50419512196, 45835920178, 42016260163, 38784240151, 36013937283, 33613008131, 31512195122], [29199426112, 27577235773, 26125802311, 24819512196, 23637630663, 22563192905, 21582184518, 20682926830], [19543414635, 18791744841, 18095754291, 17449477352, 16847771237, 16286178862, 15760818254, 15268292683], [14569105692, 14140602583, 13736585366, 13355013551, 12994067238, 12652118101, 12327704816, 12019512196], [11535990482, 11261324042, 10999432786, 10749445677, 10510569106, 10282078473, 10063310846, 9853658537], [9493280239, 9303414635, 9120994740, 8945590995, 8776806259, 8614272810, 8457649668, 8306620210], [8023962345, 7885618167, 7751963622, 7622764228, 7497800880, 7376868608, 7259775455, 7146341464], [6916322702, 6811529934, 6709865308, 6611190818, 6515376459, 6422299652, 6331844727, 6243902440], [6051453392, 5969676995, 5890081301, 5812580232, 5737092177, 5663539713, 5591849337, 5521951220], [5357422464, 5292088043, 5228327946, 5166085947, 5105308465, 5045944413, 4987945052, 4931263859], [4788161141, 4734959350, 4682926830, 4632025451, 4582218726, 4533471718, 4485750963, 4439024391], [4312798592, 4268790444, 4225671348, 4183414635, 4141994688, 4101386897, 4061567606, 4022514072], [3909872242, 3872986655, 3836790518, 3801264680, 3766390692, 3732150777, 3698527797, 3665505227], [3563997410, 3532734275, 3502014847, 3471825064, 3442151345, 3412980571, 3384300062, 3356097561], [3263858094, 3237105158, 3210787230, 3184893785, 3159414635, 3134339915, 3109660073, 3085365854], [3000945359, 2977861164, 2955129399, 2932742055, 2910691363, 2888969786, 2867570010, 2846484936], [2768737761, 2748674444, 2728899807, 2709407666, 2690192009, 2671246995, 2652566946, 2634146342], [2562153070, 2544604077, 2527293845, 2510217535, 2493370438, 2476747968, 2460345664, 2444159179], [2377172008, 2361735826, 2346498820, 2331457161, 2316607116, 2301945045, 2287467403, 2273170732], [2210574156, 2196928636, 2183450547, 2170136824, 2156984479, 2143990597, 2131152330, 2118466899], [2059748882, 2047632712, 2035658252, 2023823029, 2012124630, 2000560696, 1989128920, 1977827051], [1922557531, 1911756646, 1901076441, 1890514906, 1880070072, 1869740017, 1859522858, 1849416756], [1797231378, 1787568844, 1778009652, 1768552154, 1759194735, 1749935816, 1740773848, 1731707318], [1682294958, 1673623335, 1665040651, 1656545546, 1648136685, 1639812762, 1631572497, 1623414635], [1576507706, 1568703212, 1560975610, 1553323769, 1545746580, 1538242956, 1530811830, 1523452158], [1478818999, 1471777004, 1464801758, 1457892315, 1451047750, 1444267153, 1437549632, 1430894309], [1388333147, 1381964646, 1375654305, 1369401331, 1363204945, 1357064382, 1350978891, 1344947736], [1304281843, 1298510685, 1292790373, 1287120240, 1281499628, 1275927890, 1270404393, 1264928512], [1226002303, 1220762977, 1215568241, 1210417528, 1205310281, 1200245953, 1195224003, 1190243903], [1152919745, 1148155614, 1143430694, 1138744503, 1134096566, 1129486417, 1124913598, 1120377656], [1084533255, 1080195122, 1075891556, 1071622145, 1067386485, 1063184176, 1059014826, 1054878049], [1020404290, 1016449235, 1012524720, 1008630394, 1004765910, 1000930926, 997125105, 993348116], [960147262, 956537686, 952955148, 949399345, 945869980, 942366758, 938889389, 935437590], [903421782, 900124622, 896851442, 893601980, 890375980, 887173189, 883993357, 880836237], [849926222, 846912299, 843919676, 840948128, 837997433, 835067372, 832157730, 829268293], [799392354, 796635829, 793898249, 791179419, 788479148, 785797246, 783133527, 780487805], [751580850, 749058766, 746553553, 744065041, 741593064, 739137458, 736698061, 734274712], [706277490, 703969393, 701676333, 699398163, 697134739, 694885917, 692651557, 690431520], [663289956, 661177568, 659078591, 656992900, 654920367, 652860869, 650814283, 648780488], [622445103, 620512044, 618590954, 616681723, 614784241, 612898399, 611024092, 609161214], [583586627, 581818182, 580060423, 578313254, 576576577, 574850300, 573134329, 571428572], [546573063, 544955983, 543348443, 541750359, 540161648, 538582228, 537012018, 535450936], [511276070, 509798393, 508329234, 506868517, 505416172, 503972126, 502536308, 501108648], [477578941, 476229848, 474888355, 473554399, 472227916, 470908844, 469597120, 468292683], [445375313, 444144994, 442921455, 441704637, 440494488, 439290951, 438093973, 436903500], [414568049, 413447594, 412333180, 411224758, 410122279, 409025695, 407934960, 406850026], [385068254, 384049555, 383036232, 382028242, 381025543, 380028094, 379035854, 378048781], [356794426, 355870088, 354950527, 354035706, 353125588, 352220138, 351319319, 350423097], [329671694, 328834964, 328002470, 327174181, 326350065, 325530090, 324714225, 323902440], [303631166, 302875865, 302124312, 301376480, 300632340, 299891866, 299155031, 298421808], [278609339, 277929804, 277253576, 276580630, 275910944, 275244492, 274581252, 273921201], [254547582, 253938616, 253332558, 252729385, 252129078, 251531615, 250936978, 250345145], [231391679, 230848506, 230307877, 229769775, 229234181, 228701078, 228170449, 227642277], [209091422, 208609644, 208130082, 207652719, 207177541, 206704533, 206233680, 205764967], [187600244, 187175809, 186753290, 186332675, 185913950, 185497102, 185082120, 184668990], [166874899, 166504066, 166134877, 165767322, 165401390, 165037069, 164674351, 164313223], [146875167, 146554479, 146235188, 145917286, 145600762, 145285609, 144971817, 144659378], [127563599, 127289857, 127017288, 126745883, 126475636, 126206539, 125938585, 125671766], [108905276, 108675518, 108446727, 108218898, 107992024, 107766099, 107541118, 107317074], [90867604, 90679082, 90491340, 90304375, 90118180, 89932752, 89748085, 89564175], [73420121, 73270284, 73121058, 72972438, 72824420, 72677003, 72530180, 72383950], [56534328, 56420806, 56307738, 56195122, 56082957, 55971238, 55859963, 55749129], [40183531, 40104117, 40025016, 39946227, 39867747, 39789575, 39711709, 39634147], [24342700, 24295341, 24248165, 24201173, 24154362, 24107732, 24061282, 24015010], [8988344, 8971125, 8953971, 8936884, 8919861, 8902903, 8886010, 8869180]]
private lemma es_nd_512_8 : es_512_8.Nodup := by decide
private lemma es_eq_512_8 : es_512_8.toFinset = exponentsFast8 8 512 := by decide
private lemma p_ub_512_8 : 1000000 * (es_512_8.map (fun e => 19 ^ e * 25 ^ (512 - e))).sum ≤ 441342 * 25 ^ 512 := by decide
private lemma te_512_8 : tailEpsilon8 ((8 : ℝ) / 512) ≤ ((3024000 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 8) ≤ ((42000 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((42000 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 8)) ^ 8 ≤ ((42000 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 8 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 8)) 8, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 8) * ((8 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((8 : ℝ) / 512) = (512 : ℝ) / 8 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((8 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_8 : ∀ d : ℕ, d ∈ Icc 1 8 → min (epsilon8 ((8 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((8 : ℝ) / 512)) ≤ ((epNum_512_8[d - 1]?.getD 0 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_8[d - 1]?.getD 0 = 3024000 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_8
private lemma rat_bound_512_8 : ∀ r : ℕ, r ∈ range ((K40 8 512 * 512) / (40 * 8) + 1) → ∀ d : ℕ, d ∈ Icc 1 8 → (K40 8 512 * 512 - 40 * r * 8) * 1000000000 ≤ ((ratTable_512_8[r]?.getD [])[d - 1]?.getD 0) * (K40 8 512 * (d + r * 8)) := by decide
private lemma gf_val_512_8 : 17712 * midGFTermNat 8 512 ((K40 8 512 * 512) / (40 * 8)) 19 25 441342 1000000 epNum_512_8 ratTable_512_8 * 1000000000 ≤ 1 * 289 * (1000000 - 441342) ^ ((K40 8 512 * 512) / (40 * 8)) * 19 ^ (512 + 8) * 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_8 (N : ℕ) : lamScale 8 512 * scaleSumK8 8 512 N (fun d => min (epsilon8 ((8 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((8 : ℝ) / 512))) ≤ (1 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 8 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 8 512 ≤ (17712 : ℝ) / (289 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 8 512 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000 1 1000000000 17712 289 19 25 441342 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_8 es_nd_512_8 es_eq_512_8 p_ub_512_8 ratTable_512_8 epNum_512_8 eps_bound_512_8 rat_bound_512_8 gf_val_512_8 N

private def es_512_9 : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_9 : List ℕ := List.replicate 9 22458141
private def ratTable_512_9 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889], [50321951220, 45747228382, 41934959350, 38709193246, 35944250872, 33547967480, 31451219513, 29601147777, 27956639567], [26023106547, 24721951220, 23544715448, 22474501109, 21497348887, 20601626017, 19777560976, 19016885554, 18312556459], [17344947736, 16746846090, 16188617887, 15666404406, 15176829269, 14716925352, 14284074606, 13875958189, 13490514906], [12888595913, 12549422337, 12227642277, 11921951220, 11631171922, 11354239257, 11090187181, 10838137473, 10597289973], [10176033935, 9959522574, 9752032521, 9553011449, 9361951220, 9178383549, 9001876173, 8832029453, 8668473352], [8351219513, 8202090593, 8058194267, 7919259883, 7785035139, 7655284553, 7529788085, 7408339890, 7290747194], [7039634147, 6931332083, 6826311900, 6724426648, 6625538021, 6529515730, 6436236934, 6345585710, 6257452575], [6051453392, 5969676995, 5890081301, 5812580232, 5737092177, 5663539713, 5591849337, 5521951220, 5453778983], [5280190363, 5216573612, 5154471545, 5093830704, 5034600114, 4976731147, 4920177384, 4864894492, 4810840109], [4661484857, 4610816543, 4561237871, 4512714064, 4465211811, 4418699187, 4373145588, 4328521653, 4284799212], [4154146342, 4113016180, 4072692492, 4033151788, 3994371483, 3956329850, 3919005983, 3882379759, 3846431798], [3730588499, 3696674058, 3663370688, 3630662021, 3598532269, 3566966196, 3535949099, 3505466779, 3475505525], [3371641175, 3343308055, 3315447155, 3288046765, 3261095562, 3234582590, 3208497247, 3182829269, 3157568719], [3063568274, 3039634147, 3016071091, 2992870545, 2970024205, 2947524021, 2925362186, 2903531125, 2882023487], [2796269728, 2775859000, 2755744080, 2735918583, 2716376307, 2697111227, 2678117486, 2659389392, 2640921410], [2562153070, 2544604077, 2527293845, 2510217535, 2493370438, 2476747968, 2460345664, 2444159179, 2428184282], [2355400697, 2340204564, 2325203253, 2310393041, 2295770300, 2281331493, 2267073171, 2252991971, 2239084614], [2171479875, 2158239144, 2145158907, 2132236263, 2119468381, 2106852498, 2094385915, 2082065998, 2069890173], [2006806580, 1995206542, 1983739838, 1972404182, 1961197340, 1950117129, 1939161415, 1928328111, 1917615177], [1858509635, 1848298044, 1838198055, 1828207848, 1818325643, 1808549699, 1798878310, 1789309808, 1779842561], [1724261875, 1715234326, 1706300814, 1697459877, 1688710083, 1680050032, 1671478348, 1662993686, 1654594728], [1602157128, 1594146342, 1586215266, 1578362715, 1570587529, 1562888571, 1555264724, 1547714895, 1540238012], [1490619137, 1483486988, 1476422765, 1469425500, 1462494248, 1455628078, 1448826078, 1442087352, 1435411021], [1388333147, 1381964646, 1375654305, 1369401331, 1363204945, 1357064382, 1350978891, 1344947736, 1338970190], [1294193827, 1288492533, 1282841250, 1277239323, 1271686109, 1266180974, 1260723297, 1255312468, 1249947885], [1207265180, 1202149649, 1197077288, 1192047551, 1187059905, 1182113822, 1177208785, 1172344286, 1167519824], [1126749301, 1122150324, 1117588737, 1113064087, 1108575925, 1104123813, 1099707318, 1095326014, 1090979482], [1051961824, 1047820242, 1043711143, 1039634147, 1035588878, 1031574967, 1027592052, 1023639775, 1019717784], [982312419, 978577391, 974870658, 971191901, 967540804, 963917055, 960320350, 956750386, 953206866], [917289173, 913916787, 910569106, 907245861, 903946785, 900671616, 897420094, 894191964, 890986975], [856445994, 853398143, 850371908, 847367061, 844383374, 841420625, 838478595, 835557067, 832655827], [799392354, 796635829, 793898249, 791179419, 788479148, 785797246, 783133527, 780487805, 777859900], [745784908, 743290644, 740813009, 738351836, 735906962, 733478226, 731065469, 728668533, 726287263], [695320569, 693063035, 690820113, 688591661, 686377540, 684177612, 681991741, 679819792, 677661634], [647730782, 645687467, 643657003, 641639270, 639634147, 637641517, 635661264, 633693272, 631737429], [602776736, 600927728, 599090028, 597263534, 595448143, 593643755, 591850269, 590067588, 588295613], [560245363, 558572989, 556910570, 555258016, 553615241, 551982157, 550358681, 548744725, 547140209], [519945958, 518434487, 516931779, 515437756, 513952345, 512475470, 511007059, 509547039, 508095338], [481707318, 480342708, 478985807, 477636552, 476294876, 474960716, 473634011, 472314696, 471002711], [445375313, 444144994, 442921455, 441704637, 440494488, 439290951, 438093973, 436903500, 435719480], [410810811, 409703505, 408602151, 407506703, 406417113, 405333334, 404255320, 403183024, 402116403], [377887895, 376893454, 375904232, 374920189, 373941286, 372967480, 371998733, 371035006, 370076259], [346492331, 345601606, 344715448, 343833822, 342956695, 342084032, 341215798, 340351961, 339492486], [316520244, 315724967, 314933676, 314146342, 313362935, 312583425, 311807784, 311035982, 310267992], [287876968, 287169654, 286465806, 285765401, 285068412, 284374815, 283684585, 282997697, 282314128], [260476051, 259849907, 259226765, 258606606, 257989406, 257375146, 256763803, 256155358, 255549790], [234238381, 233687231, 233138670, 232592678, 232049237, 231508330, 230969938, 230434045, 229900633], [209091422, 208609644, 208130082, 207652719, 207177541, 206704533, 206233680, 205764967, 205298380], [184968547, 184551011, 184135355, 183721568, 183309636, 182899548, 182491290, 182084850, 181680217], [161808448, 161450465, 161094062, 160739229, 160385956, 160034232, 159684048, 159335393, 158988257], [139554613, 139251892, 138950481, 138650372, 138351556, 138054026, 137757773, 137462788, 137169064], [118154871, 117903477, 117653152, 117403886, 117155675, 116908511, 116662388, 116417299, 116173238], [97560976, 97357300, 97154472, 96952488, 96751341, 96551028, 96351543, 96152880, 95955034], [77728252, 77568973, 77410345, 77252365, 77095028, 76938331, 76782269, 76626840, 76472038], [58615264, 58497326, 58379861, 58262868, 58146342, 58030281, 57914683, 57799545, 57684863], [40183531, 40104117, 40025016, 39946227, 39867747, 39789575, 39711709, 39634147, 39556887], [22397267, 22353777, 22310456, 22267302, 22224315, 22181494, 22138837, 22096344, 22054014], [5223150, 5213182, 5203253, 5193360, 5183506, 5173689, 5163908, 5154165, 5144459]]
private lemma es_nd_512_9 : es_512_9.Nodup := by decide
private lemma es_eq_512_9 : es_512_9.toFinset = exponentsFast8 9 512 := by decide
private lemma p_ub_512_9 : 1000000 * (es_512_9.map (fun e => 39 ^ e * 50 ^ (512 - e))).sum ≤ 448037 * 50 ^ 512 := by decide
private lemma te_512_9 : tailEpsilon8 ((9 : ℝ) / 512) ≤ ((22458141 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 9) ≤ ((277261 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((277261 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 9)) ^ 9 ≤ ((277261 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 9 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 9)) 9, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 9) * ((9 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((9 : ℝ) / 512) = (512 : ℝ) / 9 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((9 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_9 : ∀ d : ℕ, d ∈ Icc 1 9 → min (epsilon8 ((9 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((9 : ℝ) / 512)) ≤ ((epNum_512_9[d - 1]?.getD 0 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_9[d - 1]?.getD 0 = 22458141 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_9
private lemma rat_bound_512_9 : ∀ r : ℕ, r ∈ range ((K40 9 512 * 512) / (40 * 9) + 1) → ∀ d : ℕ, d ∈ Icc 1 9 → (K40 9 512 * 512 - 40 * r * 9) * 1000000000 ≤ ((ratTable_512_9[r]?.getD [])[d - 1]?.getD 0) * (K40 9 512 * (d + r * 9)) := by decide
private lemma gf_val_512_9 : 1968 * midGFTermNat 9 512 ((K40 9 512 * 512) / (40 * 9)) 39 50 448037 1000000 epNum_512_9 ratTable_512_9 * 1000000000 ≤ 14 * 31 * (1000000 - 448037) ^ ((K40 9 512 * 512) / (40 * 9)) * 39 ^ (512 + 9) * 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_9 (N : ℕ) : lamScale 9 512 * scaleSumK8 9 512 N (fun d => min (epsilon8 ((9 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((9 : ℝ) / 512))) ≤ (14 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 9 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 9 512 ≤ (1968 : ℝ) / (31 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 9 512 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000 14 1000000000 1968 31 39 50 448037 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_9 es_nd_512_9 es_eq_512_9 p_ub_512_9 ratTable_512_9 epNum_512_9 eps_bound_512_9 rat_bound_512_9 gf_val_512_9 N

private def es_512_10 : List ℕ := [10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_10 : List ℕ := List.replicate 10 17899560
private def ratTable_512_10 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000], [45679653680, 41873015874, 38652014653, 35891156463, 33498412699, 31404761905, 29557422970, 27915343916, 26446115289, 25123809524], [23473922903, 22406926407, 21432712216, 20539682540, 19718095239, 18959706960, 18257495591, 17605442177, 16998357964, 16431746032], [15594470047, 15107142858, 14649350650, 14218487395, 13812244898, 13428571429, 13065637066, 12721804512, 12395604396, 12085714286], [11558652730, 11283446713, 11021040975, 10770562771, 10531216932, 10302277433, 10083080041, 9873015874, 9671525754, 9478095239], [9105508871, 8930402931, 8761904762, 8599647267, 8443290044, 8292517007, 8147034253, 8006568145, 7870863600, 7739682540], [7456674474, 7336405530, 7219954649, 7107142858, 6997802198, 6891774892, 6788912580, 6689075631, 6592132506, 6497959184], [6272300470, 6185185186, 6100456622, 6018018019, 5937777778, 5859649123, 5783549784, 5709401710, 5637130802, 5566666667], [5380364492, 5314750291, 5250717155, 5188208617, 5127170869, 5067552603, 5009304872, 4952380953, 4896736223, 4842328043], [4684458399, 4633540373, 4583717358, 4534954408, 4487218046, 4440476191, 4394698086, 4349854228, 4305916306, 4262857143], [4126355493, 4085901028, 4046232086, 4007326008, 3969160998, 3931716083, 3894971073, 3858906526, 3823503714, 3788744589], [3668811669, 3636054422, 3603876950, 3572263994, 3541200829, 3510673235, 3480667481, 3451170299, 3422168868, 3393650794], [3286894924, 3259953162, 3233449478, 3207373272, 3181714286, 3156462586, 3131608549, 3107142858, 3083056479, 3059340660], [2963286078, 2940836941, 2918725385, 2896943853, 2875485009, 2854341737, 2833507126, 2812974466, 2792737239, 2772789116], [2685579197, 2666666667, 2648018649, 2629629630, 2611494253, 2593607306, 2575963719, 2558558559, 2541387025, 2524444445], [2444654684, 2428571429, 2412698413, 2397031540, 2381566821, 2366300367, 2351228390, 2336347198, 2321653190, 2307142858], [2233658681, 2219870665, 2206251826, 2192799071, 2179509380, 2166379805, 2153407471, 2140589570, 2127923359, 2115406163], [2047340574, 2035437431, 2023671897, 2012041599, 2000544218, 1989177490, 1977939199, 1966827181, 1955839319, 1944973545], [1881610103, 1871271586, 1861046058, 1850931678, 1840926641, 1831029186, 1821237586, 1811550152, 1801965231, 1792481204], [1733233608, 1724206350, 1715272638, 1706431027, 1697680098, 1689018465, 1680444767, 1671957672, 1663555875, 1655238096], [1599620943, 1591702028, 1583861131, 1576097106, 1568408827, 1560795192, 1553255119, 1545787546, 1538391434, 1531065760], [1478672986, 1471698114, 1464788733, 1457943926, 1451162791, 1444444445, 1437788019, 1431192661, 1424657535, 1418181819], [1368670546, 1362505363, 1356395473, 1350340137, 1344338625, 1338390224, 1332494232, 1326649959, 1320856727, 1315113872], [1268192126, 1262725780, 1257306357, 1251933252, 1246605877, 1241323649, 1236085996, 1230892357, 1225742180, 1220634921], [1176052164, 1171192444, 1166372722, 1161592506, 1156851312, 1152148665, 1147484095, 1142857143, 1138267356, 1133714286], [1091254032, 1086923659, 1082627518, 1078365205, 1074136322, 1069940477, 1065777284, 1061646364, 1057547344, 1053479854], [1012953841, 1009087605, 1005250770, 1001443002, 997663972, 993913355, 990190833, 986496091, 982828820, 979188713], [940432262, 936974790, 933542648, 930135558, 926753247, 923395446, 920061888, 916752313, 913466462, 910204082], [873072361, 869976360, 866902238, 863849766, 860818714, 857808858, 854819977, 851851852, 848904268, 845977012], [810342007, 807566863, 804810662, 802073211, 799354318, 796653797, 793971461, 791307127, 788660615, 786031747], [751779782, 749290445, 746817539, 744360903, 741920375, 739495799, 737087018, 734693878, 732316228, 729953918], [696983617, 694749695, 692530048, 690324538, 688133031, 685955395, 683791498, 681641210, 679504404, 677380953], [645601543, 643596570, 641604011, 639623751, 637655678, 635699679, 633755643, 631823462, 629903026, 627994228], [597324127, 595524957, 593736594, 591958940, 590191898, 588435375, 586689276, 584953509, 583227982, 581512606], [551878230, 550264551, 548660281, 547065338, 545479642, 543903111, 542335667, 540777231, 539227726, 537687075], [509021843, 507575758, 506137866, 504708098, 503286385, 501872660, 500466854, 499068902, 497678738, 496296297], [468539771, 467245462, 465958285, 464678179, 463405089, 462138954, 460879720, 459627330, 458381727, 457142858], [430240021, 429083462, 427933104, 426788898, 425650794, 424518744, 423392700, 422272613, 421158437, 420050126], [393950757, 392919472, 391893573, 390873016, 389857762, 388847768, 387842993, 386843398, 385848942, 384859585], [359517721, 358600584, 357688114, 356780276, 355877035, 354978355, 354084203, 353194545, 352309345, 351428572], [326802043, 325989103, 325180197, 324375295, 323574369, 322777387, 321984322, 321195145, 320409827, 319628340], [295678369, 294960703, 294246513, 293535772, 292828457, 292124543, 291424004, 290726818, 290032959, 289342404], [266033255, 265402844, 264775414, 264150944, 263529412, 262910799, 262295082, 261682243, 261072262, 260465117], [237763784, 237213404, 236665567, 236120255, 235577450, 235037135, 234499292, 233963906, 233430958, 232900433], [210776375, 210299505, 209824788, 209352210, 208881755, 208413411, 207947161, 207482994, 207020893, 206560847], [184985746, 184576486, 184169032, 183763374, 183359498, 182957394, 182557050, 182158453, 181761594, 181366460], [160314018, 159967018, 159621516, 159277505, 158934972, 158593910, 158254309, 157916158, 157579450, 157244175], [136689921, 136400323, 136111951, 135824795, 135538848, 135254102, 134970551, 134688185, 134406999, 134126985], [114048115, 113811500, 113575866, 113341205, 113107512, 112874780, 112643004, 112412178, 112182297, 111953353], [92328582, 92140922, 91954023, 91767882, 91582492, 91397850, 91213951, 91030790, 90848364, 90666667], [71476096, 71333713, 71191897, 71050643, 70909949, 70769810, 70630225, 70491189, 70352700, 70214753], [51439754, 51339286, 51239210, 51139522, 51040222, 50941307, 50842775, 50744623, 50646849, 50549451], [32172562, 32110929, 32049532, 31988368, 31927438, 31866740, 31806271, 31746032, 31686021, 31626236], [13631065, 13605443, 13579917, 13554486, 13529150, 13503910, 13478763, 13453709, 13428749, 13403881]]
private lemma es_nd_512_10 : es_512_10.Nodup := by decide
private lemma es_eq_512_10 : es_512_10.toFinset = exponentsFast8 10 512 := by decide
private lemma p_ub_512_10 : 1000000 * (es_512_10.map (fun e => 199 ^ e * 250 ^ (512 - e))).sum ≤ 443457 * 250 ^ 512 := by decide
private lemma te_512_10 : tailEpsilon8 ((10 : ℝ) / 512) ≤ ((17899560 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 10) ≤ ((198884 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((198884 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 10)) ^ 10 ≤ ((198884 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 10 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((10 : ℝ) / 512) = (512 : ℝ) / 10 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((10 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_10 : ∀ d : ℕ, d ∈ Icc 1 10 → min (epsilon8 ((10 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((10 : ℝ) / 512)) ≤ ((epNum_512_10[d - 1]?.getD 0 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_10[d - 1]?.getD 0 = 17899560 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_10
private lemma rat_bound_512_10 : ∀ r : ℕ, r ∈ range ((K40 10 512 * 512) / (40 * 10) + 1) → ∀ d : ℕ, d ∈ Icc 1 10 → (K40 10 512 * 512 - 40 * r * 10) * 1000000000 ≤ ((ratTable_512_10[r]?.getD [])[d - 1]?.getD 0) * (K40 10 512 * (d + r * 10)) := by decide
private lemma gf_val_512_10 : 18144 * midGFTermNat 10 512 ((K40 10 512 * 512) / (40 * 10)) 199 250 443457 1000000 epNum_512_10 ratTable_512_10 * 1000000000 ≤ 740 * 653 * (1000000 - 443457) ^ ((K40 10 512 * 512) / (40 * 10)) * 199 ^ (512 + 10) * 40960000000000000000000000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_10 (N : ℕ) : lamScale 10 512 * scaleSumK8 10 512 N (fun d => min (epsilon8 ((10 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((10 : ℝ) / 512))) ≤ (740 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 10 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 10 512 ≤ (18144 : ℝ) / (653 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 10 512 40960000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000 740 1000000000 18144 653 199 250 443457 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_10 es_nd_512_10 es_eq_512_10 p_ub_512_10 ratTable_512_10 epNum_512_10 eps_bound_512_10 rat_bound_512_10 gf_val_512_10 N

private def es_512_11 : List ℕ := [11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_11 : List ℕ := List.replicate 11 5267889
private def ratTable_512_11 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000, 46545454546], [41793650794, 38578754579, 35823129252, 33434920635, 31345238096, 29501400561, 27862433863, 26395989975, 25076190477, 23882086168, 22796536797], [21349896481, 20460317461, 19641904762, 18886446887, 18186948854, 17537414966, 16932676519, 16368253969, 15840245776, 15345238096, 14880230881], [14134453782, 13730612245, 13349206350, 12988416989, 12646616542, 12322344323, 12014285715, 11721254356, 11442176871, 11176079735, 10922077923], [10446560847, 10219461698, 10002026343, 9793650794, 9593780370, 9401904762, 9217553689, 9040293041, 8869721474, 8705467373, 8547186148], [8207482994, 8063492064, 7924466339, 7790153350, 7660317461, 7534738486, 7413210446, 7295540439, 7181547620, 7071062272, 6963924964], [6703624734, 6605042017, 6509316771, 6416326531, 6325955735, 6238095239, 6152641879, 6069498070, 5988571429, 5909774437, 5833024119], [5623931624, 5552742617, 5483333334, 5415637861, 5349593496, 5285140563, 5222222223, 5160784314, 5100775194, 5042145594, 4984848485], [4811128946, 4757671958, 4705389849, 4654244307, 4604198669, 4555217832, 4507268171, 4460317461, 4414334807, 4369290574, 4325156326], [4177142858, 4135785008, 4095238096, 4055478503, 4016483517, 3978231293, 3940700809, 3903871830, 3867724868, 3832241154, 3797402598], [3668811669, 3636054422, 3603876950, 3572263994, 3541200829, 3510673235, 3480667481, 3451170299, 3422168868, 3393650794, 3365604093], [3252146761, 3225706543, 3199692781, 3174095239, 3148904007, 3124109487, 3099702381, 3075673681, 3052014653, 3028716831, 3005772006], [2904403867, 2882729212, 2861375662, 2840336135, 2819603754, 2799171843, 2779033916, 2759183674, 2739614995, 2720321932, 2701298702], [2609788360, 2591789820, 2574037835, 2556527373, 2539253540, 2522211570, 2505396826, 2488804794, 2472431078, 2456271398, 2440321584], [2356989248, 2341880342, 2326963907, 2312236287, 2297693921, 2283333334, 2269151139, 2255144033, 2241308794, 2227642277, 2214141415], [2137693632, 2124893072, 2112244898, 2099746408, 2087394958, 2075187970, 2063122924, 2051197358, 2039408867, 2027755103, 2016233767], [1945655099, 1934724452, 1923915936, 1913227514, 1902657196, 1892203036, 1881863128, 1871635611, 1861518662, 1851510497, 1841609372], [1776089160, 1766691862, 1757393484, 1748192471, 1739087302, 1730076487, 1721158567, 1712332113, 1703595725, 1694948030, 1686387687], [1625269204, 1617142858, 1609097371, 1601131542, 1593244195, 1585434174, 1577700349, 1570041609, 1562456867, 1554945055, 1547505127], [1490249434, 1483186640, 1476190477, 1469260005, 1462394304, 1455592470, 1448853616, 1442176871, 1435561381, 1429006306, 1422510823], [1368670546, 1362505363, 1356395473, 1350340137, 1344338625, 1338390224, 1332494232, 1326649959, 1320856727, 1315113872, 1309420738], [1258620690, 1253218885, 1247863248, 1242553192, 1237288136, 1232067511, 1226890757, 1221757323, 1216666667, 1211618258, 1206611571], [1158534196, 1153786105, 1149076774, 1144405730, 1139772509, 1135176652, 1130617709, 1126095239, 1121608803, 1117157975, 1112742331], [1067116611, 1062931840, 1058779762, 1054659997, 1050572167, 1046515904, 1042490843, 1038496625, 1034532898, 1030599312, 1026695527], [983288410, 979591837, 975922954, 972281450, 968667021, 965079366, 961518187, 957983194, 954474098, 950990616, 947532468], [906142168, 902870896, 899623159, 896398703, 893197279, 890018641, 886862547, 883728757, 880617036, 877527152, 874458875], [834909574, 832010583, 829131653, 826272578, 823433154, 820613177, 817812450, 815030775, 812267959, 809523810, 806798141], [768935763, 766364071, 763809524, 761271951, 758751183, 756247054, 753759399, 751288057, 748832867, 746393672, 743970316], [707659116, 705376345, 703108253, 700854701, 698615549, 696390659, 694179895, 691983123, 689800211, 687631028, 685475445], [650595239, 648568462, 646554274, 644552558, 642563199, 640586081, 638621093, 636668123, 634727062, 632797800, 630880231], [597324127, 595524957, 593736594, 591958940, 590191898, 588435375, 586689276, 584953509, 583227982, 581512606, 579807290], [547479811, 545883660, 544296789, 542719117, 541150565, 539591053, 538040504, 536498841, 534965987, 533441867, 531926407], [500741940, 499327415, 497920859, 496522205, 495131386, 493748338, 492372994, 491005292, 489645166, 488292555, 486947397], [456828886, 455577300, 454332553, 453094590, 451863355, 450638793, 449420850, 448209473, 447004609, 445806205, 444614210], [415492064, 414387032, 413287862, 412194508, 411106923, 410025063, 408948882, 407878335, 406813379, 405753969, 404700062], [376511227, 375538330, 374570447, 373607541, 372649573, 371696505, 370748300, 369804920, 368866329, 367932490, 367003368], [339690537, 338837043, 337987827, 337142858, 336302102, 335465530, 334633109, 333804810, 332980600, 332160451, 331344332], [304855276, 304109909, 303368177, 302630055, 301895516, 301164534, 300437084, 299713139, 298992674, 298275666, 297562088], [271849074, 271201815, 270557630, 269916498, 269278397, 268643307, 268011205, 267382071, 266755883, 266132622, 265512266], [240531562, 239973484, 239417990, 238865062, 238314681, 237766831, 237221495, 236678654, 236138291, 235600391, 235064936], [210776375, 210299505, 209824788, 209352210, 208881755, 208413411, 207947161, 207482994, 207020893, 206560847, 206102841], [182469448, 182066646, 181665618, 181266353, 180868839, 180473065, 180079019, 179686690, 179296067, 178907138, 178519893], [155507560, 155172414, 154838710, 154506438, 154175589, 153846154, 153518124, 153191490, 152866243, 152542373, 152219874], [129797067, 129523810, 129251701, 128980733, 128710899, 128442192, 128174604, 127908128, 127642759, 127378488, 127115309], [105252823, 105036254, 104820573, 104605777, 104391859, 104178815, 103966638, 103755324, 103544867, 103335262, 103126504], [81797236, 81632654, 81468733, 81305469, 81142858, 80980896, 80819579, 80658904, 80498867, 80339463, 80180689], [59359444, 59242595, 59126205, 59010271, 58894791, 58779762, 58665182, 58551047, 58437356, 58324105, 58211293], [37874610, 37801634, 37728938, 37656522, 37584383, 37512520, 37440931, 37369615, 37298570, 37227795, 37157288], [17283284, 17250674, 17218187, 17185822, 17153579, 17121456, 17089453, 17057570, 17025805, 16994159, 16962630]]
private lemma es_nd_512_11 : es_512_11.Nodup := by decide
private lemma es_eq_512_11 : es_512_11.toFinset = exponentsFast8 11 512 := by decide
private lemma p_ub_512_11 : 1000000 * (es_512_11.map (fun e => 203 ^ e * 250 ^ (512 - e))).sum ≤ 451589 * 250 ^ 512 := by decide
private lemma te_512_11 : tailEpsilon8 ((11 : ℝ) / 512) ≤ ((5267889 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 11) ≤ ((53211 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((53211 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 11)) ^ 11 ≤ ((53211 : ℝ) / (1000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 11 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 11)) 11, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 11) * ((11 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((11 : ℝ) / 512) = (512 : ℝ) / 11 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((11 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_11 : ∀ d : ℕ, d ∈ Icc 1 11 → min (epsilon8 ((11 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((11 : ℝ) / 512)) ≤ ((epNum_512_11[d - 1]?.getD 0 : ℕ) : ℝ) / (4096000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_11[d - 1]?.getD 0 = 5267889 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_11
private lemma rat_bound_512_11 : ∀ r : ℕ, r ∈ range ((K40 11 512 * 512) / (40 * 11) + 1) → ∀ d : ℕ, d ∈ Icc 1 11 → (K40 11 512 * 512 - 40 * r * 11) * 1000000000 ≤ ((ratTable_512_11[r]?.getD [])[d - 1]?.getD 0) * (K40 11 512 * (d + r * 11)) := by decide
private lemma gf_val_512_11 : 18144 * midGFTermNat 11 512 ((K40 11 512 * 512) / (40 * 11)) 203 250 451589 1000000 epNum_512_11 ratTable_512_11 * 1000000000 ≤ 11078 * 643 * (1000000 - 451589) ^ ((K40 11 512 * 512) / (40 * 11)) * 203 ^ (512 + 11) * 4096000000000000000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_11 (N : ℕ) : lamScale 11 512 * scaleSumK8 11 512 N (fun d => min (epsilon8 ((11 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((11 : ℝ) / 512))) ≤ (11078 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 11 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 11 512 ≤ (18144 : ℝ) / (643 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 11 512 4096000000000000000000000000000000000000000000000000000000000000000000000 1000000000 11078 1000000000 18144 643 203 250 451589 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_11 es_nd_512_11 es_eq_512_11 p_ub_512_11 ratTable_512_11 epNum_512_11 eps_bound_512_11 rat_bound_512_11 gf_val_512_11 N

private def es_512_12 : List ℕ := [12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_12 : List ℕ := List.replicate 12 13049424
private def ratTable_512_12 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000, 46545454546, 42666666667], [38505494506, 35755102041, 33371428572, 31285714286, 29445378152, 27809523810, 26345864662, 25028571429, 23836734694, 22753246754, 21763975156, 20857142858], [19565714286, 18813186814, 18116402117, 17469387756, 16866995074, 16304761905, 15778801844, 15285714286, 14822510823, 14386554622, 13975510205, 13587301588], [12911196912, 12571428572, 12249084250, 11942857143, 11651567945, 11374149660, 11109634552, 10857142858, 10615873016, 10385093168, 10164133739, 9952380953], [9516034986, 9325714286, 9142857143, 8967032968, 8797843666, 8634920635, 8477922078, 8326530613, 8180451128, 8039408867, 7903147700, 7771428572], [7456674474, 7336405530, 7219954649, 7107142858, 6997802198, 6891774892, 6788912580, 6689075631, 6592132506, 6497959184, 6406438632, 6317460318], [6074363993, 5992277993, 5912380953, 5834586467, 5758812616, 5684981685, 5613019892, 5542857143, 5474426808, 5407665506, 5342512909, 5278911565], [5082352942, 5023255814, 4965517242, 4909090910, 4853932585, 4800000000, 4747252748, 4695652174, 4645161291, 4595744681, 4547368422, 4500000000], [4335787924, 4291545190, 4248196249, 4205714286, 4164073551, 4123249300, 4083217754, 4043956044, 4005442177, 3967654987, 3930574099, 3894179895], [3753604194, 3719480520, 3685971686, 3653061225, 3620733250, 3588972432, 3557763976, 3527093597, 3496947497, 3467312349, 3438175271, 3409523810], [3286894924, 3259953162, 3233449478, 3207373272, 3181714286, 3156462586, 3131608549, 3107142858, 3083056479, 3059340660, 3035986914, 3012987013], [2904403867, 2882729212, 2861375662, 2840336135, 2819603754, 2799171843, 2779033916, 2759183674, 2739614995, 2720321932, 2701298702, 2682539683], [2585221675, 2567514678, 2550048591, 2532818533, 2515819751, 2499047620, 2482497635, 2466165414, 2450046686, 2434137292, 2418433180, 2402930403], [2314831666, 2300180832, 2285714286, 2271428572, 2257320320, 2243386244, 2229623138, 2216027875, 2202597403, 2189328744, 2176218991, 2163265307], [2082840237, 2070588236, 2058479533, 2046511628, 2034682081, 2022988506, 2011428572, 2000000000, 1988700565, 1977528090, 1966480447, 1955555556], [1881610103, 1871271586, 1861046058, 1850931678, 1840926641, 1831029186, 1821237586, 1811550152, 1801965231, 1792481204, 1783096485, 1773809524], [1705403405, 1696612666, 1687912088, 1679300292, 1670775925, 1662337663, 1653984207, 1645714286, 1637526653, 1629420085, 1621393385, 1613445379], [1549825784, 1542302358, 1534851622, 1527472528, 1520164047, 1512925171, 1505754909, 1498652292, 1491616365, 1484646195, 1477740864, 1470899471], [1411454905, 1404980341, 1398564906, 1392207793, 1385908210, 1379665380, 1373478540, 1367346939, 1361269842, 1355246524, 1349276275, 1343358396], [1287585777, 1281987578, 1276437848, 1270935961, 1265481300, 1260073261, 1254711247, 1249394674, 1244122966, 1238895559, 1233711895, 1228571429], [1176052164, 1171192444, 1166372722, 1161592506, 1156851312, 1152148665, 1147484095, 1142857143, 1138267356, 1133714286, 1129197496, 1124716554], [1075098815, 1070866142, 1066666667, 1062500000, 1058365759, 1054263566, 1050193051, 1046153847, 1042145594, 1038167939, 1034220533, 1030303031], [983288410, 979591837, 975922954, 972281450, 968667021, 965079366, 961518187, 957983194, 954474098, 950990616, 947532468, 944099379], [899432698, 896197328, 892985152, 889795919, 886629385, 883485310, 880363453, 877263582, 874185464, 871128872, 868093579, 865079366], [822540782, 819704434, 816887580, 814090020, 811311556, 808551993, 805811139, 803088804, 800384801, 797698946, 795031056, 792380953], [751779782, 749290445, 746817539, 744360903, 741920375, 739495799, 737087018, 734693878, 732316228, 729953918, 727606799, 725274726], [686444546, 684258417, 682086168, 679927668, 677782786, 675651393, 673533364, 671428572, 669336894, 667258208, 665192393, 663139330], [625934066, 624014023, 622105724, 620209060, 618323926, 616450217, 614587830, 612736661, 610896611, 609067580, 607249467, 605442177], [569732938, 568047338, 566371682, 564705883, 563049854, 561403509, 559766764, 558139535, 556521740, 554913295, 553314122, 551724138], [517396644, 515918368, 514448515, 512987013, 511533792, 510088782, 508651912, 507223114, 505802321, 504389466, 502984481, 501587302], [468539771, 467245462, 465958285, 464678179, 463405089, 462138954, 460879720, 459627330, 458381727, 457142858, 455910667, 454685100], [422826504, 421695952, 420571429, 419452888, 418340281, 417233561, 416132680, 415037594, 413948257, 412864623, 411786647, 410714286], [379962895, 378978535, 377999262, 377025037, 376055821, 375091576, 374132262, 373177843, 372228281, 371283539, 370343581, 369408370], [339690537, 338837043, 337987827, 337142858, 336302102, 335465530, 334633109, 333804810, 332980600, 332160451, 331344332, 330532213], [301781349, 301045297, 300312826, 299583912, 298858527, 298136646, 297418245, 296703297, 295991779, 295283664, 294578930, 293877552], [266033255, 265402844, 264775414, 264150944, 263529412, 262910799, 262295082, 261682243, 261072262, 260465117, 259860789, 259259260], [232266579, 231731403, 231198687, 230668415, 230140569, 229615134, 229092093, 228571429, 228053127, 227537169, 227023541, 226512227], [200321028, 199871878, 199424737, 198979592, 198536431, 198095239, 197656003, 197218711, 196783350, 196349906, 195918368, 195488722], [170053142, 169681847, 169312170, 168944100, 168577627, 168212740, 167849430, 167487685, 167127497, 166768854, 166411747, 166056167], [141334146, 141033435, 140734001, 140435836, 140138931, 139843280, 139548873, 139255703, 138963762, 138673043, 138383538, 138095239], [114048115, 113811500, 113575866, 113341205, 113107512, 112874780, 112643004, 112412178, 112182297, 111953353, 111725342, 111498258], [88090409, 87912088, 87734488, 87557604, 87381432, 87205967, 87031206, 86857143, 86683776, 86511099, 86339109, 86167801], [63366337, 63241107, 63116371, 62992126, 62868370, 62745099, 62622310, 62500000, 62378168, 62256810, 62135923, 62015504], [39789998, 39713183, 39636664, 39560440, 39484508, 39408867, 39333516, 39258452, 39183674, 39109180, 39034969, 38961039], [17283284, 17250674, 17218187, 17185822, 17153579, 17121456, 17089453, 17057570, 17025805, 16994159, 16962630, 16931217]]
private lemma es_nd_512_12 : es_512_12.Nodup := by decide
private lemma es_eq_512_12 : es_512_12.toFinset = exponentsFast8 12 512 := by decide
private lemma p_ub_512_12 : 1000000 * (es_512_12.map (fun e => 103 ^ e * 125 ^ (512 - e))).sum ≤ 438181 * 125 ^ 512 := by decide
private lemma te_512_12 : tailEpsilon8 ((12 : ℝ) / 512) ≤ ((13049424 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 12) ≤ ((120828 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((120828 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 12)) ^ 12 ≤ ((120828 : ℝ) / (10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 12 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 12)) 12, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 12) * ((12 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((12 : ℝ) / 512) = (512 : ℝ) / 12 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((12 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_12 : ∀ d : ℕ, d ∈ Icc 1 12 → min (epsilon8 ((12 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((12 : ℝ) / 512)) ≤ ((epNum_512_12[d - 1]?.getD 0 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_12[d - 1]?.getD 0 = 13049424 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_12
private lemma rat_bound_512_12 : ∀ r : ℕ, r ∈ range ((K40 12 512 * 512) / (40 * 12) + 1) → ∀ d : ℕ, d ∈ Icc 1 12 → (K40 12 512 * 512 - 40 * r * 12) * 1000000000 ≤ ((ratTable_512_12[r]?.getD [])[d - 1]?.getD 0) * (K40 12 512 * (d + r * 12)) := by decide
private lemma gf_val_512_12 : 6048 * midGFTermNat 12 512 ((K40 12 512 * 512) / (40 * 12)) 103 125 438181 1000000 epNum_512_12 ratTable_512_12 * 1000000000 ≤ 59691 * 211 * (1000000 - 438181) ^ ((K40 12 512 * 512) / (40 * 12)) * 103 ^ (512 + 12) * 40960000000000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_12 (N : ℕ) : lamScale 12 512 * scaleSumK8 12 512 N (fun d => min (epsilon8 ((12 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((12 : ℝ) / 512))) ≤ (59691 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 12 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 12 512 ≤ (6048 : ℝ) / (211 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 12 512 40960000000000000000000000000000000000000000000000000000000000000000 1000000000 59691 1000000000 6048 211 103 125 438181 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_12 es_nd_512_12 es_eq_512_12 p_ub_512_12 ratTable_512_12 epNum_512_12 eps_bound_512_12 rat_bound_512_12 gf_val_512_12 N

private def es_512_13 : List ℕ := [13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_13 : List ℕ := List.replicate 13 4813965
private def ratTable_512_13 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000, 46545454546, 42666666667, 39384615385], [35687074830, 33307936508, 31226190477, 29389355743, 27756613757, 26295739349, 24980952381, 23791383220, 22709956710, 21722567288, 20817460318, 19984761905, 19216117217], [18045855380, 17401360545, 16801313629, 16241269842, 15717357911, 15226190477, 14764790765, 14330532213, 13921088436, 13534391535, 13168597169, 12822055138, 12493284494], [11871428572, 11581881534, 11306122449, 11043189369, 10792207793, 10552380953, 10322981367, 10103343466, 9892857143, 9690962100, 9497142858, 9310924370, 9131868132], [8725965859, 8564373898, 8408658009, 8258503402, 8113617377, 7973727423, 7838579500, 7707936508, 7581576894, 7459293395, 7340891913, 7226190477, 7115018316], [6819624820, 6717839375, 6619047620, 6523119393, 6429931973, 6339369551, 6251322752, 6165688194, 6082368083, 6001269842, 5922305765, 5845392703, 5770451771], [5540687161, 5471428572, 5403880071, 5337979095, 5273666093, 5210884354, 5149579832, 5089700997, 5031198687, 4974025975, 4918138042, 4863492064, 4810047096], [4623188406, 4573476703, 4524822696, 4477192983, 4430555556, 4384879726, 4340136055, 4296296297, 4253333334, 4211221123, 4169934641, 4129449839, 4089743590], [3932879819, 3895777179, 3859368047, 3823633157, 3788553954, 3754112555, 3720291721, 3687074830, 3654445850, 3622389307, 3590890270, 3559934319, 3529507530], [3394673124, 3366146459, 3338095239, 3310507675, 3283372366, 3256678282, 3230414747, 3204571429, 3179138322, 3154105737, 3129464286, 3105204873, 3081318682], [2963286078, 2940836941, 2918725385, 2896943853, 2875485009, 2854341737, 2833507126, 2812974466, 2792737239, 2772789116, 2753123945, 2733735748, 2714618715], [2609788360, 2591789820, 2574037835, 2556527373, 2539253540, 2522211570, 2505396826, 2488804794, 2472431078, 2456271398, 2440321584, 2424577573, 2409035410], [2314831666, 2300180832, 2285714286, 2271428572, 2257320320, 2243386244, 2229623138, 2216027875, 2202597403, 2189328744, 2176218991, 2163265307, 2150464920], [2064985995, 2052910053, 2040974530, 2029176989, 2017515052, 2005986395, 1994588745, 1983319882, 1972177636, 1961159883, 1950264551, 1939489608, 1928833072], [1850637523, 1840579711, 1830630631, 1820788531, 1811051694, 1801418440, 1791887126, 1782456141, 1773123910, 1763888889, 1754749569, 1745704468, 1736752137], [1664723033, 1656272662, 1647907648, 1639626705, 1631428572, 1623312012, 1615275814, 1607318790, 1599439776, 1591637631, 1583911235, 1576259490, 1568681319], [1501936660, 1494784581, 1487700294, 1480682840, 1473731277, 1466844682, 1460022149, 1453262787, 1446565724, 1439930101, 1433355078, 1426839827, 1420383539], [1358215359, 1352124707, 1346088436, 1340105821, 1334176149, 1328298721, 1322472849, 1316697859, 1310973085, 1305297877, 1299671593, 1294093604, 1288563289], [1230395137, 1225181599, 1220012056, 1214885955, 1209802750, 1204761905, 1199762893, 1194805195, 1189888301, 1185011710, 1180174928, 1175377469, 1170618855], [1115975423, 1111493594, 1107047620, 1102637071, 1098261527, 1093920573, 1089613799, 1085340803, 1081101191, 1076894572, 1072720562, 1068578783, 1064468865], [1012953841, 1009087605, 1005250770, 1001443002, 997663972, 993913355, 990190833, 986496091, 982828820, 979188713, 975575471, 971988796, 968428397], [919708030, 916363637, 913043479, 909747293, 906474821, 903225807, 900000000, 896797154, 893617022, 890459364, 887323944, 884210527, 881118882], [834909574, 832010583, 829131653, 826272578, 823433154, 820613177, 817812450, 815030775, 812267959, 809523810, 806798141, 804090764, 801401498], [757460318, 754943839, 752444024, 749960711, 747493735, 745042936, 742608155, 740189236, 737786024, 735398367, 733026114, 730669117, 728327229], [686444546, 684258417, 682086168, 679927668, 677782786, 675651393, 673533364, 671428572, 669336894, 667258208, 665192393, 663139330, 661098902], [621092609, 619193244, 617305459, 615429151, 613564214, 611710546, 609868044, 608036609, 606216140, 604406539, 602607710, 600819557, 599041984], [560752915, 559103642, 557464042, 555834030, 554213523, 552602437, 551000691, 549408203, 547824894, 546250685, 544685496, 543129252, 541581875], [504870130, 503439903, 502017757, 500603622, 499197432, 497799120, 496408620, 495025866, 493650794, 492283340, 490923442, 489571036, 488226060], [452968037, 451730419, 450499546, 449275363, 448057814, 446846847, 445642408, 444444445, 443252905, 442067737, 440888889, 439716313, 438549956], [404635929, 403568288, 402506266, 401449819, 400398904, 399353476, 398313493, 397278912, 396249692, 395225791, 394207168, 393193782, 392185593], [359517721, 358600584, 357688114, 356780276, 355877035, 354978355, 354084203, 353194545, 352309345, 351428572, 350552191, 349680171, 348812478], [317303159, 316519695, 315740090, 314964315, 314192344, 313424148, 312659699, 311898969, 311141933, 310388563, 309638832, 308892714, 308150184], [277720681, 277056278, 276395045, 275736962, 275082005, 274430152, 273781381, 273135670, 272492998, 271853343, 271216684, 270583000, 269952270], [240531562, 239973484, 239417990, 238865062, 238314681, 237766831, 237221495, 236678654, 236138291, 235600391, 235064936, 234531909, 234001293], [205525100, 205062206, 204601392, 204142644, 203685949, 203231293, 202778662, 202328043, 201879422, 201432786, 200988122, 200545417, 200104658], [172514620, 172137127, 171761281, 171387074, 171014493, 170643529, 170274171, 169906408, 169540230, 169175628, 168812590, 168451107, 168091169], [141334146, 141033435, 140734001, 140435836, 140138931, 139843280, 139548873, 139255703, 138963762, 138673043, 138383538, 138095239, 137808138], [111835606, 111604062, 111373476, 111143839, 110915148, 110687397, 110460578, 110234687, 110009719, 109785666, 109562525, 109340288, 109118952], [83886484, 83717358, 83548913, 83381144, 83214048, 83047620, 82881856, 82716753, 82552306, 82388511, 82225366, 82062865, 81901005], [57367830, 57255123, 57142858, 57031032, 56919643, 56808689, 56698166, 56588073, 56478406, 56369163, 56260342, 56151941, 56043957], [32172562, 32110929, 32049532, 31988368, 31927438, 31866740, 31806271, 31746032, 31686021, 31626236, 31566676, 31507340, 31448227], [8204031, 8188697, 8173419, 8158199, 8143035, 8127927, 8112875, 8097879, 8082938, 8068053, 8053222, 8038445, 8023723]]
private lemma es_nd_512_13 : es_512_13.Nodup := by decide
private lemma es_eq_512_13 : es_512_13.toFinset = exponentsFast8 13 512 := by decide
private lemma p_ub_512_13 : 1000000 * (es_512_13.map (fun e => 21 ^ e * 25 ^ (512 - e))).sum ≤ 467279 * 25 ^ 512 := by decide
private lemma te_512_13 : tailEpsilon8 ((13 : ℝ) / 512) ≤ ((4813965 : ℕ) : ℝ) / (409600000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 13) ≤ ((41145 : ℝ) / (100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((41145 : ℝ) / (100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 13)) ^ 13 ≤ ((41145 : ℝ) / (100000000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 13 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 13)) 13, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 13) * ((13 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((13 : ℝ) / 512) = (512 : ℝ) / 13 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((13 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_13 : ∀ d : ℕ, d ∈ Icc 1 13 → min (epsilon8 ((13 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((13 : ℝ) / 512)) ≤ ((epNum_512_13[d - 1]?.getD 0 : ℕ) : ℝ) / (409600000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_13[d - 1]?.getD 0 = 4813965 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_13
private lemma rat_bound_512_13 : ∀ r : ℕ, r ∈ range ((K40 13 512 * 512) / (40 * 13) + 1) → ∀ d : ℕ, d ∈ Icc 1 13 → (K40 13 512 * 512 - 40 * r * 13) * 1000000000 ≤ ((ratTable_512_13[r]?.getD [])[d - 1]?.getD 0) * (K40 13 512 * (d + r * 13)) := by decide
private lemma gf_val_512_13 : 2592 * midGFTermNat 13 512 ((K40 13 512 * 512) / (40 * 13)) 21 25 467279 1000000 epNum_512_13 ratTable_512_13 * 1000000000 ≤ 139456 * 89 * (1000000 - 467279) ^ ((K40 13 512 * 512) / (40 * 13)) * 21 ^ (512 + 13) * 409600000000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_13 (N : ℕ) : lamScale 13 512 * scaleSumK8 13 512 N (fun d => min (epsilon8 ((13 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((13 : ℝ) / 512))) ≤ (139456 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 13 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 13 512 ≤ (2592 : ℝ) / (89 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 13 512 409600000000000000000000000000000000000000000000000000000000000 1000000000 139456 1000000000 2592 89 21 25 467279 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_13 es_nd_512_13 es_eq_512_13 p_ub_512_13 ratTable_512_13 epNum_512_13 eps_bound_512_13 rat_bound_512_13 gf_val_512_13 N

private def es_512_14 : List ℕ := [14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_14 : List ℕ := List.replicate 14 3975426
private def ratTable_512_14 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000, 46545454546, 42666666667, 39384615385, 36571428572], [33244444445, 31166666667, 29333333334, 27703703704, 26245614036, 24933333334, 23746031747, 22666666667, 21681159421, 20777777778, 19946666667, 19179487180, 18469135803, 17809523810], [16735632184, 16177777778, 15655913979, 15166666667, 14707070708, 14274509804, 13866666667, 13481481482, 13117117118, 12771929825, 12444444445, 12133333334, 11837398374, 11555555556], [10976744187, 10727272728, 10488888889, 10260869566, 10042553192, 9833333334, 9632653062, 9440000000, 9254901961, 9076923077, 8905660378, 8740740741, 8581818182, 8428571429], [8046783626, 7908045978, 7774011300, 7644444445, 7519125684, 7397849463, 7280423281, 7166666667, 7056410257, 6949494950, 6845771145, 6745098040, 6647342996, 6552380953], [6272300470, 6185185186, 6100456622, 6018018019, 5937777778, 5859649123, 5783549784, 5709401710, 5637130802, 5566666667, 5497942387, 5430894309, 5365461848, 5301587302], [5082352942, 5023255814, 4965517242, 4909090910, 4853932585, 4800000000, 4747252748, 4695652174, 4645161291, 4595744681, 4547368422, 4500000000, 4453608248, 4408163266], [4228956229, 4186666667, 4145214522, 4104575164, 4064724920, 4025641026, 3987301588, 3949685535, 3912772586, 3876543210, 3840978594, 3806060607, 3771771772, 3738095239], [3587020649, 3555555556, 3524637682, 3494252874, 3464387465, 3435028249, 3406162465, 3377777778, 3349862259, 3322404372, 3295392954, 3268817205, 3242666667, 3216931217], [3086614174, 3062500000, 3038759690, 3015384616, 2992366413, 2969696970, 2947368422, 2925373135, 2903703704, 2882352942, 2861313869, 2840579711, 2820143885, 2800000000], [2685579197, 2666666667, 2648018649, 2629629630, 2611494253, 2593607306, 2575963719, 2558558559, 2541387025, 2524444445, 2507726270, 2491228071, 2474945534, 2458874459], [2356989248, 2341880342, 2326963907, 2312236287, 2297693921, 2283333334, 2269151139, 2255144033, 2241308794, 2227642277, 2214141415, 2200803213, 2187624751, 2174603175], [2082840237, 2070588236, 2058479533, 2046511628, 2034682081, 2022988506, 2011428572, 2000000000, 1988700565, 1977528090, 1966480447, 1955555556, 1944751382, 1934065935], [1850637523, 1840579711, 1830630631, 1820788531, 1811051694, 1801418440, 1791887126, 1782456141, 1773123910, 1763888889, 1754749569, 1745704468, 1736752137, 1727891157], [1651438241, 1643097644, 1634840872, 1626666667, 1618573798, 1610561057, 1602627258, 1594771242, 1586991870, 1579288026, 1571658616, 1564102565, 1556618820, 1549206350], [1478672986, 1471698114, 1464788733, 1457943926, 1451162791, 1444444445, 1437788019, 1431192661, 1424657535, 1418181819, 1411764706, 1405405406, 1399103140, 1392857143], [1327407408, 1321533924, 1315712188, 1309941521, 1304221252, 1298550725, 1292929293, 1287356322, 1281831188, 1276353277, 1270921986, 1265536724, 1260196906, 1254901961], [1193863320, 1188888889, 1183955740, 1179063361, 1174211249, 1169398908, 1164625851, 1159891599, 1155195682, 1150537635, 1145917002, 1141333334, 1136786189, 1132275133], [1075098815, 1070866142, 1066666667, 1062500000, 1058365759, 1054263566, 1050193051, 1046153847, 1042145594, 1038167939, 1034220533, 1030303031, 1026415095, 1022556391], [968789014, 965174130, 961586122, 958024692, 954489545, 950980393, 947496948, 944038930, 940606061, 937198068, 933814682, 930455636, 927120670, 923809524], [873072361, 869976360, 866902238, 863849766, 860818714, 857808858, 854819977, 851851852, 848904268, 845977012, 843069874, 840182649, 837315131, 834467121], [786440678, 783783784, 781144782, 778523490, 775919733, 773333334, 770764120, 768211921, 765676568, 763157895, 760655738, 758169935, 755700326, 753246754], [707659116, 705376345, 703108253, 700854701, 698615549, 696390659, 694179895, 691983123, 689800211, 687631028, 685475445, 683333334, 681204570, 679089027], [635706915, 633744856, 631794872, 629856851, 627930683, 626016261, 624113476, 622222223, 620342397, 618473896, 616616617, 614770460, 612935324, 611111112], [569732938, 568047338, 566371682, 564705883, 563049854, 561403509, 559766764, 558139535, 556521740, 554913295, 553314122, 551724138, 550143267, 548571429], [509021843, 507575758, 506137866, 504708098, 503286385, 501872660, 500466854, 499068902, 497678738, 496296297, 494921515, 493554328, 492194675, 490842491], [452968037, 451730419, 450499546, 449275363, 448057814, 446846847, 445642408, 444444445, 443252905, 442067737, 440888889, 439716313, 438549956, 437389771], [401055409, 400000000, 398950132, 397905760, 396866841, 395833334, 394805195, 393782384, 392764858, 391752578, 390745502, 389743590, 388746804, 387755103], [352841392, 351945855, 351054853, 350168351, 349286315, 348408711, 347535506, 346666667, 345802162, 344941957, 344086022, 343234324, 342386832, 341543514], [307944308, 307189543, 306438468, 305691057, 304947284, 304207120, 303470541, 302737521, 302008033, 301282052, 300559553, 299840511, 299124901, 298412699], [266033255, 265402844, 264775414, 264150944, 263529412, 262910799, 262295082, 261682243, 261072262, 260465117, 259860789, 259259260, 258660509, 258064517], [226819924, 226299695, 225781846, 225266363, 224753228, 224242425, 223733939, 223227753, 222723853, 222222223, 221722847, 221225711, 220730798, 220238096], [190051968, 189629630, 189209165, 188790561, 188373805, 187958884, 187545788, 187134503, 186725019, 186317322, 185911402, 185507247, 185104845, 184704185], [155507560, 155172414, 154838710, 154506438, 154175589, 153846154, 153518124, 153191490, 152866243, 152542373, 152219874, 151898735, 151578948, 151260505], [122990916, 122733613, 122477384, 122222223, 121968122, 121715077, 121463078, 121212122, 120962200, 120713306, 120465435, 120218580, 119972734, 119727892], [92328582, 92140922, 91954023, 91767882, 91582492, 91397850, 91213951, 91030790, 90848364, 90666667, 90485696, 90305445, 90125912, 89947090], [63366337, 63241107, 63116371, 62992126, 62868370, 62745099, 62622310, 62500000, 62378168, 62256810, 62135923, 62015504, 61895552, 61776062], [35966603, 35897436, 35828535, 35759898, 35691524, 35623410, 35555556, 35487960, 35420620, 35353536, 35286705, 35220126, 35153798, 35087720], [10006254, 9987516, 9968848, 9950249, 9931720, 9913259, 9894868, 9876544, 9858288, 9840099, 9821977, 9803922, 9785933, 9768010]]
private lemma es_nd_512_14 : es_512_14.Nodup := by decide
private lemma es_eq_512_14 : es_512_14.toFinset = exponentsFast8 14 512 := by decide
private lemma p_ub_512_14 : 1000000 * (es_512_14.map (fun e => 213 ^ e * 250 ^ (512 - e))).sum ≤ 468825 * 250 ^ 512 := by decide
private lemma te_512_14 : tailEpsilon8 ((14 : ℝ) / 512) ≤ ((3975426 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 14) ≤ ((31551 : ℝ) / (10000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((31551 : ℝ) / (10000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 14)) ^ 14 ≤ ((31551 : ℝ) / (10000000000000000000000000000000000000000000000000000000 : ℝ)) ^ 14 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 14)) 14, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 14) * ((14 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((14 : ℝ) / 512) = (512 : ℝ) / 14 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((14 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_14 : ∀ d : ℕ, d ∈ Icc 1 14 → min (epsilon8 ((14 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((14 : ℝ) / 512)) ≤ ((epNum_512_14[d - 1]?.getD 0 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_14[d - 1]?.getD 0 = 3975426 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_14
private lemma rat_bound_512_14 : ∀ r : ℕ, r ∈ range ((K40 14 512 * 512) / (40 * 14) + 1) → ∀ d : ℕ, d ∈ Icc 1 14 → (K40 14 512 * 512 - 40 * r * 14) * 1000000000 ≤ ((ratTable_512_14[r]?.getD [])[d - 1]?.getD 0) * (K40 14 512 * (d + r * 14)) := by decide
private lemma gf_val_512_14 : 18144 * midGFTermNat 14 512 ((K40 14 512 * 512) / (40 * 14)) 213 250 468825 1000000 epNum_512_14 ratTable_512_14 * 1000000000 ≤ 161434 * 613 * (1000000 - 468825) ^ ((K40 14 512 * 512) / (40 * 14)) * 213 ^ (512 + 14) * 40960000000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_14 (N : ℕ) : lamScale 14 512 * scaleSumK8 14 512 N (fun d => min (epsilon8 ((14 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((14 : ℝ) / 512))) ≤ (161434 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 14 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 14 512 ≤ (18144 : ℝ) / (613 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 14 512 40960000000000000000000000000000000000000000000000000000000 1000000000 161434 1000000000 18144 613 213 250 468825 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_14 es_nd_512_14 es_eq_512_14 p_ub_512_14 ratTable_512_14 epNum_512_14 eps_bound_512_14 rat_bound_512_14 gf_val_512_14 N

private def es_512_15 : List ℕ := [15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512]
private def epNum_512_15 : List ℕ := List.replicate 15 9909945
private def ratTable_512_15 : List (List ℕ) := [[512000000000, 256000000000, 170666666667, 128000000000, 102400000000, 85333333334, 73142857143, 64000000000, 56888888889, 51200000000, 46545454546, 42666666667, 39384615385, 36571428572, 34133333334], [31107142858, 29277310925, 27650793651, 26195488722, 24885714286, 23700680273, 22623376624, 21639751553, 20738095239, 19908571429, 19142857143, 18433862434, 17775510205, 17162561577, 16590476191], [15594470047, 15107142858, 14649350650, 14218487395, 13812244898, 13428571429, 13065637066, 12721804512, 12395604396, 12085714286, 11790940767, 11510204082, 11242524917, 10987012988, 10742857143], [10198757764, 9981762918, 9773809524, 9574344024, 9382857143, 9198879552, 9021978022, 8851752022, 8687830688, 8529870130, 8377551021, 8230576442, 8088669951, 7951573850, 7819047620], [7456674474, 7336405530, 7219954649, 7107142858, 6997802198, 6891774892, 6788912580, 6689075631, 6592132506, 6497959184, 6406438632, 6317460318, 6230919766, 6146718147, 6064761905], [5796992482, 5721706865, 5648351649, 5576853527, 5507142858, 5439153440, 5372822300, 5308089501, 5244897960, 5183193278, 5122923589, 5064039409, 5006493507, 4950240771, 4895238096], [4684458399, 4633540373, 4583717358, 4534954408, 4487218046, 4440476191, 4394698086, 4349854228, 4305916306, 4262857143, 4220650637, 4179271709, 4138696256, 4098901099, 4059863946], [3886792453, 3850467290, 3814814815, 3779816514, 3745454546, 3711711712, 3678571429, 3646017700, 3614035088, 3582608696, 3551724138, 3521367522, 3491525424, 3462184874, 3433333334], [3286894924, 3259953162, 3233449478, 3207373272, 3181714286, 3156462586, 3131608549, 3107142858, 3083056479, 3059340660, 3035986914, 3012987013, 2990332976, 2968017058, 2946031747], [2819327732, 2798748697, 2778467909, 2758478932, 2738775511, 2719351571, 2700201208, 2681318682, 2662698413, 2644334976, 2626223092, 2608357629, 2590733591, 2573346117, 2556190477], [2444654684, 2428571429, 2412698413, 2397031540, 2381566821, 2366300367, 2351228390, 2336347198, 2321653190, 2307142858, 2292812778, 2278659612, 2264680106, 2250871081, 2237229438], [2137693632, 2124893072, 2112244898, 2099746408, 2087394958, 2075187970, 2063122924, 2051197358, 2039408867, 2027755103, 2016233767, 2004842616, 1993579455, 1982442139, 1971428572], [1881610103, 1871271586, 1861046058, 1850931678, 1840926641, 1831029186, 1821237586, 1811550152, 1801965231, 1792481204, 1783096485, 1773809524, 1764618801, 1755522828, 1746520147], [1664723033, 1656272662, 1647907648, 1639626705, 1631428572, 1623312012, 1615275814, 1607318790, 1599439776, 1591637631, 1583911235, 1576259490, 1568681319, 1561175667, 1553741497], [1478672986, 1471698114, 1464788733, 1457943926, 1451162791, 1444444445, 1437788019, 1431192661, 1424657535, 1418181819, 1411764706, 1405405406, 1399103140, 1392857143, 1386666667], [1317319849, 1311516678, 1305764412, 1300062384, 1294409938, 1288806432, 1283251232, 1277743716, 1272283273, 1266869301, 1261501211, 1256178421, 1250900361, 1245666468, 1240476191], [1176052164, 1171192444, 1166372722, 1161592506, 1156851312, 1152148665, 1147484095, 1142857143, 1138267356, 1133714286, 1129197496, 1124716554, 1120271034, 1115860518, 1111484594], [1051339286, 1047248472, 1043189369, 1039161611, 1035164836, 1031198687, 1027262814, 1023356872, 1019480520, 1015633424, 1011815253, 1008025683, 1004264393, 1000531068, 996825397], [940432262, 936974790, 933542648, 930135558, 926753247, 923395446, 920061888, 916752313, 913466462, 910204082, 906964922, 903748734, 900555276, 897384306, 894235589], [841158842, 838227975, 835317461, 832427089, 829556651, 826705941, 823874756, 821062897, 818270166, 815496369, 812741313, 810004811, 807286674, 804586718, 801904762], [751779782, 749290445, 746817539, 744360903, 741920375, 739495799, 737087018, 734693878, 732316228, 729953918, 727606799, 725274726, 722957554, 720655142, 718367347], [670886076, 668769717, 666666667, 664576803, 662500000, 660436138, 658385094, 656346750, 654320988, 652307693, 650306749, 648318043, 646341464, 644376900, 642424243], [597324127, 595524957, 593736594, 591958940, 590191898, 588435375, 586689276, 584953509, 583227982, 581512606, 579807290, 578111947, 576426489, 574750831, 573084887], [530140380, 528612598, 527093597, 525583300, 524081633, 522588523, 521103897, 519627682, 518159807, 516700202, 515248797, 513805523, 512370312, 510943096, 509523810], [468539771, 467245462, 465958285, 464678179, 463405089, 462138954, 460879720, 459627330, 458381727, 457142858, 455910667, 454685100, 453466105, 452253629, 451047620], [411854104, 410761653, 409674982, 408594045, 407518797, 406449194, 405385191, 404326744, 403273810, 402226346, 401184308, 400147656, 399116348, 398090342, 397069598], [359517721, 358600584, 357688114, 356780276, 355877035, 354978355, 354084203, 353194545, 352309345, 351428572, 350552191, 349680171, 348812478, 347949081, 347089948], [311048558, 310284311, 309523810, 308767028, 308013938, 307264512, 306518724, 305776548, 305037958, 304302926, 303571429, 302843440, 302118934, 301397887, 300680273], [266033255, 265402844, 264775414, 264150944, 263529412, 262910799, 262295082, 261682243, 261072262, 260465117, 259860789, 259259260, 258660509, 258064517, 257471265], [224115335, 223602485, 223091977, 222583795, 222077923, 221574345, 221073045, 220574009, 220077221, 219582665, 219090327, 218600192, 218112245, 217626472, 217142858], [184985746, 184576486, 184169032, 183763374, 183359498, 182957394, 182557050, 182158453, 181761594, 181366460, 180973040, 180581324, 180191299, 179802956, 179416283], [148375230, 148057510, 147741148, 147426135, 147112463, 146800122, 146489105, 146179402, 145871007, 145563910, 145258104, 144953579, 144650329, 144348345, 144047620], [114048115, 113811500, 113575866, 113341205, 113107512, 112874780, 112643004, 112412178, 112182297, 111953353, 111725342, 111498258, 111272096, 111046848, 110822511], [81797236, 81632654, 81468733, 81305469, 81142858, 80980896, 80819579, 80658904, 80498867, 80339463, 80180689, 80022542, 79865017, 79708112, 79551821], [51439754, 51339286, 51239210, 51139522, 51040222, 50941307, 50842775, 50744623, 50646849, 50549451, 50452427, 50355775, 50259492, 50163577, 50068028], [22813689, 22770399, 22727273, 22684311, 22641510, 22598871, 22556391, 22514072, 22471911, 22429907, 22388060, 22346369, 22304833, 22263451, 22222223]]
private lemma es_nd_512_15 : es_512_15.Nodup := by decide
private lemma es_eq_512_15 : es_512_15.toFinset = exponentsFast8 15 512 := by decide
private lemma p_ub_512_15 : 1000000 * (es_512_15.map (fun e => 43 ^ e * 50 ^ (512 - e))).sum ≤ 434792 * 50 ^ 512 := by decide
private lemma te_512_15 : tailEpsilon8 ((15 : ℝ) / 512) ≤ ((9909945 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / 15) ≤ ((73407 : ℝ) / (10000000000000000000000000000000000000000000000000000 : ℝ)) := by
    have hq0 : (0 : ℝ) ≤ ((73407 : ℝ) / (10000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / 15)) ^ 15 ≤ ((73407 : ℝ) / (10000000000000000000000000000000000000000000000000000 : ℝ)) ^ 15 := by
      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / 15)) 15, ← Real.rpow_mul (by norm_num [a0])]
      have hexp : ((512 : ℝ) / 15) * ((15 : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact a0_512_le.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle
  unfold tailEpsilon8
  have h1 : 1 / ((15 : ℝ) / 512) = (512 : ℝ) / 15 := by ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * ((15 : ℝ) / 512) / 8)
  push_cast
  linarith
private lemma eps_bound_512_15 : ∀ d : ℕ, d ∈ Icc 1 15 → min (epsilon8 ((15 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((15 : ℝ) / 512)) ≤ ((epNum_512_15[d - 1]?.getD 0 : ℕ) : ℝ) / (40960000000000000000000000000000000000000000000000000000 : ℝ) := by
  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hget : epNum_512_15[d - 1]?.getD 0 = 9909945 := by
    interval_cases d <;> decide
  rw [hget]
  exact min_le_of_right_le te_512_15
private lemma rat_bound_512_15 : ∀ r : ℕ, r ∈ range ((K40 15 512 * 512) / (40 * 15) + 1) → ∀ d : ℕ, d ∈ Icc 1 15 → (K40 15 512 * 512 - 40 * r * 15) * 1000000000 ≤ ((ratTable_512_15[r]?.getD [])[d - 1]?.getD 0) * (K40 15 512 * (d + r * 15)) := by decide
private lemma gf_val_512_15 : 2016 * midGFTermNat 15 512 ((K40 15 512 * 512) / (40 * 15)) 43 50 434792 1000000 epNum_512_15 ratTable_512_15 * 1000000000 ≤ 103608 * 67 * (1000000 - 434792) ^ ((K40 15 512 * 512) / (40 * 15)) * 43 ^ (512 + 15) * 40960000000000000000000000000000000000000000000000000000 * 1000000000 := by decide
lemma bound_512_15 (N : ℕ) : lamScale 15 512 * scaleSumK8 15 512 N (fun d => min (epsilon8 ((15 : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 ((15 : ℝ) / 512))) ≤ (103608 : ℝ) / (1000000000 : ℝ) := by
  have hlam0 : 0 ≤ lamScale 15 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]
  have hlam_le : lamScale 15 512 ≤ (2016 : ℝ) / (67 : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]
  simpa using numeric_midgf_scale_bound_nat 15 512 40960000000000000000000000000000000000000000000000000000 1000000000 103608 1000000000 2016 67 43 50 434792 1000000 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0 hlam_le es_512_15 es_nd_512_15 es_eq_512_15 p_ub_512_15 ratTable_512_15 epNum_512_15 eps_bound_512_15 rat_bound_512_15 gf_val_512_15 N

end Erdos708H883Split.MidGFData
