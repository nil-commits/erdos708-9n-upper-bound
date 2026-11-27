import Erdos708.H883.Split.MidGF
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset BigOperators

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def generatingUpper8 (j : ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ Icc j 15, x ^ a) +
    (∑ r ∈ Icc 1 4, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ r)) +
    x ^ 256 / (1 - x)

private lemma late_band_bound8 (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (r : ℕ) :
    (∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 5))) ≤
      x ^ 256 * (x ^ 8) ^ r * (∑ k ∈ range 8, x ^ k) := by
  have hp (a : ℕ) (ha : a ∈ Icc 8 15) :
      x ^ (a * 2 ^ (r + 5)) ≤ x ^ (256 + 8 * r + (a - 8)) := by
    apply pow_le_pow_of_le_one hx hx1.le
    have hr : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    have ha' := mem_Icc.mp ha
    have hpow : 2 ^ (r + 5) = 32 * 2 ^ r := by rw [pow_add]; ring
    rw [hpow]
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have h1 : 256 + 8 * r ≤ 8 * 32 * 2 ^ r := by nlinarith
    have h2 : a - 8 ≤ 32 * (a - 8) * 2 ^ r := by nlinarith
    have h3 : a * (32 * 2 ^ r) = 8 * 32 * 2 ^ r + 32 * (a - 8) * 2 ^ r := by
      calc a * (32 * 2 ^ r) = (8 + (a - 8)) * (32 * 2 ^ r) := by rw [Nat.add_sub_cancel' ha'.1]
        _ = 8 * 32 * 2 ^ r + 32 * (a - 8) * 2 ^ r := by ring
    omega
  apply (sum_le_sum hp).trans_eq
  have hre : (∑ a ∈ Icc 8 15, x ^ (256 + 8 * r + (a - 8))) =
      x ^ (256 + 8 * r) * ∑ k ∈ range 8, x ^ k := by
    rw [mul_sum]
    refine Finset.sum_bij (fun a _ => a - 8) ?_ ?_ ?_ ?_
    · intro a ha; have := mem_Icc.mp ha; exact mem_range.mpr (by omega)
    · intro a ha b hb he; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
    · intro k hk; exact ⟨k + 8, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩
    · intro a _; rw [pow_add]
  rw [hre, pow_add, pow_mul, mul_assoc]

private lemma late_series8 (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun r : ℕ => ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 5))) ∧
    (∑' r : ℕ, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 5))) ≤ x ^ 256 / (1 - x) := by
  have hx8 : x ^ 8 < 1 := pow_lt_one₀ hx hx1 (by decide)
  have hs := ((summable_geometric_of_lt_one (pow_nonneg hx 8) hx8).mul_left (x ^ 256)).mul_right
    (∑ k ∈ range 8, x ^ k)
  have hn (r : ℕ) : 0 ≤ ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 5)) :=
    sum_nonneg (fun _ _ => pow_nonneg hx _)
  have hf := hs.of_nonneg_of_le hn (late_band_bound8 x hx hx1)
  refine ⟨hf, (hf.tsum_le_tsum (late_band_bound8 x hx hx1) hs).trans_eq ?_⟩
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hx 8) hx8]
  have hd : 1 - x ≠ 0 := by linarith
  have hd8 : 1 - x ^ 8 ≠ 0 := by linarith
  have hgeom : (1 - x) * ∑ k ∈ range 8, x ^ k = 1 - x ^ 8 := by
    norm_num [sum_range_succ]; ring
  rw [eq_div_iff hd]
  calc
    x ^ 256 * (1 - x ^ 8)⁻¹ * (∑ k ∈ range 8, x ^ k) * (1 - x) =
        x ^ 256 * ((1 - x ^ 8)⁻¹ * ((1 - x) * ∑ k ∈ range 8, x ^ k)) := by ring
    _ = x ^ 256 * ((1 - x ^ 8)⁻¹ * (1 - x ^ 8)) := by rw [hgeom]
    _ = x ^ 256 := by rw [inv_mul_cancel₀ hd8, mul_one]

lemma finite_P_le_generatingUpper8 (j L : ℕ) (hj : j ∈ Icc 8 15) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑ e ∈ exponents8 j L, x ^ e) ≤ generatingUpper8 j x := by
  classical
  have hwitness (e : ℕ) (he : e ∈ exponents8 j L) :
      ∃ v : ℕ × ℕ, v ∈ (range (L + 1)).product (Icc 8 15) ∧ e = v.2 * 2 ^ v.1 ∧ j ≤ e := by
    simp only [exponents8, mem_filter, mem_Icc] at he
    obtain ⟨⟨hj', _⟩, a, ha, r, hr, heq⟩ := he
    exact ⟨(r, a), mem_product.mpr ⟨hr, mem_Icc.mpr ha⟩, heq, hj'⟩
  choose f hf using hwitness
  let w : ℕ × ℕ → ℝ := fun v => if v.1 = 0 ∧ v.2 < j then 0 else x ^ (v.2 * 2 ^ v.1)
  have hn (v : ℕ × ℕ) : 0 ≤ w v := by dsimp [w]; split_ifs <;> positivity
  let t := (exponents8 j L).attach.image (fun e => f e.val e.property)
  have hinj : Set.InjOn (fun e : {e // e ∈ exponents8 j L} => f e.val e.property)
      ((exponents8 j L).attach : Set {e // e ∈ exponents8 j L}) := by
    intro e _ g _ heq
    apply Subtype.ext
    exact (hf e.val e.property).2.1.trans
      ((congrArg (fun v : ℕ × ℕ => v.2 * 2 ^ v.1) heq).trans (hf g.val g.property).2.1.symm)
  have hsub : t ⊆ (range (L + 1)).product (Icc 8 15) := by
    intro v hv; obtain ⟨e, _, rfl⟩ := mem_image.mp hv; exact (hf e.val e.property).1
  have heq : (∑ e ∈ exponents8 j L, x ^ e) = ∑ v ∈ t, w v := by
    rw [show (∑ v ∈ t, w v) = ∑ e ∈ (exponents8 j L).attach, w (f e.val e.property) from sum_image hinj]
    rw [← sum_attach (exponents8 j L) (fun e => x ^ e)]
    apply sum_congr rfl
    intro e _
    dsimp only [w]
    rw [if_neg]
    · exact congrArg (fun n : ℕ => x ^ n) (hf e.val e.property).2.1
    · rintro ⟨h0, hsmall⟩
      have hE := (hf e.val e.property).2.1
      rw [h0, pow_zero, mul_one] at hE
      have := (hf e.val e.property).2.2
      omega
  have hb := sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hn v)
  have hsplit : (∑ v ∈ (range (L + 1)).product (Icc 8 15), w v) =
      (∑ a ∈ Icc j 15, x ^ a) + (∑ r ∈ range L, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 1))) := by
    rw [Finset.product_eq_sprod, Finset.sum_product, sum_range_succ']
    simp only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
      pow_zero, mul_one, true_and]
    rw [add_comm]
    congr 1
    have hsj : Icc j 15 ⊆ Icc 8 15 := fun a ha => by
      have := (mem_Icc.mp hj).1; have := (mem_Icc.mp ha).1; have := (mem_Icc.mp ha).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    symm
    calc
      (∑ a ∈ Icc j 15, x ^ a) = ∑ a ∈ Icc j 15, if a < j then 0 else x ^ a := by
        apply sum_congr rfl
        intro a ha
        rw [if_neg (by have := (mem_Icc.mp ha).1; omega)]
      _ = ∑ a ∈ Icc 8 15, if a < j then 0 else x ^ a := by
        apply sum_subset hsj
        intro a ha hnot
        have := mem_Icc.mp ha
        have : a < j := by
          by_contra hge
          exact hnot (mem_Icc.mpr ⟨by omega, this.2⟩)
        rw [if_pos this]
  have hLpart : (∑ r ∈ range L, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 1))) ≤
      (∑ r ∈ Icc 1 4, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ r)) + x ^ 256 / (1 - x) := by
    let g : ℕ → ℝ := fun r => ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 1))
    have hg0 : ∀ r, 0 ≤ g r := fun r => sum_nonneg (fun _ _ => pow_nonneg hx0 _)
    have hsplit_r := (Finset.sum_filter_add_sum_filter_not (range L) (· < 4) g).symm
    have hsub4 : (range L).filter (· < 4) ⊆ range 4 := fun r hr =>
      mem_range.mpr (mem_filter.mp hr).2
    have hlo4 : (∑ r ∈ (range L).filter (· < 4), g r) ≤ ∑ r ∈ range 4, g r :=
      sum_le_sum_of_subset_of_nonneg hsub4 (fun r _ _ => hg0 r)
    have hhi4 : (∑ r ∈ (range L).filter (fun r => ¬ r < 4), g r) ≤
        ∑ r ∈ range L, g (r + 4) := by
      have hm : (∑ r ∈ (range L).filter (fun r => ¬ r < 4), g r) =
          ∑ r ∈ ((range L).filter (fun r => ¬ r < 4)).image (· - 4), g (r + 4) := by
        refine Finset.sum_bij (fun r _ => r - 4) ?_ ?_ ?_ ?_
        · intro r hr; exact mem_image_of_mem _ hr
        · intro a ha b hb he
          have ha4 : 4 ≤ a := le_of_not_gt (mem_filter.mp ha).2
          have hb4 : 4 ≤ b := le_of_not_gt (mem_filter.mp hb).2
          omega
        · intro k hk; obtain ⟨r, hr, rfl⟩ := mem_image.mp hk; exact ⟨r, hr, rfl⟩
        · intro r hr
          have hr4 : 4 ≤ r := le_of_not_gt (mem_filter.mp hr).2
          rw [Nat.sub_add_cancel hr4]
      rw [hm]
      apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hg0 (r + 4))
      intro k hk
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
      have hrL : r < L := mem_range.mp (mem_filter.mp hr).1
      have hr4 : 4 ≤ r := le_of_not_gt (mem_filter.mp hr).2
      exact mem_range.mpr (by omega)
    have hfront : (∑ r ∈ range 4, g r) = ∑ r ∈ Icc 1 4, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ r) := by
      norm_num [g, sum_range_succ, sum_Icc_succ_top]
    have htail : (∑ r ∈ range L, g (r + 4)) ≤ x ^ 256 / (1 - x) := by
      have hls := late_series8 x hx0 hx1
      have heq4 : (fun r => g (r + 4)) = (fun r => ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ (r + 5))) := rfl
      rw [heq4]
      exact (hls.1.sum_le_tsum (range L) (fun r _ => sum_nonneg (fun _ _ => pow_nonneg hx0 _))).trans hls.2
    linarith [hsplit_r, hlo4, hhi4, hfront, htail]
  rw [heq]
  have hgu : generatingUpper8 j x =
      (∑ a ∈ Icc j 15, x ^ a) + (∑ r ∈ Icc 1 4, ∑ a ∈ Icc 8 15, x ^ (a * 2 ^ r)) + x ^ 256 / (1 - x) := rfl
  linarith [hb, hsplit, hLpart, hgu]

private lemma K40_tail (j L : ℕ) (hL : 1024 ≤ L) : K40 j L = 41 := by
  unfold K40
  split_ifs <;> omega

lemma lamScale_pos_and_le_61 (j L : ℕ) (hj : j ∈ Icc 8 15) (hL : 1024 ≤ L) :
    0 < lamScale j L ∧ lamScale j L ≤ 61 := by
  have hK : KScale j L = 41 / 40 := by simp [KScale, K40_tail j L hL]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1024 : (1024 : ℝ) ≤ L := by exact_mod_cast hL
  have hj15 : (j : ℝ) ≤ 15 := by exact_mod_cast (mem_Icc.mp hj).2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hth : (j : ℝ) / L ≤ 15 / 1024 := by
    apply (div_le_iff₀ hL0).mpr
    nlinarith
  have hth0 : 0 ≤ (j : ℝ) / L := by positivity
  have hden : (49 / 2560 : ℝ) ≤ 41 / 40 - 1025 / 1024 - (1 / 3 : ℝ) * ((j : ℝ) / L) := by
    linarith
  have h1 : rho = 9 / 8 := by norm_num [rho]
  have h2 : Hstar = 1025 / 1024 := by norm_num [Hstar]
  have hden' : (49 / 2560 : ℝ) ≤ 41 / 40 - 1025 / 1024 - (1 / 3 : ℝ) * ((j : ℝ) / L) := hden
  unfold lamScale
  rw [hK, h1, h2]
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith)

def tailD8 (j : ℕ) : ℝ := ∑ d ∈ Icc 1 j, (tailX8 j)⁻¹ ^ d

lemma tail_params8_bounds (j : ℕ) (hj : j ∈ Icc 8 15) :
    0 < tailX8 j ∧ tailX8 j < 1 ∧ 0 < tailP8 j ∧ tailP8 j < 1 ∧
    0 < tailSig8 j ∧ tailSig8 j < 1 ∧
    generatingUpper8 j (tailX8 j) ≤ tailP8 j ∧
    (a0 * (tailX8 j)⁻¹ ^ j) ^ 40 ≤ (tailSig8 j) ^ 40 * (1 - tailP8 j) ^ 41 := by
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  interval_cases j
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]
  · refine ⟨by norm_num [tailX8], by norm_num [tailX8], by norm_num [tailP8], by norm_num [tailP8],
      by norm_num [tailSig8], by norm_num [tailSig8], ?_, ?_⟩
    · norm_num [generatingUpper8, tailX8, tailP8, sum_Icc_succ_top]
    · norm_num [a0, tailX8, tailP8, tailSig8]

private lemma geom_range_inv_bound (P : ℝ) (hP0 : 0 < P) (hP1 : P < 1) (rmax : ℕ) :
    (∑ r ∈ range (rmax + 1), (1 - P)⁻¹ ^ r) ≤ (1 - P)⁻¹ ^ rmax / P := by
  let q := (1 - P)⁻¹
  have h1P : 0 < 1 - P := sub_pos.mpr hP1
  have hq1 : 1 < q := (one_lt_inv₀ h1P).mpr (by linarith)
  have hqm1 : q - 1 = P / (1 - P) := by
    dsimp [q]
    field_simp
    ring
  have hqpos : 0 < q - 1 := by linarith
  have hg := geom_sum_mul q (rmax + 1)
  have hle : (∑ r ∈ range (rmax + 1), q ^ r) * (q - 1) ≤ q ^ (rmax + 1) := by
    rw [hg]; linarith
  have hdiv := (le_div_iff₀ hqpos).mpr hle
  apply hdiv.trans_eq
  rw [pow_succ, hqm1]
  dsimp [q]
  field_simp

lemma tail_scale_bound8 (j m N : ℕ) (hj : j ∈ Icc 8 15) :
    lamScale j (1024 * 2 ^ m) *
        scaleSumK8 j (1024 * 2 ^ m) N (fun _ => tailEpsilon8 ((j : ℝ) / (1024 * 2 ^ m : ℕ))) ≤
      61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j *
        (tailSig8 j ^ (1024 / j)) ^ (m + 1) := by
  let L := 1024 * 2 ^ m
  have hLpos : 0 < L := by positivity
  have hLge : 1024 ≤ L := by have := Nat.one_le_pow m 2 (by omega); exact Nat.le_mul_of_pos_right 1024 this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by have := (mem_Icc.mp hj).1; omega : 0 < j)
  have hjpos : 0 < j := by have := (mem_Icc.mp hj).1; omega
  have ha0 : 0 < a0 := by norm_num [a0]
  obtain ⟨hx0, hx1, hp0, hp1, hs0, hs1, hgen, hsig⟩ := tail_params8_bounds j hj
  have hD0 : 0 ≤ tailD8 j := sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr hx0.le) _)
  obtain ⟨hlam_pos, hlam⟩ := lamScale_pos_and_le_61 j L hj hLge
  have hP_ub : (∑ e ∈ exponents8 j L, tailX8 j ^ e) ≤ tailP8 j :=
    (finite_P_le_generatingUpper8 j L hj (tailX8 j) hx0.le hx1).trans hgen
  have hgf := mid_gf_scale_bound j L N hjpos hLpos (tailX8 j) (tailP8 j) hx0 hP_ub hp1
    (fun _ => tailEpsilon8 ((j : ℝ) / L)) (fun _ _ => tailEpsilon8_nonneg _ (by positivity))
  let rmax := ⌊KScale j L / ((j : ℝ) / L)⌋₊
  have hcratio (d : ℕ) (hd : d ∈ Icc 1 j) (r : ℕ) :
      countRatioK j L d r ≤ L := countRatioK_le_L j L d r hLpos (mem_Icc.mp hd).1
  have hε_eq : (tailEpsilon8 ((j : ℝ) / L) : ℝ) * (L : ℝ) =
      (9 * (j : ℝ) / 8) * a0 ^ ((L : ℝ) / j) := by
    unfold tailEpsilon8
    have hdiv : 1 / ((j : ℝ) / L) = (L : ℝ) / j := one_div_div _ _
    rw [hdiv]
    field_simp
  have hd_sum (r : ℕ) :
      (∑ d ∈ Icc 1 j, (tailX8 j)⁻¹ ^ (L + d) * tailEpsilon8 ((j : ℝ) / L) * countRatioK j L d r) ≤
        (9 * (j : ℝ) / 8) * tailD8 j * (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 j, (tailX8 j)⁻¹ ^ (L + d) * (tailEpsilon8 ((j : ℝ) / L) * L) := by
        apply sum_le_sum
        intro d hd
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hcratio d hd r) (tailEpsilon8_nonneg _ (by positivity)))
          (pow_nonneg (inv_nonneg.mpr hx0.le) _)
      _ = (9 * (j : ℝ) / 8) * (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L) *
          ∑ d ∈ Icc 1 j, (tailX8 j)⁻¹ ^ d := by
        rw [hε_eq, mul_sum]
        apply sum_congr rfl
        intro d _
        rw [pow_add]
        ring
      _ = _ := by unfold tailD8; ring
  have hgeom := geom_range_inv_bound (tailP8 j) hp0 hp1 rmax
  have hrmax_le : (rmax : ℝ) ≤ (41 / 40 : ℝ) * ((L : ℝ) / j) := by
    have hK : KScale j L = 41 / 40 := by simp [KScale, K40_tail j L hLge]
    have hf := Nat.floor_le (show 0 ≤ (41 / 40 : ℝ) / ((j : ℝ) / L) by positivity)
    dsimp only [rmax]
    rw [hK]
    calc (⌊(41 / 40 : ℝ) / ((j : ℝ) / L)⌋₊ : ℝ) ≤ (41 / 40 : ℝ) / ((j : ℝ) / L) := hf
      _ = (41 / 40 : ℝ) * ((L : ℝ) / j) := by rw [div_div_eq_mul_div, mul_div_assoc']
  have hq_ge : 1 ≤ (1 - tailP8 j)⁻¹ := (one_le_inv₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hrpow_q : (1 - tailP8 j)⁻¹ ^ rmax ≤ (1 - tailP8 j)⁻¹ ^ ((41 / 40 : ℝ) * ((L : ℝ) / j)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq_ge hrmax_le
  have hbase_le : a0 * (tailX8 j)⁻¹ ^ j * (1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ) ≤ tailSig8 j := by
    have h40 : (a0 * (tailX8 j)⁻¹ ^ j * (1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ)) ^ (40 : ℕ) =
        (a0 * (tailX8 j)⁻¹ ^ j) ^ 40 * ((1 - tailP8 j) ^ 41)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ)) 40,
        ← Real.rpow_mul (inv_nonneg.mpr (sub_pos.mpr hp1).le)]
      norm_num [Real.rpow_natCast, inv_pow]
    have hle40 : (a0 * (tailX8 j)⁻¹ ^ j * (1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ)) ^ (40 : ℕ) ≤
        (tailSig8 j) ^ (40 : ℕ) := by
      rw [h40]
      exact (mul_inv_le_iff₀ (pow_pos (sub_pos.mpr hp1) 41)).mpr hsig
    exact le_of_pow_le_pow_left₀ (by decide) hs0.le hle40
  have hcomb : a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L * (1 - tailP8 j)⁻¹ ^ rmax ≤
      tailSig8 j ^ ((L : ℝ) / j) := by
    calc
      a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L * (1 - tailP8 j)⁻¹ ^ rmax ≤
          a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L * (1 - tailP8 j)⁻¹ ^ ((41 / 40 : ℝ) * ((L : ℝ) / j)) := by
        exact mul_le_mul_of_nonneg_left hrpow_q (by positivity)
      _ = (a0 * (tailX8 j)⁻¹ ^ j * (1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ)) ^ ((L : ℝ) / j) := by
        have hxL : (tailX8 j)⁻¹ ^ L = ((tailX8 j)⁻¹ ^ j) ^ ((L : ℝ) / j) := by
          rw [← Real.rpow_natCast (tailX8 j)⁻¹ L, ← Real.rpow_natCast (tailX8 j)⁻¹ j,
            ← Real.rpow_mul (inv_nonneg.mpr hx0.le)]
          congr 1
          field_simp
        have hqL : (1 - tailP8 j)⁻¹ ^ ((41 / 40 : ℝ) * ((L : ℝ) / j)) =
            ((1 - tailP8 j)⁻¹ ^ (41 / 40 : ℝ)) ^ ((L : ℝ) / j) := by
          rw [← Real.rpow_mul (inv_nonneg.mpr (sub_pos.mpr hp1).le)]
        rw [hxL, hqL, ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ tailSig8 j ^ ((L : ℝ) / j) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have hsig_dyad : tailSig8 j ^ ((L : ℝ) / j) ≤ (tailSig8 j ^ (1024 / j)) ^ (m + 1) := by
    have hnat : (1024 / j) * (m + 1) * j ≤ L := by
      have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h1 : (1024 / j) * j ≤ 1024 := Nat.div_mul_le_self 1024 j
      calc (1024 / j) * (m + 1) * j = ((1024 / j) * j) * (m + 1) := by ring
        _ ≤ 1024 * 2 ^ m := Nat.mul_le_mul h1 hm2
        _ = L := rfl
    have hexp : (((1024 / j) * (m + 1) : ℕ) : ℝ) ≤ (L : ℝ) / j :=
      (le_div_iff₀ hj0).mpr (by exact_mod_cast hnat)
    have hrp := Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le hexp
    rw [Real.rpow_natCast, pow_mul] at hrp
    exact hrp
  have hscale_le : scaleSumK8 j L N (fun _ => tailEpsilon8 ((j : ℝ) / L)) ≤
      (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j * (tailSig8 j ^ (1024 / j)) ^ (m + 1) := by
    calc
      scaleSumK8 j L N (fun _ => tailEpsilon8 ((j : ℝ) / L)) ≤
          ∑ r ∈ range (rmax + 1), (1 - tailP8 j)⁻¹ ^ r *
            ((9 * (j : ℝ) / 8) * tailD8 j * (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L)) := by
        apply hgf.trans
        apply sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (hd_sum r) (by positivity)
      _ = (∑ r ∈ range (rmax + 1), (1 - tailP8 j)⁻¹ ^ r) *
            ((9 * (j : ℝ) / 8) * tailD8 j * (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L)) :=
        (sum_mul ..).symm
      _ ≤ ((1 - tailP8 j)⁻¹ ^ rmax / tailP8 j) *
            ((9 * (j : ℝ) / 8) * tailD8 j * (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L)) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j *
            (a0 ^ ((L : ℝ) / j) * (tailX8 j)⁻¹ ^ L * (1 - tailP8 j)⁻¹ ^ rmax) := by ring
      _ ≤ (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j * tailSig8 j ^ ((L : ℝ) / j) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j * (tailSig8 j ^ (1024 / j)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hsig_dyad (by positivity)
  calc
    lamScale j L * scaleSumK8 j L N (fun _ => tailEpsilon8 ((j : ℝ) / L)) ≤
        61 * scaleSumK8 j L N (fun _ => tailEpsilon8 ((j : ℝ) / L)) :=
      mul_le_mul_of_nonneg_right hlam (scaleSumK8_nonneg _ _ _ _ (fun _ _ => tailEpsilon8_nonneg _ (by positivity)))
    _ ≤ 61 * ((9 * (j : ℝ) / 8) * tailD8 j / tailP8 j * (tailSig8 j ^ (1024 / j)) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hscale_le (by norm_num)
    _ = _ := by ring

def tailTerm8 (m : ℕ) : ℝ :=
  ∑ j ∈ Icc (8 : ℕ) 15, 61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j *
    (tailSig8 j ^ (1024 / j)) ^ (m + 1)

lemma tailTerm8_nonneg (m : ℕ) : 0 ≤ tailTerm8 m := by
  apply sum_nonneg
  intro j hj
  obtain ⟨hx0, _, hp0, _, hs0, _, _, _⟩ := tail_params8_bounds j hj
  have hD0 : 0 ≤ tailD8 j := sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr hx0.le) _)
  positivity

private lemma tail_j_const (j : ℕ) (hj : j ∈ Icc (8 : ℕ) 15) :
    0 ≤ 61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j ∧
    0 ≤ tailSig8 j ^ (1024 / j) ∧ tailSig8 j ^ (1024 / j) < 1 := by
  obtain ⟨hx0, _, hp0, _, hs0, hs1, _, _⟩ := tail_params8_bounds j hj
  have hd : 0 ≤ tailD8 j := sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr hx0.le) _)
  have hj' := mem_Icc.mp hj
  have hpowpos : 0 < 1024 / j := Nat.div_pos (by omega) (by omega)
  exact ⟨by positivity, pow_nonneg hs0.le _, pow_lt_one₀ hs0.le hs1 hpowpos.ne'⟩

lemma tail_summable_and_bound8 :
    Summable tailTerm8 ∧ (∑' m, tailTerm8 m) < 1 / 1000 := by
  have hs_each (j : ℕ) (hj : j ∈ Icc (8 : ℕ) 15) :
      Summable (fun m : ℕ => 61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j *
        (tailSig8 j ^ (1024 / j)) ^ (m + 1)) := by
    obtain ⟨_, hq0, hq1⟩ := tail_j_const j hj
    have hpow := (summable_geometric_of_lt_one hq0 hq1).mul_left (tailSig8 j ^ (1024 / j))
    have hmul := hpow.mul_left (61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j)
    simpa only [pow_succ', mul_assoc] using hmul
  have hs : Summable tailTerm8 := by
    unfold tailTerm8
    exact summable_sum (fun j hj => hs_each j hj)
  refine ⟨hs, ?_⟩
  have htsum : (∑' m : ℕ, tailTerm8 m) =
      ∑ j ∈ Icc (8 : ℕ) 15, (61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j) *
        (tailSig8 j ^ (1024 / j)) / (1 - tailSig8 j ^ (1024 / j)) := by
    unfold tailTerm8
    rw [Summable.tsum_finsetSum (fun j hj => hs_each j hj)]
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, hq0, hq1⟩ := tail_j_const j hj
    simp_rw [pow_succ', ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    ring
  rw [htsum]
  norm_num [sum_Icc_succ_top, tailD8, tailX8, tailP8, tailSig8]

end
end Erdos708H883Split
