import Erdos708.H883.Split.Pointwise

open Finset BigOperators Polynomial

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

lemma choose_mul_pow_le_inv_pow (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (k r : ℕ) :
    ((k + r).choose k : ℝ) * p ^ k ≤ (1 - p)⁻¹ ^ r := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hid : (1 : ℝ) = (p + (1 - p)) ^ (k + r) := by
    rw [add_sub_cancel, one_pow]
  have hterm : ((k + r).choose k : ℝ) * p ^ k * (1 - p) ^ r ≤ 1 := by
    calc
      ((k + r).choose k : ℝ) * p ^ k * (1 - p) ^ r
        = p ^ k * (1 - p) ^ r * ((k + r).choose k : ℝ) := by ring
      _ ≤ ∑ i ∈ range (k + r + 1), p ^ i * (1 - p) ^ (k + r - i) * ((k + r).choose i : ℝ) := by
        have hmem : k ∈ range (k + r + 1) := mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun i => p ^ i * (1 - p) ^ (k + r - i) * ((k + r).choose i : ℝ))
          (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hp0 i) (pow_nonneg hq.le _)) (Nat.cast_nonneg _)) hmem
        rwa [Nat.add_sub_cancel_left] at hle
      _ = (p + (1 - p)) ^ (k + r) := (add_pow p (1 - p) (k + r)).symm
      _ = 1 := hid.symm
  calc
    ((k + r).choose k : ℝ) * p ^ k =
        (((k + r).choose k : ℝ) * p ^ k * (1 - p) ^ r) * (1 - p)⁻¹ ^ r := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    _ ≤ 1 * (1 - p)⁻¹ ^ r := mul_le_mul_of_nonneg_right hterm (by positivity)
    _ = (1 - p)⁻¹ ^ r := one_mul _

lemma E8_count_le_gf (j L k d : ℕ) (x : ℝ) (hx : 0 < x) :
    (E8_count j L k d : ℝ) ≤ x⁻¹ ^ (L + d) * (∑ e ∈ exponents8 j L, x ^ e) ^ k := by
  let p : Polynomial ℝ := ((polyP8 j L) ^ k).map (Nat.castRingHom ℝ)
  have hc : ∀ s, 0 ≤ p.coeff s := fun s => by simp only [p, coeff_map]; exact Nat.cast_nonneg _
  have he : p.eval x = (∑ e ∈ exponents8 j L, x ^ e) ^ k := by
    simp [p, polyP8, Polynomial.map_pow, Polynomial.map_sum, eval_pow, eval_finsetSum]
  have hb : p.coeff (L + d) * x ^ (L + d) ≤ p.eval x := by
    rw [eval_eq_sum, Polynomial.sum]
    by_cases hm : L + d ∈ p.support
    · exact single_le_sum (fun s _ => mul_nonneg (hc s) (pow_nonneg hx.le s)) hm
    · simp only [notMem_support_iff.mp hm, zero_mul]
      exact sum_nonneg (fun s _ => mul_nonneg (hc s) (pow_nonneg hx.le _))
  have hcount : (E8_count j L k d : ℝ) ≤ p.coeff (L + d) := by
    simp only [p, coeff_map, E8_count]
    exact Nat.cast_le.mpr (Nat.sub_le (((polyP8 j L) ^ k).coeff (L + d)) (((polyOmit8 j L) ^ k).coeff (L + d)))
  have hh := (mul_le_mul_of_nonneg_right hcount (pow_nonneg hx.le _)).trans (hb.trans he.le)
  have hmul := mul_le_mul_of_nonneg_left hh (pow_nonneg (inv_nonneg.mpr hx.le) (L + d))
  calc
    (E8_count j L k d : ℝ) = x⁻¹ ^ (L + d) * ((E8_count j L k d : ℝ) * x ^ (L + d)) := by
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hx.ne', one_pow, mul_one]
    _ ≤ _ := hmul

lemma mid_gf_scale_bound (j L N : ℕ) (hj : 0 < j) (hL : 0 < L)
    (x P : ℝ) (hx : 0 < x) (hP_ub : (∑ e ∈ exponents8 j L, x ^ e) ≤ P) (hP1 : P < 1)
    (eps : ℕ → ℝ) (heps0 : ∀ d ∈ Icc 1 j, 0 ≤ eps d) :
    scaleSumK8 j L N eps ≤
      ∑ r ∈ range (⌊KScale j L / ((j : ℝ) / L)⌋₊ + 1),
        (1 - P)⁻¹ ^ r * ∑ d ∈ Icc 1 j, x⁻¹ ^ (L + d) * eps d * countRatioK j L d r := by
  classical
  have hP0 : 0 ≤ P := (sum_nonneg (fun e _ => pow_nonneg hx.le e)).trans hP_ub
  have hq : 0 < 1 - P := sub_pos.mpr hP1
  have hθ : 0 < (j : ℝ) / L := div_pos (by exact_mod_cast hj) (by exact_mod_cast hL)
  let ks := Icc 1 (min N ((L + j) / j))
  let rmax := ⌊KScale j L / ((j : ℝ) / L)⌋₊
  let g : ℕ → ℝ := fun r => (1 - P)⁻¹ ^ r * ∑ d ∈ Icc 1 j, x⁻¹ ^ (L + d) * eps d * countRatioK j L d r
  have hg0 : ∀ r, 0 ≤ g r := fun r =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.le) r)
      (sum_nonneg (fun d hd => mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _) (heps0 d hd))
        (countRatioK_nonneg j L d r)))
  have hterm (k : ℕ) (hk : k ∈ ks) :
      (∑ d ∈ Icc 1 j, (N.choose k : ℝ) * (E8_count j L k d : ℝ) * eps d * countRatioK j L d (N - k)) ≤
        if N - k ≤ rmax then g (N - k) else 0 := by
    have hkN : k ≤ N := (mem_Icc.mp hk).2.trans (min_le_left _ _)
    by_cases hr : N - k ≤ rmax
    · rw [if_pos hr]
      have hbin : (N.choose k : ℝ) * (∑ e ∈ exponents8 j L, x ^ e) ^ k ≤ (1 - P)⁻¹ ^ (N - k) := by
        have hadd : k + (N - k) = N := Nat.add_sub_cancel' hkN
        have hp : (∑ e ∈ exponents8 j L, x ^ e) ^ k ≤ P ^ k :=
          pow_le_pow_left₀ (sum_nonneg (fun _ _ => pow_nonneg hx.le _)) hP_ub k
        calc
          (N.choose k : ℝ) * (∑ e ∈ exponents8 j L, x ^ e) ^ k ≤
              ((k + (N - k)).choose k : ℝ) * P ^ k := by
            rw [hadd]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
          _ ≤ (1 - P)⁻¹ ^ (N - k) := choose_mul_pow_le_inv_pow P hP0 hP1 k (N - k)
      calc
        (∑ d ∈ Icc 1 j, (N.choose k : ℝ) * (E8_count j L k d : ℝ) * eps d * countRatioK j L d (N - k)) ≤
            ∑ d ∈ Icc 1 j,
              ((N.choose k : ℝ) * (∑ e ∈ exponents8 j L, x ^ e) ^ k) *
                (x⁻¹ ^ (L + d) * eps d * countRatioK j L d (N - k)) := by
          apply sum_le_sum
          intro d hd
          have hgf := E8_count_le_gf j L k d x hx
          have hmul := mul_le_mul_of_nonneg_left hgf (Nat.cast_nonneg (N.choose k))
          have hrhs : ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) * (eps d * countRatioK j L d (N - k)) ≤
              ((N.choose k : ℝ) * (x⁻¹ ^ (L + d) * (∑ e ∈ exponents8 j L, x ^ e) ^ k)) *
                (eps d * countRatioK j L d (N - k)) :=
            mul_le_mul_of_nonneg_right hmul (mul_nonneg (heps0 d hd) (countRatioK_nonneg j L d (N - k)))
          linarith
        _ = ((N.choose k : ℝ) * (∑ e ∈ exponents8 j L, x ^ e) ^ k) *
              ∑ d ∈ Icc 1 j, x⁻¹ ^ (L + d) * eps d * countRatioK j L d (N - k) := (mul_sum ..).symm
        _ ≤ g (N - k) := mul_le_mul_of_nonneg_right hbin
            (sum_nonneg (fun d hd => mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _) (heps0 d hd))
              (countRatioK_nonneg j L d (N - k))))
    · rw [if_neg hr]
      have hgt : rmax < N - k := lt_of_not_ge hr
      have hK_lt : KScale j L / ((j : ℝ) / L) < ((N - k : ℕ) : ℝ) :=
        Nat.lt_of_floor_lt (by exact_mod_cast hgt)
      have hK_mul : KScale j L ≤ ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) :=
        ((div_lt_iff₀ hθ).mp hK_lt).le
      apply le_of_eq
      apply sum_eq_zero
      intro d _
      rw [countRatioK_zero_of_large j L d (N - k) hL hK_mul, mul_zero]
  let ks_sub := ks.filter (fun k => N - k ≤ rmax)
  have hinj : Set.InjOn (fun k => N - k) (ks_sub : Set ℕ) := by
    intro a ha b hb he
    dsimp only at he
    have haN : a ≤ N := (mem_Icc.mp (mem_filter.mp ha).1).2.trans (min_le_left _ _)
    have hbN : b ≤ N := (mem_Icc.mp (mem_filter.mp hb).1).2.trans (min_le_left _ _)
    omega
  have hmap : ks_sub.image (fun k => N - k) ⊆ range (rmax + 1) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (by have := (mem_filter.mp hk).2; omega)
  calc
    scaleSumK8 j L N eps ≤ ∑ k ∈ ks, if N - k ≤ rmax then g (N - k) else 0 := sum_le_sum hterm
    _ = ∑ k ∈ ks_sub, g (N - k) := (sum_filter _ _).symm
    _ = ∑ r ∈ ks_sub.image (fun k => N - k), g r := (sum_image hinj).symm
    _ ≤ ∑ r ∈ range (rmax + 1), g r := sum_le_sum_of_subset_of_nonneg hmap (fun r _ _ => hg0 r)

end
end Erdos708H883Split
