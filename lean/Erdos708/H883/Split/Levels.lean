import Erdos708.H883.Split.Defs
import Erdos708.H17.Proofs.Lemma4

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split.Rounded8
noncomputable section

@[simp] lemma level8_zero : level8 0 = 1 := by simp [level8]

lemma level8_succ (i : ℕ) :
    level8 (i + 1) = ((15 - i % 8 : ℕ) : ℝ≥0) / 2 ^ (i / 8 + 4) := by
  simp [level8]

lemma level8_pos (i : ℕ) : 0 < level8 i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [level8_succ]
    have h : 0 < 15 - i % 8 := by omega
    positivity

lemma level8_eq_scale (i : ℕ) :
    (level8 i : ℝ) = (scaleJ8 i : ℝ) / (scaleL8 i : ℝ) := by
  cases i with
  | zero => norm_num [level8, scaleJ8, scaleL8]
  | succ i =>
    rw [level8_succ]
    simp only [scaleJ8, scaleL8, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]

lemma level8_adjacent (i : ℕ) :
    level8 (i + 1) < level8 i ∧ level8 i ≤ (9 / 8 : ℝ≥0) * level8 (i + 1) := by
  suffices hr : (level8 (i + 1) : ℝ) < level8 i ∧
      (level8 i : ℝ) ≤ (9 / 8 : ℝ) * (level8 (i + 1) : ℝ) by exact_mod_cast hr
  cases i with
  | zero => norm_num [level8]
  | succ i =>
    rw [level8_succ i, level8_succ (i + 1)]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    have hmod : i % 8 < 8 := Nat.mod_lt _ (by omega)
    by_cases h : i % 8 = 7
    · have hm : (i + 1) % 8 = 0 := by omega
      have hd : (i + 1) / 8 = i / 8 + 1 := by omega
      rw [h, hm, hd, show i / 8 + 1 + 4 = (i / 8 + 4) + 1 by omega, pow_succ]
      norm_num only [Nat.reduceSub, Nat.cast_ofNat]
      have hp : (0 : ℝ) < 2 ^ (i / 8 + 4) := by positivity
      constructor
      · apply (div_lt_div_iff₀ (by positivity) hp).mpr
        nlinarith
      · rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hp (by positivity)).mpr
        nlinarith
    · have hm : (i + 1) % 8 = i % 8 + 1 := by omega
      have hd : (i + 1) / 8 = i / 8 := by omega
      rw [hm, hd]
      have hi : 8 ≤ 15 - (i % 8 + 1) := by omega
      have hr : ((15 - i % 8 : ℕ) : ℝ) = (15 - (i % 8 + 1) : ℕ) + 1 := by
        norm_cast; omega
      rw [hr]
      constructor
      · exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by simp)
      · rw [← mul_div_assoc]
        apply (div_le_div_iff_of_pos_right (by positivity)).mpr
        have hi' : (8 : ℝ) ≤ (15 - (i % 8 + 1) : ℕ) := by exact_mod_cast hi
        nlinarith

lemma level8_strictAnti : StrictAnti level8 :=
  strictAnti_nat_of_succ_lt (fun i => (level8_adjacent i).1)

lemma level8_antitone : Antitone level8 := level8_strictAnti.antitone

lemma level8_le_one (i : ℕ) : level8 i ≤ 1 := by
  simpa using level8_antitone (Nat.zero_le i)

lemma exists_level8_le {u : ℝ} (hu : 0 < u) : ∃ i : ℕ, (level8 i : ℝ) ≤ u := by
  obtain ⟨h, hh⟩ := Erdos708H17.Rounded.exists_dyadic_le hu
  refine ⟨8 * h + 8, ?_⟩
  have he : level8 (8 * h + 8) = (2 : ℝ≥0)⁻¹ ^ (h + 1) := by
    rw [show 8 * h + 8 = (8 * h + 7) + 1 by omega, level8_succ]
    have hm : (8 * h + 7) % 8 = 7 := by omega
    have hd : (8 * h + 7) / 8 = h := by omega
    rw [hm, hd]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    rw [pow_add]
    norm_num
    simp [inv_pow, pow_succ]
    <;> field_simp <;> norm_num
  rw [he]
  simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ h)).trans hh

lemma rounded_le {u : ℝ} (hu : 0 < u) : (level8 (roundIndex u) : ℝ) ≤ u := by
  rw [roundIndex, dite_eq_left (exists_level8_le hu)]
  exact Nat.find_spec (exists_level8_le hu)

lemma rounding_factor8 {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    u ≤ (9 / 8 : ℝ) * (level8 (roundIndex u) : ℝ) := by
  rw [roundIndex, dite_eq_left (exists_level8_le hu)]
  generalize he : Nat.find (exists_level8_le hu) = i
  cases i with
  | zero => simp; linarith
  | succ i =>
    have hlt : u < (level8 i : ℝ) := lt_of_not_ge (Nat.find_min (exists_level8_le hu) (by omega))
    have had : (level8 i : ℝ) ≤ (9 / 8 : ℝ) * (level8 (i + 1) : ℝ) := by
      exact_mod_cast (level8_adjacent i).2
    exact hlt.le.trans had

lemma roundIndex_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    roundIndex v ≤ roundIndex u := by
  rw [roundIndex, dite_eq_left (exists_level8_le (hu.trans_le huv)),
    roundIndex, dite_eq_left (exists_level8_le hu)]
  exact Nat.find_min' _ ((Nat.find_spec (exists_level8_le hu)).trans huv)

lemma levelV_spec (i : ℕ) (hi : i < 24) :
    levelV i ∈ Erdos708H883.Knapsack.levels ∧ (level8 i : ℝ) = (levelV i : ℝ) / 64 := by
  interval_cases i <;>
    exact ⟨by decide, by norm_num [levelV, level8]⟩

lemma level8_succ_eq (i : ℕ) (hi : i < 24) :
    (if i = 0 then (1 : ℝ) else (level8 (i - 1) : ℝ)) =
      (Erdos708H883.Knapsack.succ (levelV i) : ℝ) / 64 := by
  interval_cases i <;>
    norm_num [level8, levelV, Erdos708H883.Knapsack.succ]

lemma level8_le_eighth_of_ge24 {i : ℕ} (hi : 24 ≤ i) : (level8 i : ℝ) ≤ 1 / 8 := by
  have hh : (level8 i : ℝ) ≤ level8 24 := by exact_mod_cast level8_antitone hi
  have h24 : (level8 24 : ℝ) = 1 / 8 := by norm_num [level8]
  linarith

lemma level8_gt_eighth_of_lt24 {i : ℕ} (hi : i < 24) : (1 / 8 : ℝ) < level8 i := by
  have hh : (level8 23 : ℝ) ≤ level8 i := by exact_mod_cast level8_antitone (by omega)
  have h23 : (level8 23 : ℝ) = 9 / 64 := by norm_num [level8]
  linarith

lemma roundIndex_zero_of_lt24_eta_gt {i : ℕ} (hi : i < 24) :
    60 ≤ Erdos708H883.Knapsack.E (levelV i) := by
  revert i hi
  decide

private lemma E_levelV_step (i : ℕ) (hi : i < 23) :
    Erdos708H883.Knapsack.E (levelV (i + 1)) ≤ Erdos708H883.Knapsack.E (levelV i) := by
  revert i hi
  decide

private lemma E_levelV_anti {i j : ℕ} (hi : i ≤ j) (hj : j < 24) :
    Erdos708H883.Knapsack.E (levelV j) ≤ Erdos708H883.Knapsack.E (levelV i) := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (E_levelV_step k (by omega)).trans (ih (by omega))

private lemma E_levelV_le_240 (i : ℕ) (hi : i < 24) :
    Erdos708H883.Knapsack.E (levelV i) ≤ 240 := by
  exact (E_levelV_anti (Nat.zero_le i) hi).trans (by decide)

lemma eta8_pos (i : ℕ) : 0 < eta8 i := by
  unfold eta8
  split_ifs with hi
  · have h60 : (60 : ℝ) ≤ Erdos708H883.Knapsack.E (levelV i) := by
      exact_mod_cast roundIndex_zero_of_lt24_eta_gt hi
    linarith
  · have hp : (0 : ℝ) < level8 i := by exact_mod_cast level8_pos i
    positivity

lemma eta8_le_third (i : ℕ) : eta8 i ≤ 1 / 3 := by
  unfold eta8
  split_ifs with hi
  · have hle : (Erdos708H883.Knapsack.E (levelV i) : ℝ) ≤ 240 := by
      exact_mod_cast E_levelV_le_240 i hi
    linarith
  · have h8 := level8_le_eighth_of_ge24 (show 24 ≤ i by omega)
    linarith

lemma scaleL8_pos (i : ℕ) : 0 < scaleL8 i := by
  unfold scaleL8
  split_ifs <;> positivity

private lemma E_levelV_le_linear (i : ℕ) (hi : i < 24) :
    Erdos708H883.Knapsack.E (levelV i) * 27 * scaleL8 i ≤ 11520 * scaleJ8 i := by
  revert i hi
  decide

lemma eta8_le_linear (i : ℕ) : eta8 i ≤ 16 * (level8 i : ℝ) / 27 := by
  unfold eta8
  split_ifs with hi
  · rw [level8_eq_scale]
    have hL : (0 : ℝ) < scaleL8 i := by exact_mod_cast scaleL8_pos i
    have hr : (Erdos708H883.Knapsack.E (levelV i) : ℝ) * 27 * (scaleL8 i : ℝ) ≤
        11520 * (scaleJ8 i : ℝ) := by exact_mod_cast E_levelV_le_linear i hi
    rw [mul_div_assoc', div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · exact le_rfl

lemma eta8_antitone : Antitone eta8 := by
  intro i j hij
  unfold eta8
  by_cases hi : i < 24 <;> by_cases hj : j < 24
  · simp only [hi, hj, ↓reduceIte]
    have hnat : (Erdos708H883.Knapsack.E (levelV j) : ℝ) ≤ Erdos708H883.Knapsack.E (levelV i) := by
      exact_mod_cast E_levelV_anti hij hj
    linarith
  · simp only [hi, hj, ↓reduceIte]
    have hlo : (level8 j : ℝ) ≤ 1 / 8 := level8_le_eighth_of_ge24 (by omega)
    have h60 : (60 : ℝ) ≤ Erdos708H883.Knapsack.E (levelV i) := by
      exact_mod_cast roundIndex_zero_of_lt24_eta_gt hi
    linarith
  · omega
  · simp only [hi, hj, ↓reduceIte]
    have hle : (level8 j : ℝ) ≤ level8 i := by exact_mod_cast level8_antitone hij
    linarith

end
end Erdos708H883Split.Rounded8
