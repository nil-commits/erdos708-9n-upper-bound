import Erdos708.H883.Split.Retention

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable

lemma carrier_index8 (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m) :
    carrierLength8 A m k ∈ Icc 1 (Rounded8.effectiveList (small A m) m k).length ∧
    1 < Rounded8.partialMass (small A m) m k (carrierLength8 A m k) ∧
    Rounded8.partialMass (small A m) m k (carrierLength8 A m k - 1) ≤ 1 := by
  have hfull : Rounded8.partialMass (small A m) m k
      (Rounded8.effectiveList (small A m) m k).length = B8 A m k := by
    simp only [Rounded8.partialMass, Rounded8.prefixLevels, List.take_length, B8,
      Rounded8.B_eq_effectiveList_sum]
  have hex : ∃ i, 1 < Rounded8.partialMass (small A m) m k i := by
    refine ⟨(Rounded8.effectiveList (small A m) m k).length, ?_⟩
    rw [hfull]
    have := (mem_filter.mp hk).2
    norm_num [T] at this
    linarith
  have hs := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra hh
    have hz : Nat.find hex = 0 := by omega
    rw [hz] at hs
    norm_num [Rounded8.partialMass, Rounded8.prefixLevels] at hs
  have hlen := Nat.find_min' hex (show 1 < Rounded8.partialMass (small A m) m k
    (Rounded8.effectiveList (small A m) m k).length by
      rw [hfull]; have := (mem_filter.mp hk).2; norm_num [T] at this; linarith)
  have hprev := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa only [carrierLength8, dite_eq_left hex] using
    (show Nat.find hex ∈ Icc 1 (Rounded8.effectiveList (small A m) m k).length ∧
      1 < Rounded8.partialMass (small A m) m k (Nat.find hex) ∧
      Rounded8.partialMass (small A m) m k (Nat.find hex - 1) ≤ 1 from
      ⟨mem_Icc.mpr ⟨hpos, hlen⟩, hs, le_of_not_gt hprev⟩)

lemma carrier_witness8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    ∃ k i, k ∈ hot8 A m ∧ i ∈ Icc 1 (Rounded8.effectiveList (small A m) m k).length ∧
      (1 < Rounded8.partialMass (small A m) m k i ∧
        Rounded8.partialMass (small A m) m k (i - 1) ≤ 1) ∧
      P = Rounded8.prefixProd (small A m) m k i := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hP
  exact ⟨k, carrierLength8 A m k, hk, (carrier_index8 A m k hk).1, (carrier_index8 A m k hk).2, rfl⟩

lemma prefix_last8 (A : AtomSystem) (m k i : ℕ)
    (hi : i < (Rounded8.effectiveList (small A m) m k).length) :
    lastLevel8 A m (Rounded8.prefixProd (small A m) m k (i + 1)) =
      (Rounded8.effectiveList (small A m) m k)[i] := by
  rw [lastLevel8, Rounded8.effectiveList_prefix, Rounded8.prefix_succ (small A m) m k i hi]
  simp

lemma carrier_data8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    lastLevel8 A m P ∈ Rounded8.effective (small A m) m P ∧
    P = ∏ b ∈ Rounded8.effective (small A m) m P, Rounded8.modulus b ∧
    (∑ b ∈ (Rounded8.effective (small A m) m P).erase (lastLevel8 A m P),
      (Rounded8.levelValue (small A m) b : ℝ)) ≤ 1 ∧
    ∀ b ∈ Rounded8.effective (small A m) m P,
      Rounded8.levelHeight (small A m) b ≤ Rounded8.levelHeight (small A m) (lastLevel8 A m P) := by
  classical
  obtain ⟨k, i, hk, hi, hw, rfl⟩ := carrier_witness8 A m P hP
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (mem_Icc.mp hi).1; omega : i ≠ 0)
  have hil : i < (Rounded8.effectiveList (small A m) m k).length := by have := (mem_Icc.mp hi).2; omega
  let a := (Rounded8.effectiveList (small A m) m k)[i]
  let l := Rounded8.prefixLevels (small A m) m k i
  have hpre : Rounded8.prefixLevels (small A m) m k (i + 1) = l ++ [a] :=
    Rounded8.prefix_succ (small A m) m k i hil
  have hlast : lastLevel8 A m (Rounded8.prefixProd (small A m) m k (i + 1)) = a :=
    prefix_last8 A m k i hil
  have heff : Rounded8.effective (small A m) m (Rounded8.prefixProd (small A m) m k (i + 1)) =
      (l ++ [a]).toFinset := by
    have hh := congrArg List.toFinset (Rounded8.effectiveList_prefix (small A m) m k (i + 1))
    rw [Rounded8.effectiveList, Rounded8.orderedLevels_toFinset, hpre] at hh
    exact hh
  have hnot : a ∉ l.toFinset := by
    have hnd : (l ++ [a]).Nodup := hpre ▸ Rounded8.prefix_nodup (small A m) m k (i + 1)
    intro ha
    exact (List.pairwise_append.mp hnd).2.2 a (List.mem_toFinset.mp ha) a (by simp) rfl
  have hset : Rounded8.effective (small A m) m (Rounded8.prefixProd (small A m) m k (i + 1)) =
      insert a l.toFinset := by
    rw [heff]; ext b; simp [or_comm]
  have hord : (l ++ [a]).Pairwise (fun b c =>
      Rounded8.orderKey (small A m) b ≤ Rounded8.orderKey (small A m) c) := by
    rw [← hpre, ← List.pairwise_map, Rounded8.prefixLevels, Rounded8.effectiveList,
      List.map_take, Rounded8.map_orderedLevels]
    convert (((Rounded8.effective (small A m) m k).image
      (Rounded8.orderKey (small A m))).pairwise_sort (· ≤ ·)).take (i := i + 1) using 1
    congr 2
  rw [hlast]
  refine ⟨by rw [hset]; exact mem_insert_self _ _, ?_, ?_, ?_⟩
  · have hh := List.prod_toFinset Rounded8.modulus (Rounded8.prefix_nodup (small A m) m k (i + 1))
    have heff' : Rounded8.effective (small A m) m (Rounded8.prefixProd (small A m) m k (i + 1)) =
        (Rounded8.prefixLevels (small A m) m k (i + 1)).toFinset := by rw [heff, hpre]
    rw [← heff'] at hh
    exact hh.symm
  · rw [hset, erase_insert hnot]
    have hh := List.sum_toFinset (fun b => (Rounded8.levelValue (small A m) b : ℝ))
      (Rounded8.prefix_nodup (small A m) m k i)
    exact hh.trans_le hw.2
  · intro b hb
    have hkey : Rounded8.orderKey (small A m) b ≤ Rounded8.orderKey (small A m) a := by
      rw [hset] at hb
      rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact (List.pairwise_append.mp hord).2.2 b (List.mem_toFinset.mp hb) a (by simp)
    exact Prod.Lex.monotone_fst _ _ hkey

lemma levelV_antitone_lt24 {i j : ℕ} (hi : i < 24) (hj : j < 24) (hij : i ≤ j) :
    levelV j ≤ levelV i := by
  have h1 : (level8 j : ℝ) ≤ level8 i := by exact_mod_cast Rounded8.level8_antitone hij
  rw [(Rounded8.levelV_spec j hj).2, (Rounded8.levelV_spec i hi).2] at h1
  have h2 : (levelV j : ℝ) ≤ (levelV i : ℝ) := by linarith
  exact_mod_cast h2

/-- Eight-mantissa prefix budget: `∑ η ≤ 480/720 = 2/3` (via `Knapsack.retention_knapsack` for `< 24`
and linear bound `(16/27)(1 + 1/8) = 2/3` for `≥ 24`). -/
lemma prefix_eta8_budget {ι : Type*} [DecidableEq ι] (s : Finset ι) (idx : ι → ℕ)
    (a : ι) (ha : a ∈ s)
    (hprev : (∑ b ∈ s.erase a, (level8 (idx b) : ℝ)) ≤ 1)
    (horder : ∀ b ∈ s, idx b ≤ idx a) :
    (∑ b ∈ s, eta8 (idx b)) ≤ 2 / 3 := by
  classical
  by_cases h24 : 24 ≤ idx a
  · have ha_le : (level8 (idx a) : ℝ) ≤ 1 / 8 := Rounded8.level8_le_eighth_of_ge24 h24
    have hsum_lvl : (∑ b ∈ s, (level8 (idx b) : ℝ)) ≤ 9 / 8 := by
      rw [← sum_erase_add s (fun b => (level8 (idx b) : ℝ)) ha]
      linarith
    calc
      (∑ b ∈ s, eta8 (idx b)) ≤ ∑ b ∈ s, 16 * (level8 (idx b) : ℝ) / 27 :=
        sum_le_sum (fun b _ => Rounded8.eta8_le_linear (idx b))
      _ = 16 / 27 * ∑ b ∈ s, (level8 (idx b) : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro b _; ring
      _ ≤ 16 / 27 * (9 / 8) := mul_le_mul_of_nonneg_left hsum_lvl (by norm_num)
      _ = 2 / 3 := by norm_num
  · have hlt24 : idx a < 24 := by omega
    have hb24 : ∀ b ∈ s, idx b < 24 := fun b hb => lt_of_le_of_lt (horder b hb) hlt24
    let v0 := levelV (idx a)
    have hv0 : v0 ∈ Erdos708H883.Knapsack.levels := (Rounded8.levelV_spec (idx a) hlt24).1
    let l : List ℕ := (s.erase a).toList.map (fun b => levelV (idx b))
    have hl : ∀ u ∈ l, u ∈ Erdos708H883.Knapsack.levels ∧ v0 ≤ u := by
      intro u hu
      rw [List.mem_map] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      have hbs : b ∈ s := (mem_erase.mp (mem_toList.mp hb)).2
      exact ⟨(Rounded8.levelV_spec (idx b) (hb24 b hbs)).1,
        levelV_antitone_lt24 (hb24 b hbs) hlt24 (horder b hbs)⟩
    have hl_sum : l.sum ≤ 64 := by
      have heq : (l.sum : ℝ) = ∑ b ∈ s.erase a, (levelV (idx b) : ℝ) := by
        dsimp [l]
        rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList (s.erase a))]
        simp [Function.comp_def]
      have heq2 : (∑ b ∈ s.erase a, (levelV (idx b) : ℝ)) =
          64 * ∑ b ∈ s.erase a, (level8 (idx b) : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro b hb
        have hbi := hb24 b (mem_erase.mp hb).2
        rw [(Rounded8.levelV_spec (idx b) hbi).2]
        ring
      have hr : (l.sum : ℝ) ≤ 64 := by linarith
      exact_mod_cast hr
    have hkn := Erdos708H883.Knapsack.retention_knapsack v0 hv0 l hl hl_sum
    have heta_eq : (∑ b ∈ s, eta8 (idx b)) =
        (((l.map Erdos708H883.Knapsack.E).sum + Erdos708H883.Knapsack.E v0 : ℕ) : ℝ) / 720 := by
      rw [← sum_erase_add s (fun b => eta8 (idx b)) ha]
      have hterm : eta8 (idx a) = (Erdos708H883.Knapsack.E v0 : ℝ) / 720 := by
        simp [eta8, hlt24, v0]
      have hrest : (∑ b ∈ s.erase a, eta8 (idx b)) =
          ((l.map Erdos708H883.Knapsack.E).sum : ℝ) / 720 := by
        dsimp [l]
        rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList (s.erase a)),
          Finset.toList_toFinset]
        simp only [Function.comp_def, Nat.cast_sum, sum_div]
        apply sum_congr rfl
        intro b hb
        simp [eta8, hb24 b (mem_erase.mp hb).2]
      rw [hterm, hrest, Nat.cast_add, add_div]
    rw [heta_eq]
    have hknR : (((l.map Erdos708H883.Knapsack.E).sum + Erdos708H883.Knapsack.E v0 : ℕ) : ℝ) ≤ 480 := by
      exact_mod_cast hkn
    linarith

lemma carrier_pos8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) : 0 < P := by
  rw [(carrier_data8 A m P hP).2.1]
  exact prod_pos (fun a ha => Rounded8.retained_modulus_pos (small A m) m (mem_filter.mp ha).1)

lemma theta8_pos (A : AtomSystem) (m P : ℕ) : 0 < theta8 A m P := by
  exact_mod_cast Rounded8.level8_pos (carrierHeight8 A m P)

lemma theta8_le_one (A : AtomSystem) (m P : ℕ) : theta8 A m P ≤ 1 := by
  exact_mod_cast Rounded8.level8_le_one (carrierHeight8 A m P)

lemma carrier_mu_gt_one8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) : 1 < mu8 A m P := by
  obtain ⟨k, i, hk, hi, hw, rfl⟩ := carrier_witness8 A m P hP
  unfold mu8 B8
  rw [Rounded8.B_prefix_eq_partialMass]
  exact hw.1

lemma carrier_mu_upper8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    mu8 A m P ≤ 1 + theta8 A m P := by
  have hd := carrier_data8 A m P hP
  change Rounded8.B (small A m) m P ≤ _
  rw [Rounded8.B_eq_effective_sum, ← sum_erase_add _ _ hd.1]
  change _ + theta8 A m P ≤ _
  linarith [hd.2.2.1]

lemma carrier_log_bound8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    Real.log (P : ℝ) ≤ (2 / 3) * Real.log (m : ℝ) := by
  obtain ⟨ha, hfactor, hprev, horder⟩ := carrier_data8 A m P hP
  have hbudget := prefix_eta8_budget (Rounded8.effective (small A m) m P)
    (Rounded8.levelHeight (small A m)) (lastLevel8 A m P) ha hprev horder
  have he : Real.log (P : ℝ) = ∑ a ∈ Rounded8.effective (small A m) m P,
      Real.log (Rounded8.modulus a : ℝ) := by
    conv_lhs => rw [hfactor, Nat.cast_prod]
    exact Real.log_prod (fun a ha => by
      exact_mod_cast (Rounded8.retained_modulus_pos (small A m) m (mem_filter.mp ha).1).ne')
  rw [he]
  calc
    _ ≤ ∑ a ∈ Rounded8.effective (small A m) m P,
        eta8 (Rounded8.levelHeight (small A m) a) * Real.log (m : ℝ) :=
      sum_le_sum (fun a ha => Rounded8.retained_log_bound (small A m) m (mem_filter.mp ha).1)
    _ = (∑ a ∈ Rounded8.effective (small A m) m P,
        eta8 (Rounded8.levelHeight (small A m) a)) * Real.log (m : ℝ) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.log_natCast_nonneg m)

lemma carrier_cube8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) : P ^ 3 ≤ m ^ 2 := by
  have hpR : (0 : ℝ) < P := by exact_mod_cast carrier_pos8 A m P hP
  have hm : 2 ≤ m := Rounded8.retained_m_ge_two (small A m) m
    (mem_filter.mp (carrier_data8 A m P hP).1).1
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh := carrier_log_bound8 A m P hP
  have he : Real.log ((P : ℝ) ^ 3) ≤ Real.log ((m : ℝ) ^ 2) := by
    rw [Real.log_pow, Real.log_pow]; norm_num; linarith
  exact_mod_cast (Real.log_le_log_iff (pow_pos hpR 3) (pow_pos hmR 2)).mp he

lemma negative_modulus_le8 (A : AtomSystem) (m : ℕ)
    (P : ℕ) (hP : P ∈ carriers8 A m) (a : ℕ × ℕ) (ha : a ∈ Rounded8.retained (small A m) m) :
    P * Rounded8.modulus a ≤ m := by
  have hp := carrier_cube8 A m P hP
  have hq := Rounded8.retained_cube_le (small A m) m a ha
  have hc : (P * Rounded8.modulus a) ^ 3 ≤ m ^ 3 := by
    calc
      _ = P ^ 3 * Rounded8.modulus a ^ 3 := mul_pow _ _ _
      _ ≤ m ^ 2 * m := Nat.mul_le_mul hp hq
      _ = _ := by ring
  by_contra hh
  have hlt : m ^ 3 < (P * Rounded8.modulus a) ^ 3 := pow_lt_pow_left₀ (by omega) (by omega) (by omega)
  omega

end
end Erdos708H883Split
