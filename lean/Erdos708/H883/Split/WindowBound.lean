import Erdos708.H883.Split.Carriers
import Erdos708.H97.Proofs.Certificate

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

private lemma primes_in_block6 (a : ℕ) (ha : 5 ≤ a) :
    ((Icc a (a + 5)).filter Nat.Prime).card ≤ 2 := by
  let s := (Icc a (a + 5)).filter Nat.Prime
  let f : ℕ → ℕ := fun p => if p % 6 = 1 then 0 else 1
  have hmaps : ∀ p ∈ s, f p ∈ ({0, 1} : Finset ℕ) := by
    intro p _
    dsimp [f]
    split_ifs <;> simp
  have hmod : ∀ p ∈ s, p % 6 = 1 ∨ p % 6 = 5 := by
    intro p hp
    have hpa := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hpr := (mem_filter.mp hp).2
    have hm : p % 6 < 6 := Nat.mod_lt p (by omega)
    rcases Nat.lt_or_ge (p % 6) 6 with hlt | hge
    · by_contra hno
      have hne1 : p % 6 ≠ 1 := fun h => hno (Or.inl h)
      have hne5 : p % 6 ≠ 5 := fun h => hno (Or.inr h)
      have h23 : p % 6 = 0 ∨ p % 6 = 2 ∨ p % 6 = 4 ∨ p % 6 = 3 := by omega
      rcases h23 with h0 | h2 | h4 | h3
      · exact Nat.Prime.not_dvd_one (by omega) <| by
          have : 2 ∣ p := by omega
          have := (Nat.dvd_prime hpr).mp this
          omega
      · have : 2 ∣ p := by omega
        have := (Nat.dvd_prime hpr).mp this
        omega
      · have : 2 ∣ p := by omega
        have := (Nat.dvd_prime hpr).mp this
        omega
      · have : 3 ∣ p := by omega
        have := (Nat.dvd_prime hpr).mp this
        omega
    · omega
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro p hp q hq he
    have hpI := mem_Icc.mp (mem_filter.mp hp).1
    have hqI := mem_Icc.mp (mem_filter.mp hq).1
    rcases hmod p hp with hp1 | hp5 <;> rcases hmod q hq with hq1 | hq5
    · omega
    · simp only [f, hp1, hq5, ↓reduceIte, show 5 ≠ 1 by omega] at he
      omega
    · simp only [f, hp5, hq1, ↓reduceIte, show 5 ≠ 1 by omega] at he
      omega
    · omega
  exact (card_le_card_of_injOn f hmaps hinj).trans (by decide)

private lemma primeCounting_35_to_40 :
    ∀ ν ∈ Icc 35 40, ((Icc 1 ν).filter Nat.Prime).card ≤ ν / 3 := by
  decide

lemma primeCounting_le_div_three (ν : ℕ) (hν : 35 ≤ ν) :
    ((Icc 1 ν).filter Nat.Prime).card ≤ ν / 3 := by
  induction ν using Nat.strong_induction_on with
  | h ν ih =>
    by_cases h40 : ν ≤ 40
    · exact primeCounting_35_to_40 ν (mem_Icc.mpr ⟨hν, h40⟩)
    · have hge : 35 ≤ ν - 6 := by omega
      have hlt : ν - 6 < ν := by omega
      have hih := ih (ν - 6) hlt hge
      have hblock := primes_in_block6 (ν - 5) (by omega)
      have hunion : (Icc 1 ν).filter Nat.Prime ⊆
          (Icc 1 (ν - 6)).filter Nat.Prime ∪ (Icc (ν - 5) ((ν - 5) + 5)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
        rw [mem_union, mem_filter, mem_filter]
        have hpI' := mem_Icc.mp hpI
        by_cases hle : p ≤ ν - 6
        · exact Or.inl ⟨mem_Icc.mpr ⟨hpI'.1, hle⟩, hpr⟩
        · exact Or.inr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpr⟩
      have hle := (card_le_card hunion).trans (card_union_le _ _)
      omega

private lemma scale_gap_small_nat :
    ∀ h < 49, 123000 * scaleL8 h + 40960 * scaleJ8 h <
      3072 * scaleL8 h * K40 (scaleJ8 h) (scaleL8 h) := by
  decide

lemma scale_gap_pos (h : ℕ) :
    0 < KScale (scaleJ8 h) (scaleL8 h) - Hstar - (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) := by
  have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast Rounded8.scaleL8_pos h
  have hnat : 123000 * scaleL8 h + 40960 * scaleJ8 h <
      3072 * scaleL8 h * K40 (scaleJ8 h) (scaleL8 h) := by
    by_cases hh : h < 49
    · exact scale_gap_small_nat h hh
    · have hj : scaleJ8 h ≤ 15 := by unfold scaleJ8; split_ifs <;> omega
      have hLge : 1024 ≤ scaleL8 h := by
        unfold scaleL8
        rw [if_neg (by omega)]
        have hexp : 10 ≤ (h - 1) / 8 + 4 := by omega
        calc (1024 : ℕ) = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ ((h - 1) / 8 + 4) := Nat.pow_le_pow_right (by omega) hexp
      have hk : K40 (scaleJ8 h) (scaleL8 h) = 41 := by
        unfold K40
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hk]
      nlinarith
  have hr : 123000 * (scaleL8 h : ℝ) + 40960 * (scaleJ8 h : ℝ) <
      3072 * (scaleL8 h : ℝ) * (K40 (scaleJ8 h) (scaleL8 h) : ℝ) := by
    exact_mod_cast hnat
  unfold KScale Hstar
  have hd : 0 < 122880 * (scaleL8 h : ℝ) := by positivity
  have heq : (K40 (scaleJ8 h) (scaleL8 h) : ℝ) / 40 - 1025 / 1024 -
      (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) =
      (3072 * (scaleL8 h : ℝ) * (K40 (scaleJ8 h) (scaleL8 h) : ℝ) -
        (123000 * (scaleL8 h : ℝ) + 40960 * (scaleJ8 h : ℝ))) / (122880 * (scaleL8 h : ℝ)) := by
    field_simp
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hr) hd

lemma lamScale_pos (h : ℕ) : 0 < lamScale (scaleJ8 h) (scaleL8 h) := by
  unfold lamScale
  have hK : 0 < KScale (scaleJ8 h) (scaleL8 h) := by
    have := scale_gap_pos h
    have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast Rounded8.scaleL8_pos h
    have hH : 0 < Hstar := by norm_num [Hstar]
    have hj : (0 : ℝ) ≤ scaleJ8 h := Nat.cast_nonneg _
    linarith [div_nonneg hj hL.le]
  have hr : 0 < rho := by norm_num [rho]
  exact div_pos (mul_pos hr hK) (scale_gap_pos h)

lemma lamScale_identity (h : ℕ) :
    lamScale (scaleJ8 h) (scaleL8 h) *
      (1 - (Hstar + (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h)) / KScale (scaleJ8 h) (scaleL8 h)) = rho := by
  have hK : KScale (scaleJ8 h) (scaleL8 h) ≠ 0 := by
    have := scale_gap_pos h
    have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast Rounded8.scaleL8_pos h
    have hH : 0 < Hstar := by norm_num [Hstar]
    have hj : (0 : ℝ) ≤ scaleJ8 h := Nat.cast_nonneg _
    linarith [div_nonneg hj hL.le]
  have hg : KScale (scaleJ8 h) (scaleL8 h) - Hstar - (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≠ 0 :=
    (scale_gap_pos h).ne'
  have hid1 : 1 - (Hstar + (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h)) / KScale (scaleJ8 h) (scaleL8 h) =
      (KScale (scaleJ8 h) (scaleL8 h) - Hstar - (1 / 3 : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h)) /
        KScale (scaleJ8 h) (scaleL8 h) := by
    rw [← div_self hK, ← sub_div]
    ring
  unfold lamScale
  rw [hid1, div_mul_div_cancel₀ hg, mul_div_cancel_right₀ rho hK]

lemma outside_coprime8 (A : AtomSystem) (m P : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ Rounded8.retained (small A m) m) (hpa : ¬ a.1 ∣ P) :
    Nat.Coprime P (Rounded8.modulus a) :=
  ((Rounded8.carrier_retained_prime (small A m) m ha).1.coprime_iff_not_dvd.mpr hpa).symm.pow_right _

lemma windowCount_factor (x m P q : ℕ) (hP : 0 < P) :
    Erdos708H97.Proofs.windowCount x m (P * q) =
      Erdos708H97.Proofs.windowCount (x / P) (Erdos708H97.Proofs.windowCount x m P) q := by
  unfold Erdos708H97.Proofs.windowCount
  have hadd := Erdos708H97.Proofs.windowCount_add x m P
  change x / P + #((Icc (x + 1) (x + m)).filter (fun n => P ∣ n)) = (x + m) / P at hadd
  refine Finset.card_bij (fun n _ => n / P) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hnd⟩ := mem_filter.mp hn
    have hnI' := mem_Icc.mp hnI
    have hPn : P ∣ n := (dvd_mul_right P q).trans hnd
    have hne : P * (n / P) = n := Nat.mul_div_cancel' hPn
    have hlo : x / P + 1 ≤ n / P := by
      have : x < P * (n / P) := by omega
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; exact this))
    have hhi : n / P ≤ x / P + #((Icc (x + 1) (x + m)).filter (fun n => P ∣ n)) := by
      rw [hadd]
      exact (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm, hne]; exact hnI'.2)
    have hqd : q ∣ n / P := by
      rw [← Nat.mul_dvd_mul_iff_left hP, hne]
      exact hnd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hqd⟩
  · intro a ha b hb he
    have haP : P ∣ a := (dvd_mul_right P q).trans (mem_filter.mp ha).2
    have hbP : P ∣ b := (dvd_mul_right P q).trans (mem_filter.mp hb).2
    rw [← Nat.mul_div_cancel' haP, ← Nat.mul_div_cancel' hbP, he]
  · intro u hu
    obtain ⟨huI, huq⟩ := mem_filter.mp hu
    have huI' := mem_Icc.mp huI
    have hlo : x + 1 ≤ P * u := by
      have hdiv : x / P < u := by omega
      have hx : x < u * P := (Nat.div_lt_iff_lt_mul hP).mp hdiv
      rw [mul_comm] at hx
      omega
    have hhi : P * u ≤ x + m := by
      rw [hadd] at huI'
      have hle : u * P ≤ x + m := (Nat.le_div_iff_mul_le hP).mp huI'.2
      rw [mul_comm] at hle
      exact hle
    refine ⟨P * u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, mul_dvd_mul_left P huq⟩, ?_⟩
    exact Nat.mul_div_cancel_left u hP

lemma U8_eq_delta_sum (A : AtomSystem) (m P n : ℕ) :
    U8 A m P n = ∑ a ∈ (Rounded8.retained (small A m) m).filter
        (fun a => ¬ a.1 ∣ P ∧ Rounded8.modulus a ∣ n),
      delta8 A m (theta8 A m P) a := by
  classical
  calc
    _ = ∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P),
        ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => a.1 = p ∧ Rounded8.modulus a ∣ n),
          delta8 A m (theta8 A m P) a := by
      apply sum_congr rfl
      intro p _
      exact (Rounded8.capIncrement_telescope (small A m) m p n _ (theta8_pos A m P).le).symm
    _ = _ := by
      have hmap : ∀ a ∈ (Rounded8.retained (small A m) m).filter
          (fun a => ¬ a.1 ∣ P ∧ Rounded8.modulus a ∣ n),
          a.1 ∈ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P) := by
        intro a ha
        exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst
          (Rounded8.rounding_retained_mem_atoms (small A m) m (mem_filter.mp ha).1),
          (mem_filter.mp ha).2.1⟩
      rw [← sum_fiberwise_of_maps_to hmap (delta8 A m (theta8 A m P))]
      apply sum_congr rfl
      intro p hp
      have hpP := (mem_filter.mp hp).2
      apply sum_congr
      · ext a
        simp only [mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2 ▸ hpP, h3⟩, h2⟩,
               fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
      · intro _ _; rfl

lemma indicator_U8 (A : AtomSystem) (m P n : ℕ) :
    (if P ∣ n then U8 A m P n else 0) =
      ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
        if P * Rounded8.modulus a ∣ n then delta8 A m (theta8 A m P) a else 0 := by
  classical
  by_cases hPn : P ∣ n
  · rw [if_pos hPn, U8_eq_delta_sum, sum_filter, sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases hp : a.1 ∣ P
    · simp [hp]
    · have he : P * Rounded8.modulus a ∣ n ↔ Rounded8.modulus a ∣ n :=
        ⟨fun hh => (dvd_mul_left (Rounded8.modulus a) P).trans hh,
          fun hh => (outside_coprime8 A m P ha hp).mul_dvd_of_dvd_of_dvd hPn hh⟩
      simp [hp, he]
  · rw [if_neg hPn]
    symm
    apply sum_eq_zero
    intro a _
    exact if_neg (fun hh => hPn ((dvd_mul_right P (Rounded8.modulus a)).trans hh))

lemma delta8_mean_le (A : AtomSystem) (m P : ℕ) :
    (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
      delta8 A m (theta8 A m P) a / (Rounded8.modulus a : ℝ)) ≤ HB8 A m := by
  calc
    _ ≤ ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
        Rounded8.increment (small A m) m a / (Rounded8.modulus a : ℝ) := by
      apply sum_le_sum
      intro a ha
      exact div_le_div_of_nonneg_right
        (Rounded8.capIncrement_bounds (small A m) m _ a (mem_filter.mp ha).1).2
        (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ =>
      div_nonneg (Rounded8.increment_nonneg (small A m) m ha) (Nat.cast_nonneg _))

lemma delta8_sum_primes_le (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
      delta8 A m (theta8 A m P) a) ≤ ((nu m P : ℝ) / 3) * theta8 A m P := by
  classical
  let s := (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P)
  let ps := (Icc 1 (nu m P)).filter Nat.Prime
  have hmaps : ∀ a ∈ s, a.1 ∈ ps := by
    intro a ha
    have har := (mem_filter.mp ha).1
    have hpr := Rounded8.carrier_retained_prime (small A m) m har
    have hmod_le := negative_modulus_le8 A m P hP a har
    have hp_dvd : a.1 ∣ Rounded8.modulus a := dvd_pow_self a.1 (by omega : a.2 ≠ 0)
    have hpos : 0 < Rounded8.modulus a := Rounded8.retained_modulus_pos (small A m) m har
    have hle_mod : a.1 ≤ Rounded8.modulus a := Nat.le_of_dvd hpos hp_dvd
    have hle_nu : Rounded8.modulus a ≤ nu m P :=
      (Nat.le_div_iff_mul_le (carrier_pos8 A m P hP)).mpr (by rw [mul_comm]; exact hmod_le)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.1.one_le, hle_mod.trans hle_nu⟩, hpr.1⟩
  calc
    _ = ∑ p ∈ ps, ∑ a ∈ s.filter (fun a => a.1 = p), delta8 A m (theta8 A m P) a :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ p ∈ ps, theta8 A m P := by
      apply sum_le_sum
      intro p _
      calc
        _ ≤ ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => a.1 = p ∧ Rounded8.modulus a ∣ 0),
            delta8 A m (theta8 A m P) a := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            obtain ⟨has, hap⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨(mem_filter.mp has).1, hap, dvd_zero _⟩
          · intro a ha _
            exact (Rounded8.capIncrement_bounds (small A m) m _ a (mem_filter.mp ha).1).1
        _ = min (bp8 A m p 0) (theta8 A m P) :=
          Rounded8.capIncrement_telescope (small A m) m p 0 (theta8 A m P) (theta8_pos A m P).le
        _ ≤ theta8 A m P := min_le_right _ _
    _ = (ps.card : ℝ) * theta8 A m P := by simp
    _ ≤ ((nu m P : ℝ) / 3) * theta8 A m P := by
      have hpc := primeCounting_le_div_three (nu m P) (by have := carrier_nu_ge_210_8 A m P hP; omega)
      have hcR : (ps.card : ℝ) ≤ (nu m P / 3 : ℕ) := by exact_mod_cast hpc
      have hdR : ((nu m P / 3 : ℕ) : ℝ) ≤ (nu m P : ℝ) / 3 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast Nat.div_mul_le_self (nu m P) 3)
      exact mul_le_mul_of_nonneg_right (hcR.trans hdR) (theta8_pos A m P).le

lemma carrier_window_lower8 (A : AtomSystem) (m x P : ℕ) (hH : H A m < Hstar)
    (hP : P ∈ carriers8 A m) :
    rho * M8 A m P ≤
      ∑ n ∈ Icc (x + 1) (x + m),
        if P ∣ n then
          let h := carrierHeight8 A m P
          let j := scaleJ8 h
          let L := scaleL8 h
          lamScale j L * coeff8 A m P * (1 - U8 A m P n / KScale j L)
        else 0 := by
  let h := carrierHeight8 A m P
  let j := scaleJ8 h
  let L := scaleL8 h
  let lam := lamScale j L
  let K := KScale j L
  let cP := Erdos708H97.Proofs.windowCount x m P
  have hPpos : 0 < P := carrier_pos8 A m P hP
  have hlam : 0 ≤ lam := (lamScale_pos h).le
  have hcoeff : 0 ≤ coeff8 A m P := coeff8_nonneg A m P
  have hK : 0 < K := by
    have := scale_gap_pos h
    have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast Rounded8.scaleL8_pos h
    linarith [show 0 < Hstar by norm_num [Hstar], show (0 : ℝ) ≤ scaleJ8 h from Nat.cast_nonneg _,
      div_nonneg (Nat.cast_nonneg (scaleJ8 h)) hL.le]
  have hsum_eq :
      (∑ n ∈ Icc (x + 1) (x + m),
        if P ∣ n then lam * coeff8 A m P * (1 - U8 A m P n / K) else 0) =
      lam * coeff8 A m P * (cP : ℝ) -
        (lam / K) * coeff8 A m P *
          ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
            delta8 A m (theta8 A m P) a * (Erdos708H97.Proofs.windowCount x m (P * Rounded8.modulus a) : ℝ) := by
    have heach (n : ℕ) :
        (if P ∣ n then lam * coeff8 A m P * (1 - U8 A m P n / K) else 0) =
        (if P ∣ n then lam * coeff8 A m P else 0) -
          (lam / K) * coeff8 A m P *
            ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
              if P * Rounded8.modulus a ∣ n then delta8 A m (theta8 A m P) a else 0 := by
      rw [← indicator_U8 A m P n]
      split_ifs <;> ring
    simp_rw [heach, sum_sub_distrib, ← mul_sum, sum_comm (s := Icc (x + 1) (x + m))]
    congr 1
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    · congr 1
      apply sum_congr rfl
      intro a _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hneg :
      (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
        delta8 A m (theta8 A m P) a * (Erdos708H97.Proofs.windowCount x m (P * Rounded8.modulus a) : ℝ)) ≤
      (cP : ℝ) * (Hstar + (1 / 3 : ℝ) * ((j : ℝ) / L)) := by
    have hstep (a : ℕ × ℕ) (ha : a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P)) :
        delta8 A m (theta8 A m P) a * (Erdos708H97.Proofs.windowCount x m (P * Rounded8.modulus a) : ℝ) ≤
        (cP : ℝ) * (delta8 A m (theta8 A m P) a / (Rounded8.modulus a : ℝ)) +
          delta8 A m (theta8 A m P) a := by
      have har := (mem_filter.mp ha).1
      have hqpos : 0 < Rounded8.modulus a := Rounded8.retained_modulus_pos (small A m) m har
      have hd0 : 0 ≤ delta8 A m (theta8 A m P) a :=
        (Rounded8.capIncrement_bounds (small A m) m _ a har).1
      have hwc : (Erdos708H97.Proofs.windowCount x m (P * Rounded8.modulus a) : ℝ) ≤
          (cP : ℝ) / (Rounded8.modulus a : ℝ) + 1 := by
        rw [windowCount_factor x m P (Rounded8.modulus a) hPpos]
        exact Erdos708H97.Proofs.windowCount_upper (x / P) cP (Rounded8.modulus a) hqpos
      calc
        _ ≤ delta8 A m (theta8 A m P) a * ((cP : ℝ) / (Rounded8.modulus a : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hwc hd0
        _ = _ := by ring
    calc
      _ ≤ ∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
          ((cP : ℝ) * (delta8 A m (theta8 A m P) a / (Rounded8.modulus a : ℝ)) +
            delta8 A m (theta8 A m P) a) := sum_le_sum hstep
      _ = (cP : ℝ) * (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
            delta8 A m (theta8 A m P) a / (Rounded8.modulus a : ℝ)) +
          (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
            delta8 A m (theta8 A m P) a) := by
        rw [sum_add_distrib, ← mul_sum]
      _ ≤ (cP : ℝ) * Hstar + ((nu m P : ℝ) / 3) * theta8 A m P := by
        have h1 : (∑ a ∈ (Rounded8.retained (small A m) m).filter (fun a => ¬ a.1 ∣ P),
            delta8 A m (theta8 A m P) a / (Rounded8.modulus a : ℝ)) ≤ Hstar :=
          (delta8_mean_le A m P).trans ((Rounded8.HB_le_mean (small A m) m).trans hH.le)
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (delta8_sum_primes_le A m P hP)
      _ ≤ (cP : ℝ) * Hstar + (cP : ℝ) * ((1 / 3 : ℝ) * ((j : ℝ) / L)) := by
        have hnu_le : (nu m P : ℝ) ≤ cP := by
          exact_mod_cast Erdos708H97.Proofs.windowCount_lower x m P
        have hth : theta8 A m P = (j : ℝ) / L := Rounded8.level8_eq_scale h
        rw [hth]
        have hjL : (0 : ℝ) ≤ (j : ℝ) / L := by positivity
        nlinarith
      _ = _ := by ring
  have hmain : rho * (coeff8 A m P * (cP : ℝ)) ≤
      ∑ n ∈ Icc (x + 1) (x + m),
        if P ∣ n then lam * coeff8 A m P * (1 - U8 A m P n / K) else 0 := by
    rw [hsum_eq]
    have hcoeff_nonneg : 0 ≤ (lam / K) * coeff8 A m P := by positivity
    have hsub := mul_le_mul_of_nonneg_left hneg hcoeff_nonneg
    have hid := lamScale_identity h
    calc
      rho * (coeff8 A m P * (cP : ℝ)) =
          lam * (1 - (Hstar + (1 / 3 : ℝ) * ((j : ℝ) / L)) / K) * (coeff8 A m P * (cP : ℝ)) := by
        rw [hid]
      _ = lam * coeff8 A m P * (cP : ℝ) -
          (lam / K) * coeff8 A m P * ((cP : ℝ) * (Hstar + (1 / 3 : ℝ) * ((j : ℝ) / L))) := by
        ring
      _ ≤ _ := sub_le_sub_left hsub _
  have hnu_cP : M8 A m P ≤ coeff8 A m P * (cP : ℝ) := by
    have hnu_pos : (0 : ℝ) < nu m P := by exact_mod_cast carrier_nu_pos8 A m P hP
    have hnu_le : (nu m P : ℝ) ≤ cP := by exact_mod_cast Erdos708H97.Proofs.windowCount_lower x m P
    calc M8 A m P = coeff8 A m P * (nu m P : ℝ) := by unfold coeff8; field_simp
      _ ≤ coeff8 A m P * (cP : ℝ) := mul_le_mul_of_nonneg_left hnu_le hcoeff
  exact (mul_le_mul_of_nonneg_left hnu_cP (by norm_num [rho])).trans hmain

lemma window_value8 (A : AtomSystem) (m x : ℕ) (hH : H A m < Hstar) :
    rho * LB8 A m ≤ ∑ n ∈ Icc (x + 1) (x + m), F8 A m n := by
  calc
    rho * LB8 A m = rho * ∑ P ∈ carriers8 A m, M8 A m P := by rw [total_carried_mass8]
    _ = ∑ P ∈ carriers8 A m, rho * M8 A m P := mul_sum ..
    _ ≤ ∑ P ∈ carriers8 A m, ∑ n ∈ Icc (x + 1) (x + m),
        if P ∣ n then
          let h := carrierHeight8 A m P
          let j := scaleJ8 h
          let L := scaleL8 h
          lamScale j L * coeff8 A m P * (1 - U8 A m P n / KScale j L)
        else 0 := sum_le_sum (fun P hP => carrier_window_lower8 A m x P hH hP)
    _ = ∑ n ∈ Icc (x + 1) (x + m), F8 A m n := by rw [sum_comm]; rfl

end
end Erdos708H883Split
