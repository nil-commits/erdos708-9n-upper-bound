import Erdos708.H883.Split.Levels
import Erdos708.H97.Proofs.MomentBasics
import Erdos708.H97.Proofs.RoundedBasics

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split.Rounded8
noncomputable section
attribute [local instance] Classical.propDecidable

lemma rounding_retained_mem_atoms (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : a ∈ A.atoms :=
  (mem_filter.mp (mem_filter.mp ha).1).1

lemma retained_cumulative_pos (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : 0 < cumulative A a.1 a.2 :=
  (mem_filter.mp (mem_filter.mp ha).1).2.1

lemma cumulative_nonneg (A : AtomSystem) (p j : ℕ) : 0 ≤ cumulative A p j :=
  sum_nonneg (fun a ha => A.weight_nonneg a (mem_filter.mp ha).1)

lemma cumulative_le_one (A : AtomSystem) (p j : ℕ) : cumulative A p j ≤ 1 := by
  apply le_trans _ (A.perPrime_le_one p)
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  · intro a ha _
    exact A.weight_nonneg a (mem_filter.mp ha).1

lemma cumulative_mono (A : AtomSystem) (p : ℕ) {i j : ℕ} (hij : i ≤ j) :
    cumulative A p i ≤ cumulative A p j := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1,
      (mem_filter.mp ha).2.2.trans hij⟩
  · intro a ha _
    exact A.weight_nonneg a (mem_filter.mp ha).1

lemma retained_value_le_cumulative (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : (levelValue A a : ℝ) ≤ cumulative A a.1 a.2 := by
  simpa [levelValue, levelHeight] using rounded_le (retained_cumulative_pos A m ha)

lemma retained_value_mono (A : AtomSystem) (m : ℕ) {a b : ℕ × ℕ}
    (ha : a ∈ retained A m) (hb : b ∈ retained A m) (hp : a.1 = b.1) (hj : a.2 ≤ b.2) :
    levelValue A a ≤ levelValue A b := by
  apply level8_antitone
  apply roundIndex_antitone (retained_cumulative_pos A m ha)
  simpa only [hp] using cumulative_mono A b.1 hj

def ap (A : AtomSystem) (p n : ℕ) : ℝ :=
  ∑ a ∈ A.atoms.filter (fun a => a.1 = p ∧ modulus a ∣ n), A.weight a

lemma ap_nonneg (A : AtomSystem) (p n : ℕ) : 0 ≤ ap A p n :=
  sum_nonneg (fun a ha => A.weight_nonneg a (mem_filter.mp ha).1)

lemma ap_le_one (A : AtomSystem) (p n : ℕ) : ap A p n ≤ 1 :=
  Erdos708H17.Proofs.component_le_one A p n

lemma bp_le_ap (A : AtomSystem) (m p n : ℕ) : bp A m p n ≤ ap A p n := by
  have hsup : bpNN A m p n ≤ ⟨ap A p n, ap_nonneg A p n⟩ := by
    apply Finset.sup_le
    intro a ha
    obtain ⟨ha, hap, han⟩ := mem_filter.mp ha
    change (levelValue A a : ℝ) ≤ ap A p n
    apply le_trans (retained_value_le_cumulative A m ha)
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      obtain ⟨hb, hbp, hbj⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨hb, hbp.trans hap, ?_⟩
      simpa only [modulus, hbp] using (Nat.pow_dvd_pow a.1 hbj).trans han
    · intro b hb _
      exact A.weight_nonneg b (mem_filter.mp hb).1
  exact_mod_cast hsup

lemma B_le_S (A : AtomSystem) (m n : ℕ) : B A m n ≤ S A n := by
  calc
    _ ≤ ∑ p ∈ primes A, ap A p n := sum_le_sum (fun p _ => bp_le_ap A m p n)
    _ = _ := by
      have hmap : ∀ a ∈ A.atoms.filter (fun a => modulus a ∣ n), a.1 ∈ primes A := by
        intro a ha
        exact mem_image_of_mem Prod.fst (mem_filter.mp ha).1
      dsimp only [ap, S]
      change _ = ∑ a ∈ A.atoms.filter (fun a => modulus a ∣ n), A.weight a
      rw [← sum_fiberwise_of_maps_to hmap A.weight]
      apply sum_congr rfl
      intro p _
      apply sum_congr
      · ext a; simp only [mem_filter]; tauto
      · intro _ _; rfl

lemma increment_nonneg (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : 0 ≤ increment A m a := by
  apply sub_nonneg.mpr
  have hh : previousValue A m a ≤ levelValue A a := by
    apply Finset.sup_le
    intro b hb
    obtain ⟨hb, hbp, hbj⟩ := mem_filter.mp hb
    exact retained_value_mono A m hb ha hbp hbj.le
  exact_mod_cast hh

lemma increments_telescope (A : AtomSystem) (m p n : ℕ) :
    (∑ a ∈ (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n), increment A m a) =
      bp A m p n := by
  classical
  let s := (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n)
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
  have hmono : ∀ a ∈ s, ∀ b ∈ s, a.2 ≤ b.2 → levelValue A a ≤ levelValue A b := by
    intro a ha b hb hab
    exact retained_value_mono A m (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
  have hprev (a : ℕ × ℕ) (ha : a ∈ s) :
      previousValue A m a = (s.filter (fun b => b.2 < a.2)).sup (levelValue A) := by
    apply congrArg (fun t : Finset (ℕ × ℕ) => t.sup (levelValue A))
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hbp, hbj⟩ := mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hb, hbp.trans (mem_filter.mp ha).2.1, ?_⟩, hbj⟩
      simpa only [modulus, hbp] using
        (Nat.pow_dvd_pow a.1 hbj.le).trans (mem_filter.mp ha).2.2
    · intro hb
      obtain ⟨hb, hbj⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,
        (mem_filter.mp hb).2.1.trans (mem_filter.mp ha).2.1.symm, hbj⟩
  calc
    _ = ∑ a ∈ s, ((levelValue A a : ℝ) -
        ((s.filter (fun b => b.2 < a.2)).sup (levelValue A) : ℝ≥0)) := by
      apply sum_congr rfl
      intro a ha
      rw [increment, hprev a ha]
    _ = (s.sup (levelValue A) : ℝ≥0) :=
      Erdos708H97.Rounded.sum_jumps_eq_sup s Prod.snd (levelValue A) hinj hmono
    _ = _ := rfl

lemma B_eq_increment_sum (A : AtomSystem) (m n : ℕ) :
    B A m n = ∑ a ∈ (retained A m).filter (fun a => modulus a ∣ n), increment A m a := by
  classical
  calc
    _ = ∑ p ∈ primes A, ∑ a ∈ (retained A m).filter
        (fun a => a.1 = p ∧ modulus a ∣ n), increment A m a := by
      apply sum_congr rfl
      intro p _
      exact (increments_telescope A m p n).symm
    _ = _ := by
      have hmap : ∀ a ∈ (retained A m).filter (fun a => modulus a ∣ n), a.1 ∈ primes A := by
        intro a ha
        exact mem_image_of_mem Prod.fst (rounding_retained_mem_atoms A m (mem_filter.mp ha).1)
      rw [← sum_fiberwise_of_maps_to hmap (increment A m)]
      apply sum_congr rfl
      intro p _
      apply sum_congr
      · ext a; simp only [mem_filter]; tauto
      · intro _ _; rfl

lemma HB_le_mean (A : AtomSystem) (m : ℕ) : HB A m ≤ mean A := by
  let Qprod := ∏ a ∈ A.atoms, modulus a
  have hQ : 0 < Qprod := prod_pos (fun a ha => pow_pos (A.prime_of_mem a ha).1.pos _)
  have hdiv : ∀ a ∈ A.atoms, modulus a ∣ Qprod := fun a ha => dvd_prod_of_mem modulus ha
  have hdivB : ∀ a ∈ retained A m, modulus a ∣ Qprod :=
    fun a ha => hdiv a (rounding_retained_mem_atoms A m ha)
  have hle : (∑ n ∈ Icc 1 Qprod, B A m n) ≤ ∑ n ∈ Icc 1 Qprod, S A n :=
    sum_le_sum (fun n _ => B_le_S A m n)
  simp_rw [B_eq_increment_sum] at hle
  change (∑ n ∈ Icc 1 Qprod, ∑ a ∈ (retained A m).filter (fun a => modulus a ∣ n), increment A m a) ≤
    (∑ n ∈ Icc 1 Qprod, ∑ a ∈ A.atoms.filter (fun a => modulus a ∣ n), A.weight a) at hle
  rw [Erdos708H97.Rounded.average_divisor_sum _ _ _ Qprod hQ hdivB,
    Erdos708H97.Rounded.average_divisor_sum _ _ _ Qprod hQ hdiv] at hle
  have hQreal : (0 : ℝ) < Qprod := by exact_mod_cast hQ
  have hh := (_root_.mul_le_mul_iff_right₀ hQreal).mp hle
  simpa only [HB, mean, modulus, Nat.cast_pow] using hh

lemma rounded_current_level8 (A : AtomSystem) (p n : ℕ) (hp : 0 < ap A p n) :
    ∃ a ∈ roundedLevels A, a.1 = p ∧ modulus a ∣ n ∧
      ap A p n ≤ (9 / 8 : ℝ) * (levelValue A a : ℝ) ∧
      ap A p n ≤ (if levelHeight A a = 0 then (1 : ℝ) else (level8 (levelHeight A a - 1) : ℝ)) := by
  classical
  let s := A.atoms.filter (fun a => a.1 = p ∧ modulus a ∣ n)
  have hs : s.Nonempty := by
    by_contra h
    have hz : s = ∅ := not_nonempty_iff_eq_empty.mp h
    have : ap A p n = 0 := by change ∑ a ∈ s, A.weight a = 0; rw [hz]; simp
    linarith
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image Prod.snd hs
  have hap : a.1 = p := (mem_filter.mp ha).2.1
  have han : modulus a ∣ n := (mem_filter.mp ha).2.2
  have hcum : cumulative A p a.2 = ap A p n := by
    apply sum_congr
    · ext b
      constructor
      · intro hb
        obtain ⟨hb, hbp, hbj⟩ := mem_filter.mp hb
        refine mem_filter.mpr ⟨hb, hbp, ?_⟩
        simpa only [modulus, hbp, hap] using (Nat.pow_dvd_pow a.1 hbj).trans han
      · intro hb
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1, hmax b hb⟩
    · intro _ _; rfl
  have hcpos : 0 < cumulative A a.1 a.2 := by simpa only [hap, hcum] using hp
  let t := A.atoms.filter (fun b => b.1 = p ∧ 0 < cumulative A b.1 b.2 ∧
    levelHeight A b = levelHeight A a)
  have hat : a ∈ t := mem_filter.mpr ⟨(mem_filter.mp ha).1, hap, hcpos, rfl⟩
  obtain ⟨b, hb, hmin⟩ := t.exists_min_image Prod.snd ⟨a, hat⟩
  obtain ⟨hbat, hbp, hbc, hbh⟩ := mem_filter.mp hb
  have hbfirst : b ∈ roundedLevels A := by
    apply mem_filter.mpr
    refine ⟨hbat, hbc, ?_⟩
    intro c hc hcp hcc hch
    exact hmin c (mem_filter.mpr ⟨hc, hcp.trans hbp, hcc, hch.trans hbh⟩)
  refine ⟨b, hbfirst, hbp, ?_, ?_, ?_⟩
  · simpa only [modulus, hbp, hap] using (Nat.pow_dvd_pow a.1 (hmin a hat)).trans han
  · have hval : levelValue A b = levelValue A a := by
      dsimp only [levelValue]; rw [hbh]
    rw [hval]
    have hh := rounding_factor8 hcpos (cumulative_le_one A a.1 a.2)
    simpa [levelValue, levelHeight, hap, hcum] using hh
  · rw [hbh]
    have hha : levelHeight A a = roundIndex (ap A p n) := by
      rw [levelHeight, hap, hcum]
    rw [hha]
    cases hidx : roundIndex (ap A p n) with
    | zero =>
      simp only [↓reduceIte]
      exact ap_le_one A p n
    | succ i =>
      simp only [show i + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have hfind : Nat.find (exists_level8_le hp) = i + 1 := by
        simpa [roundIndex, dite_eq_left (exists_level8_le hp)] using hidx
      have hlt : ap A p n < (level8 i : ℝ) :=
        lt_of_not_ge (Nat.find_min (exists_level8_le hp) (by omega))
      exact hlt.le

lemma sum_ap_eq_S (A : AtomSystem) (n : ℕ) :
    (∑ p ∈ primes A, ap A p n) = S A n := by
  classical
  have hmap : ∀ a ∈ A.atoms.filter (fun a => modulus a ∣ n), a.1 ∈ primes A := by
    intro a ha
    exact mem_image_of_mem Prod.fst (mem_filter.mp ha).1
  change (∑ p ∈ primes A, ∑ a ∈ A.atoms.filter (fun a => a.1 = p ∧ modulus a ∣ n), A.weight a) =
    ∑ a ∈ A.atoms.filter (fun a => modulus a ∣ n), A.weight a
  rw [← sum_fiberwise_of_maps_to hmap A.weight]
  apply sum_congr rfl
  intro p _
  apply sum_congr
  · ext a; simp only [mem_filter]; tauto
  · intro _ _; rfl

lemma bp_nonneg (A : AtomSystem) (m p n : ℕ) : 0 ≤ bp A m p n :=
  (bpNN A m p n).coe_nonneg

lemma bp_le_one (A : AtomSystem) (m p n : ℕ) : bp A m p n ≤ 1 :=
  (bp_le_ap A m p n).trans (ap_le_one A p n)

lemma retained_modulus_gt_one (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : 1 < modulus a := by
  have hp := A.prime_of_mem a (rounding_retained_mem_atoms A m ha)
  exact hp.1.one_lt.trans_le (by simpa [modulus] using Nat.pow_le_pow_right hp.1.pos hp.2)

lemma retained_m_ge_two (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : 2 ≤ m := by
  by_contra h
  have hm : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
  have hη : 0 ≤ eta8 (levelHeight A a) := (eta8_pos (levelHeight A a)).le
  have hh := (mem_filter.mp ha).2.trans (Real.rpow_le_one (Nat.cast_nonneg m) hm hη)
  have hq : (1 : ℝ) < modulus a := by exact_mod_cast retained_modulus_gt_one A m ha
  linarith

lemma retained_log_bound (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) :
    Real.log (modulus a : ℝ) ≤ eta8 (levelHeight A a) * Real.log (m : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := retained_m_ge_two A m ha; omega)
  have hq : (0 : ℝ) < modulus a := by exact_mod_cast (show 0 < modulus a by have := retained_modulus_gt_one A m ha; omega)
  have hh := Real.log_le_log hq (mem_filter.mp ha).2
  rwa [Real.log_rpow hm] at hh

lemma retained_cube_le (A : AtomSystem) (m : ℕ) (a : ℕ × ℕ)
    (ha : a ∈ retained A m) : modulus a ^ 3 ≤ m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := retained_m_ge_two A m ha; omega)
  have hq : (0 : ℝ) < modulus a := by exact_mod_cast (show 0 < modulus a by have := retained_modulus_gt_one A m ha; omega)
  have he : eta8 (levelHeight A a) ≤ 1 / 3 := eta8_le_third (levelHeight A a)
  have hh := (retained_log_bound A m ha).trans
    (mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg m))
  have hl : Real.log ((modulus a : ℝ) ^ 3) ≤ Real.log (m : ℝ) := by
    rw [Real.log_pow]; norm_num; linarith
  exact_mod_cast (Real.log_le_log_iff (pow_pos hq 3) hm).mp hl

lemma retained_modulus_pos (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : 0 < modulus a :=
  Nat.zero_lt_one.trans (retained_modulus_gt_one A m ha)

lemma carrier_retained_prime (A : AtomSystem) (m : ℕ) {a : ℕ × ℕ}
    (ha : a ∈ retained A m) : Nat.Prime a.1 ∧ 1 ≤ a.2 :=
  A.prime_of_mem a (rounding_retained_mem_atoms A m ha)

def capIncrement (A : AtomSystem) (m : ℕ) (θ : ℝ) (a : ℕ × ℕ) : ℝ :=
  min (levelValue A a : ℝ) θ - min (previousValue A m a : ℝ) θ

lemma capIncrement_bounds (A : AtomSystem) (m : ℕ) (θ : ℝ) (a : ℕ × ℕ)
    (ha : a ∈ retained A m) : 0 ≤ capIncrement A m θ a ∧ capIncrement A m θ a ≤ increment A m a := by
  have hprev : (previousValue A m a : ℝ) ≤ levelValue A a := sub_nonneg.mp (increment_nonneg A m ha)
  constructor
  · exact sub_nonneg.mpr (min_le_min hprev le_rfl)
  · dsimp only [capIncrement, increment]
    by_cases hv : (levelValue A a : ℝ) ≤ θ
    · rw [min_eq_left hv, min_eq_left (hprev.trans hv)]
    · rw [min_eq_right (le_of_not_ge hv)]
      by_cases hp : (previousValue A m a : ℝ) ≤ θ
      · rw [min_eq_left hp]; linarith
      · rw [min_eq_right (le_of_not_ge hp)]; linarith

lemma capIncrement_telescope (A : AtomSystem) (m p n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ a ∈ (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n), capIncrement A m θ a) =
      min (bp A m p n) θ := by
  classical
  let s := (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n)
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
  have hmono : ∀ a ∈ s, ∀ b ∈ s, a.2 ≤ b.2 → levelValue A a ≤ levelValue A b := by
    intro a ha b hb hab
    exact retained_value_mono A m (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
  have hprev (a : ℕ × ℕ) (ha : a ∈ s) :
      previousValue A m a = (s.filter (fun b => b.2 < a.2)).sup (levelValue A) := by
    apply congrArg (fun t : Finset (ℕ × ℕ) => t.sup (levelValue A))
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hbp, hbj⟩ := mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hb, hbp.trans (mem_filter.mp ha).2.1, ?_⟩, hbj⟩
      simpa only [modulus, hbp] using
        (Nat.pow_dvd_pow a.1 hbj.le).trans (mem_filter.mp ha).2.2
    · intro hb
      obtain ⟨hb, hbj⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,
        (mem_filter.mp hb).2.1.trans (mem_filter.mp ha).2.1.symm, hbj⟩
  let Θ : ℝ≥0 := ⟨θ, hθ⟩
  have hclip (t : Finset (ℕ × ℕ)) :
      ((t.sup (fun a => min (levelValue A a) Θ) : ℝ≥0) : ℝ) =
        min ((t.sup (levelValue A) : ℝ≥0) : ℝ) θ := by
    rw [← Finset.sup_inf_distrib_right]
    rfl
  calc
    _ = ∑ a ∈ s, (((min (levelValue A a) Θ : ℝ≥0) : ℝ) -
        (((s.filter (fun b => b.2 < a.2)).sup (fun a => min (levelValue A a) Θ) : ℝ≥0) : ℝ)) := by
      apply sum_congr rfl
      intro a ha
      rw [capIncrement, hprev a ha, hclip]
      rfl
    _ = ((s.sup (fun a => min (levelValue A a) Θ) : ℝ≥0) : ℝ) :=
      Erdos708H97.Rounded.sum_jumps_eq_sup s Prod.snd (fun a => min (levelValue A a) Θ) hinj
        (fun a ha b hb hab => min_le_min (hmono a ha b hb hab) le_rfl)
    _ = _ := hclip s

def unitCap (A : AtomSystem) (m : ℕ) (θ : ℝ) (hθ : 0 < θ) : AtomSystem where
  atoms := retained A m
  weight a := capIncrement A m θ a / θ
  prime_of_mem a ha := A.prime_of_mem a (rounding_retained_mem_atoms A m ha)
  weight_nonneg a ha := div_nonneg (capIncrement_bounds A m θ a ha).1 hθ.le
  perPrime_le_one p := by
    rw [← sum_div]
    have heq : (∑ a ∈ (retained A m).filter (fun a => a.1 = p), capIncrement A m θ a) =
        min (bp A m p 0) θ := by
      simpa only [dvd_zero, and_true] using capIncrement_telescope A m p 0 θ hθ.le
    rw [heq]
    exact (div_le_one hθ).mpr (min_le_right _ _)

lemma unitCap_component (A : AtomSystem) (m p n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    component (unitCap A m θ hθ) p n = min (bp A m p n) θ / θ := by
  simp only [component, unitCap, ← sum_div]
  convert congrArg (fun t : ℝ => t / θ) (capIncrement_telescope A m p n θ hθ.le) using 1 <;> congr 3

lemma unitCap_mean (A : AtomSystem) (m : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    mean (unitCap A m θ hθ) ≤ HB A m / θ := by
  simp only [mean, unitCap, HB, sum_div]
  apply sum_le_sum
  intro a ha
  have hh := div_le_div_of_nonneg_right (capIncrement_bounds A m θ a ha).2
    (show 0 ≤ (modulus a : ℝ) by positivity)
  have hhh := div_le_div_of_nonneg_right hh hθ.le
  simpa only [modulus, Nat.cast_pow, div_right_comm] using hhh

lemma effective_fst_injective (A : AtomSystem) (m n : ℕ) :
    Set.InjOn Prod.fst (effective A m n : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  obtain ⟨ha, had, ham⟩ := mem_filter.mp ha
  obtain ⟨hb, hbd, hbm⟩ := mem_filter.mp hb
  exact Prod.ext hab (le_antisymm (hbm a ha hab had) (ham b hb hab.symm hbd))

lemma orderKey_injective (A : AtomSystem) : Function.Injective (orderKey A) := by
  intro a b hab
  exact congrArg (fun k : Lex (ℕ × Lex (ℕ × ℕ)) => ofLex (ofLex k).2) hab

lemma list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext b; simp

lemma orderedLevels_toFinset (A : AtomSystem) (s : Finset (ℕ × ℕ)) :
    (orderedLevels A s).toFinset = s := by
  simp [orderedLevels, list_toFinset_map, image_image, orderKey, Function.comp_def]

lemma orderedLevels_nodup (A : AtomSystem) (s : Finset (ℕ × ℕ)) :
    (orderedLevels A s).Nodup := by
  apply List.Nodup.map_on _ ((s.image (orderKey A)).sort_nodup _)
  intro k hk l hl hkl
  have hk' : k ∈ s.image (orderKey A) := by simpa using hk
  have hl' : l ∈ s.image (orderKey A) := by simpa using hl
  obtain ⟨a, _, rfl⟩ := mem_image.mp hk'
  obtain ⟨b, _, rfl⟩ := mem_image.mp hl'
  change a = b at hkl
  rw [hkl]

lemma map_orderedLevels (A : AtomSystem) (s : Finset (ℕ × ℕ)) :
    (orderedLevels A s).map (orderKey A) = (s.image (orderKey A)).sort := by
  rw [orderedLevels, List.map_map]
  calc
    _ = List.map id ((s.image (orderKey A)).sort (· ≤ ·)) := by
      apply List.map_congr_left
      intro k hk
      have hk' : k ∈ s.image (orderKey A) := by simpa using hk
      obtain ⟨a, _, rfl⟩ := mem_image.mp hk'
      rfl
    _ = _ := List.map_id _

lemma orderedLevels_of_list (A : AtomSystem) (l : List (ℕ × ℕ))
    (hnd : l.Nodup) (hord : (l.map (orderKey A)).Pairwise (· ≤ ·)) :
    orderedLevels A l.toFinset = l := by
  apply (orderKey_injective A).list_map
  rw [map_orderedLevels, ← list_toFinset_map]
  exact (List.toFinset_sort (· ≤ ·) (hnd.map (orderKey_injective A))).mpr hord

lemma modulus_dvd_product_iff (A : AtomSystem) (m : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ retained A m) (hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)))
    (b : ℕ × ℕ) (hb : b ∈ retained A m) :
    (modulus b ∣ ∏ a ∈ s, modulus a) ↔ ∃ a ∈ s, a.1 = b.1 ∧ b.2 ≤ a.2 := by
  classical
  have hbp := carrier_retained_prime A m hb
  induction s using Finset.induction_on with
  | empty =>
    have hb1 : 1 < modulus b := hbp.1.one_lt.trans_le (by
      simpa only [modulus, pow_one] using Nat.pow_le_pow_right hbp.1.pos hbp.2)
    simp [ne_of_gt hb1]
  | @insert a s ha ih =>
    have har : a ∈ retained A m := hs (mem_insert_self _ _)
    have hs' : s ⊆ retained A m := fun c hc => hs (mem_insert_of_mem hc)
    have hinj' : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) :=
      fun c hc d hd hcd => hinj (mem_insert_of_mem hc) (mem_insert_of_mem hd) hcd
    by_cases hab : a.1 = b.1
    · have hcop : Nat.Coprime (modulus b) (∏ c ∈ s, modulus c) := by
        apply Nat.Coprime.prod_right
        intro c hc
        apply Nat.coprime_pow_primes _ _ hbp.1 (carrier_retained_prime A m (hs' hc)).1
        intro hbc
        have hac : a = c := hinj (mem_insert_self _ _) (mem_insert_of_mem hc) (hab.trans hbc)
        exact ha (hac ▸ hc)
      rw [prod_insert ha, hcop.dvd_mul_right]
      have hdvd : modulus b ∣ modulus a ↔ b.2 ≤ a.2 := by
        simpa only [modulus, hab] using Nat.pow_dvd_pow_iff_le_right hbp.1.one_lt
      rw [hdvd]
      constructor
      · intro h; exact ⟨a, mem_insert_self _ _, hab, h⟩
      · rintro ⟨c, hc, hcb, hbc⟩
        have hca : c = a := hinj hc (mem_insert_self _ _) (hcb.trans hab.symm)
        simpa only [hca] using hbc
    · have hcop : Nat.Coprime (modulus b) (modulus a) :=
        Nat.coprime_pow_primes _ _ hbp.1 (carrier_retained_prime A m har).1 (Ne.symm hab)
      rw [prod_insert ha, hcop.dvd_mul_left]
      constructor
      · intro hdiv
        obtain ⟨c, hc, hcb, hbc⟩ := (ih hs' hinj').mp hdiv
        exact ⟨c, mem_insert_of_mem hc, hcb, hbc⟩
      · rintro ⟨c, hc, hcb, hbc⟩
        apply (ih hs' hinj').mpr
        rcases mem_insert.mp hc with rfl | hc
        · exact (hab hcb).elim
        · exact ⟨c, hc, hcb, hbc⟩

lemma effective_product (A : AtomSystem) (m : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ retained A m) (hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ))) :
    effective A m (∏ a ∈ s, modulus a) = s := by
  ext b
  constructor
  · intro hb
    obtain ⟨hb, hbd, hbm⟩ := mem_filter.mp hb
    obtain ⟨a, ha, hab, hba⟩ := (modulus_dvd_product_iff A m s hs hinj b hb).mp hbd
    have hab' : a.2 ≤ b.2 := hbm a (hs ha) hab (dvd_prod_of_mem modulus ha)
    have hbeq : b = a := Prod.ext hab.symm (le_antisymm hba hab')
    simpa only [hbeq] using ha
  · intro hb
    apply mem_filter.mpr
    refine ⟨hs hb, dvd_prod_of_mem modulus hb, ?_⟩
    intro a ha hab had
    obtain ⟨c, hc, hca, hac⟩ := (modulus_dvd_product_iff A m s hs hinj a ha).mp had
    have hcb : c = b := hinj hc hb (hca.trans hab)
    simpa only [hcb] using hac

lemma prefix_nodup (A : AtomSystem) (m k i : ℕ) :
    (prefixLevels A m k i).Nodup := (orderedLevels_nodup A (effective A m k)).take

lemma prefix_subset_effective (A : AtomSystem) (m k i : ℕ) :
    (prefixLevels A m k i).toFinset ⊆ effective A m k := by
  intro a ha
  have hamem := List.mem_of_mem_take (List.mem_toFinset.mp ha)
  have hh := List.mem_toFinset.mpr hamem
  change a ∈ (orderedLevels A (effective A m k)).toFinset at hh
  rwa [orderedLevels_toFinset] at hh

lemma effectiveList_prefix (A : AtomSystem) (m k i : ℕ) :
    effectiveList A m (prefixProd A m k i) = prefixLevels A m k i := by
  let s := (prefixLevels A m k i).toFinset
  have hs : s ⊆ retained A m := fun a ha =>
    (mem_filter.mp (prefix_subset_effective A m k i ha)).1
  have hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) := fun a ha b hb hab =>
    effective_fst_injective A m k (prefix_subset_effective A m k i ha)
      (prefix_subset_effective A m k i hb) hab
  have hprod : ∏ a ∈ s, modulus a = prefixProd A m k i := List.prod_toFinset modulus (prefix_nodup A m k i)
  have heff : effective A m (prefixProd A m k i) = s := by
    rw [← hprod]
    exact effective_product A m s hs hinj
  rw [effectiveList, heff]
  apply orderedLevels_of_list A _ (prefix_nodup A m k i)
  rw [prefixLevels, effectiveList, List.map_take, map_orderedLevels]
  exact ((effective A m k).image (orderKey A)).pairwise_sort (· ≤ ·) |>.take

lemma effective_value_eq_bp (A : AtomSystem) (m n : ℕ) (a : ℕ × ℕ)
    (ha : a ∈ effective A m n) : bp A m a.1 n = (levelValue A a : ℝ) := by
  obtain ⟨ha, had, ham⟩ := mem_filter.mp ha
  have hh : bpNN A m a.1 n = levelValue A a := by
    apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      obtain ⟨hb, hbp, hbd⟩ := mem_filter.mp hb
      exact retained_value_mono A m hb ha hbp (ham b hb hbp hbd)
    · exact Finset.le_sup (mem_filter.mpr ⟨ha, rfl, had⟩)
  exact congrArg (fun z : ℝ≥0 => (z : ℝ)) hh

lemma bp_eq_effective_sum (A : AtomSystem) (m p n : ℕ) :
    bp A m p n = ∑ a ∈ (effective A m n).filter (fun a => a.1 = p), (levelValue A a : ℝ) := by
  classical
  let t := (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n)
  by_cases ht : t.Nonempty
  · obtain ⟨a, ha, hmax⟩ := t.exists_max_image Prod.snd ht
    obtain ⟨har, hap, had⟩ := mem_filter.mp ha
    have hae : a ∈ effective A m n := by
      apply mem_filter.mpr
      refine ⟨har, had, ?_⟩
      intro b hb hbp hbd
      exact hmax b (mem_filter.mpr ⟨hb, hbp.trans hap, hbd⟩)
    have hfilter : (effective A m n).filter (fun b => b.1 = p) = {a} := by
      ext b
      constructor
      · intro hb
        exact mem_singleton.mpr (effective_fst_injective A m n (mem_filter.mp hb).1 hae
          ((mem_filter.mp hb).2.trans hap.symm))
      · intro hb
        obtain rfl := mem_singleton.mp hb
        exact mem_filter.mpr ⟨hae, hap⟩
    rw [hfilter, sum_singleton]
    simpa only [hap] using effective_value_eq_bp A m n a hae
  · have ht0 : t = ∅ := not_nonempty_iff_eq_empty.mp ht
    have he0 : (effective A m n).filter (fun a => a.1 = p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hae, hap⟩ := mem_filter.mp ha
      obtain ⟨har, had, _⟩ := mem_filter.mp hae
      exact ht ⟨a, mem_filter.mpr ⟨har, hap, had⟩⟩
    rw [he0, sum_empty]
    change (t.sup (levelValue A) : ℝ≥0) = (0 : ℝ)
    rw [ht0, sup_empty]
    rfl

lemma B_eq_effectiveList_sum (A : AtomSystem) (m n : ℕ) :
    B A m n = ((effectiveList A m n).map (fun a => (levelValue A a : ℝ))).sum := by
  classical
  have hmap : ∀ a ∈ effective A m n, a.1 ∈ primes A := by
    intro a ha
    exact mem_image_of_mem Prod.fst (rounding_retained_mem_atoms A m (mem_filter.mp ha).1)
  calc
    _ = ∑ p ∈ primes A, ∑ a ∈ (effective A m n).filter (fun a => a.1 = p), (levelValue A a : ℝ) := by
      apply sum_congr rfl
      intro p _
      exact bp_eq_effective_sum A m p n
    _ = ∑ a ∈ effective A m n, (levelValue A a : ℝ) :=
      sum_fiberwise_of_maps_to hmap (fun a => (levelValue A a : ℝ))
    _ = _ := by
      have hh := List.sum_toFinset (fun a => (levelValue A a : ℝ))
        (orderedLevels_nodup A (effective A m n))
      rw [orderedLevels_toFinset] at hh
      exact hh

lemma B_eq_effective_sum (A : AtomSystem) (m n : ℕ) :
    B A m n = ∑ a ∈ effective A m n, (levelValue A a : ℝ) := by
  have hh := List.sum_toFinset (fun a => (levelValue A a : ℝ))
    (orderedLevels_nodup A (effective A m n))
  rw [orderedLevels_toFinset] at hh
  exact (B_eq_effectiveList_sum A m n).trans hh.symm

lemma B_prefix_eq_partialMass (A : AtomSystem) (m k i : ℕ) :
    B A m (prefixProd A m k i) = partialMass A m k i := by
  rw [B_eq_effectiveList_sum, effectiveList_prefix]
  rfl

lemma prefix_succ (A : AtomSystem) (m k i : ℕ) (hi : i < (effectiveList A m k).length) :
    prefixLevels A m k (i + 1) = prefixLevels A m k i ++ [(effectiveList A m k)[i]] :=
  List.take_succ_eq_append_getElem hi

lemma prefix_dvd (A : AtomSystem) (m k i : ℕ) : prefixProd A m k i ∣ k := by
  have he := congrArg List.toFinset (effectiveList_prefix A m k i)
  rw [effectiveList, orderedLevels_toFinset] at he
  have hh := List.prod_toFinset modulus (prefix_nodup A m k i)
  change (∏ a ∈ (prefixLevels A m k i).toFinset, modulus a) = prefixProd A m k i at hh
  rw [← hh]
  apply prod_dvd_of_isRelPrime
  · intro a ha b hb hab
    have hae := prefix_subset_effective A m k i ha
    have hbe := prefix_subset_effective A m k i hb
    apply Nat.coprime_iff_isRelPrime.mp
    exact Nat.coprime_pow_primes _ _
      (carrier_retained_prime A m (mem_filter.mp hae).1).1
      (carrier_retained_prime A m (mem_filter.mp hbe).1).1
      (fun hp => hab (effective_fst_injective A m k hae hbe hp))
  · intro a ha
    exact (mem_filter.mp (prefix_subset_effective A m k i ha)).2.1

lemma bp_dvd_mono (A : AtomSystem) (m p : ℕ) {n k : ℕ} (hnk : n ∣ k) :
    bp A m p n ≤ bp A m p k := by
  change (bpNN A m p n : ℝ) ≤ bpNN A m p k
  exact_mod_cast (show bpNN A m p n ≤ bpNN A m p k from
    Finset.sup_mono (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
      (mem_filter.mp ha).2.1, (mem_filter.mp ha).2.2.trans hnk⟩))

lemma B_dvd_mono (A : AtomSystem) (m : ℕ) {n k : ℕ} (hnk : n ∣ k) :
    B A m n ≤ B A m k := sum_le_sum (fun p _ => bp_dvd_mono A m p hnk)

lemma effective_prefix_subset (A : AtomSystem) (m k i : ℕ) :
    effective A m (prefixProd A m k i) ⊆ effective A m k := by
  have he := congrArg List.toFinset (effectiveList_prefix A m k i)
  rw [effectiveList, orderedLevels_toFinset] at he
  rw [he]
  exact prefix_subset_effective A m k i

lemma bp_zero_of_not_dvd (A : AtomSystem) (m p n : ℕ) (hpn : ¬ p ∣ n) :
    bp A m p n = 0 := by
  have he : (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨har, hap, han⟩ := mem_filter.mp ha
    have hj := (carrier_retained_prime A m har).2
    have hpq : p ∣ modulus a := by
      dsimp only [modulus]; rw [hap]; exact dvd_pow_self p (by omega : a.2 ≠ 0)
    exact hpn (hpq.trans han)
  norm_num [bp, bpNN, he]

lemma bp_remove_coprime (A : AtomSystem) (m P p j : ℕ) (hpP : ¬ p ∣ P) :
    bp A m p (P * j) = bp A m p j := by
  have he : (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ P * j) =
      (retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ j) := by
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, hap, had⟩
      have hc : Nat.Coprime (modulus a) P :=
        ((carrier_retained_prime A m ha).1.coprime_iff_not_dvd.mpr (hap ▸ hpP)).pow_left _
      exact ⟨ha, hap, hc.dvd_mul_left.mp had⟩
    · rintro ⟨ha, hap, had⟩
      exact ⟨ha, hap, had.trans (dvd_mul_left j P)⟩
  simp only [bp, bpNN, he]

end
end Erdos708H883Split.Rounded8
