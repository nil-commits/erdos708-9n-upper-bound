import Erdos708.H883.Split.Rounding
import Erdos708.H883.Split.WindowBound
import Erdos708.H883.Split.Pointwise
import Erdos708.H883.Split.TailSum
import Erdos708.H883.Split.NumericL8
import Erdos708.H883.Split.NumericL16
import Erdos708.H883.Split.NumericL32
import Erdos708.H883.Split.NumericL64
import Erdos708.H883.Split.NumericL128
import Erdos708.H883.Split.MidGFData
import Erdos708.H97.Proofs.Hinge

open Finset BigOperators

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def finiteNum8 (h : ℕ) : ℕ := match h with
  | 0 => 40823317
  | 1 => 74563633 | 2 => 117312221 | 3 => 123714972 | 4 => 102889845
  | 5 => 81962035 | 6 => 62734261 | 7 => 45047606 | 8 => 24810496
  | 9 => 25649368 | 10 => 35772863 | 11 => 37051351 | 12 => 31464665
  | 13 => 22891636 | 14 => 13707316 | 15 => 11259101 | 16 => 8574706
  | 17 => 8311925 | 18 => 8589718 | 19 => 8470484 | 20 => 6080097
  | 21 => 4937332 | 22 => 3130642 | 23 => 1630879 | 24 => 678133
  | 25 => 841668 | 26 => 870792 | 27 => 788441 | 28 => 556715
  | 29 => 355764 | 30 => 163834 | 31 => 45142 | 32 => 8447
  | 33 => 10892499 | 34 => 11076986 | 35 => 10162921 | 36 => 5874930
  | 37 => 2208640 | 38 => 464305 | 39 => 47959 | 40 => 1769
  | 41 => 103608 | 42 => 161434 | 43 => 139456 | 44 => 59691
  | 45 => 11078 | 46 => 740 | 47 => 14 | 48 => 1
  | _ => 0

def finiteBound8 (h : ℕ) : ℝ := (finiteNum8 h : ℝ) / 1000000000

lemma finiteBound8_nonneg (h : ℕ) : 0 ≤ finiteBound8 h := by
  unfold finiteBound8; positivity

lemma lamScale_nonneg_finite (h : ℕ) (hh : h < 49) :
    0 ≤ lamScale (scaleJ8 h) (scaleL8 h) := by
  interval_cases h <;> norm_num [lamScale, KScale, K40, rho, Hstar, scaleJ8, scaleL8]

lemma finite_bound_scale (h N : ℕ) (hh : h < 49) :
    lamScale (scaleJ8 h) (scaleL8 h) * scaleSumK8 (scaleJ8 h) (scaleL8 h) N
      (fun d => min (epsilon8 ((scaleJ8 h : ℝ) / scaleL8 h) (1 + (d : ℝ) / scaleL8 h))
        (tailEpsilon8 ((scaleJ8 h : ℝ) / scaleL8 h))) ≤ finiteBound8 h := by
  interval_cases h <;> simp only [scaleJ8, scaleL8, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
    Nat.reducePow, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    finiteBound8, finiteNum8]
  · exact NumericL8.bound_8 N
  · exact NumericL16.bound_15 N
  · exact NumericL16.bound_14 N
  · exact NumericL16.bound_13 N
  · exact NumericL16.bound_12 N
  · exact NumericL16.bound_11 N
  · exact NumericL16.bound_10 N
  · exact NumericL16.bound_9 N
  · exact NumericL16.bound_8 N
  · exact NumericL32.bound_15 N
  · exact NumericL32.bound_14 N
  · exact NumericL32.bound_13 N
  · exact NumericL32.bound_12 N
  · exact NumericL32.bound_11 N
  · exact NumericL32.bound_10 N
  · exact NumericL32.bound_9 N
  · exact NumericL32.bound_8 N
  · exact NumericL64.bound_15 N
  · exact NumericL64.bound_14 N
  · exact NumericL64.bound_13 N
  · exact NumericL64.bound_12 N
  · exact NumericL64.bound_11 N
  · exact NumericL64.bound_10 N
  · exact NumericL64.bound_9 N
  · exact NumericL64.bound_8 N
  · exact NumericL128.bound_15 N
  · exact NumericL128.bound_14 N
  · exact NumericL128.bound_13 N
  · exact NumericL128.bound_12 N
  · exact NumericL128.bound_11 N
  · exact NumericL128.bound_10 N
  · exact NumericL128.bound_9 N
  · exact NumericL128.bound_8 N
  · exact MidGFData.bound_256_15 N
  · exact MidGFData.bound_256_14 N
  · exact MidGFData.bound_256_13 N
  · exact MidGFData.bound_256_12 N
  · exact MidGFData.bound_256_11 N
  · exact MidGFData.bound_256_10 N
  · exact MidGFData.bound_256_9 N
  · exact MidGFData.bound_256_8 N
  · exact MidGFData.bound_512_15 N
  · exact MidGFData.bound_512_14 N
  · exact MidGFData.bound_512_13 N
  · exact MidGFData.bound_512_12 N
  · exact MidGFData.bound_512_11 N
  · exact MidGFData.bound_512_10 N
  · exact MidGFData.bound_512_9 N
  · simpa using MidGFData.bound_512_8 N

lemma finite_total8 : (∑ h ∈ range 49, finiteBound8 h) ≤ 95 / 100 := by
  unfold finiteBound8
  rw [← sum_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]
  have hnat : (∑ h ∈ range 49, finiteNum8 h) ≤ 950000000 := by decide
  have hreal : (∑ h ∈ range 49, (finiteNum8 h : ℝ)) ≤ (950000000 : ℝ) := by exact_mod_cast hnat
  linarith

def tailAScale8 (j r : ℕ) : ℝ :=
  61 * (9 * (j : ℝ) / 8) * tailD8 j / tailP8 j * (tailSig8 j ^ (1024 / j)) ^ (r + 1)

def globalTerm8 (h : ℕ) : ℝ :=
  if h < 49 then finiteBound8 h else tailAScale8 (scaleJ8 h) ((h - 49) / 8)

lemma tailAScale8_nonneg (j r : ℕ) (hj : j ∈ Icc (8 : ℕ) 15) : 0 ≤ tailAScale8 j r := by
  obtain ⟨hx0, _, _, _, hs0, _, _, _⟩ := tail_params8_bounds j hj
  have hD0 : 0 ≤ tailD8 j := sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr hx0.le) _)
  unfold tailAScale8
  have hP0 : 0 ≤ tailP8 j := by
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    interval_cases j <;> norm_num [tailP8]
  positivity

lemma globalTerm8_nonneg (h : ℕ) : 0 ≤ globalTerm8 h := by
  unfold globalTerm8
  split_ifs
  · exact finiteBound8_nonneg h
  · exact tailAScale8_nonneg _ _ (mem_Icc.mpr (Rounded8.scaleJ8_bounds h))

lemma scaleL8_tail (h : ℕ) (hh : 49 ≤ h) :
    scaleL8 h = 1024 * 2 ^ ((h - 49) / 8) := by
  have hn : h ≠ 0 := by omega
  have hdiv : (h - 1) / 8 + 4 = (h - 49) / 8 + 10 := by omega
  rw [scaleL8, if_neg hn, hdiv, pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num, Nat.mul_comm]

lemma globalTerm8_band (r i : ℕ) (hi : i < 8) :
    globalTerm8 (49 + 8 * r + i) = tailAScale8 (15 - i) r := by
  have hh : ¬ 49 + 8 * r + i < 49 := by omega
  have hn : 49 + 8 * r + i ≠ 0 := by omega
  have hmod : (49 + 8 * r + i - 1) % 8 = i := by omega
  have hdiv : (49 + 8 * r + i - 49) / 8 = r := by omega
  simp only [globalTerm8, if_neg hh, scaleJ8, if_neg hn, hmod, hdiv]

lemma tail_band8 (r : ℕ) : (∑ i ∈ range 8, globalTerm8 (49 + 8 * r + i)) = tailTerm8 r := by
  rw [sum_congr rfl (fun i hi => globalTerm8_band r i (mem_range.mp hi))]
  unfold tailTerm8 tailAScale8
  norm_num [sum_range_succ, sum_Icc_succ_top]
  ring

lemma global_prefix8 (b : ℕ) :
    (∑ h ∈ range (49 + 8 * b), globalTerm8 h) =
      (∑ h ∈ range 49, finiteBound8 h) + ∑ r ∈ range b, tailTerm8 r := by
  induction b with
  | zero =>
    simp only [mul_zero, add_zero, range_zero, sum_empty]
    apply sum_congr rfl
    intro h hh
    simp only [globalTerm8, if_pos (mem_range.mp hh)]
  | succ b ih =>
    rw [show 49 + 8 * (b + 1) = (49 + 8 * b) + 8 by omega, sum_range_add, tail_band8, ih,
      sum_range_succ tailTerm8 b]
    ring

lemma finite_global_sum8 (s : Finset ℕ) (hs : Summable tailTerm8) :
    (∑ h ∈ s, globalTerm8 h) ≤ (∑ h ∈ range 49, finiteBound8 h) + ∑' r, tailTerm8 r := by
  let b := s.sup id + 1
  have hsub : s ⊆ range (49 + 8 * b) := by
    intro h hh
    have hb : h ≤ s.sup id := le_sup (f := id) hh
    apply mem_range.mpr
    dsimp only [b]
    omega
  calc
    _ ≤ ∑ h ∈ range (49 + 8 * b), globalTerm8 h :=
      sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => globalTerm8_nonneg h)
    _ = (∑ h ∈ range 49, finiteBound8 h) + ∑ r ∈ range b, tailTerm8 r := global_prefix8 b
    _ ≤ _ := add_le_add_right (hs.sum_le_tsum _ (fun r _ => tailTerm8_nonneg r)) _

lemma F8_le_max_B8 (A : AtomSystem) (m n : ℕ) (hH : H A m < Hstar) :
    F8 A m n ≤ max (B8 A m n - 1) 0 := by
  classical
  let D := (carriers8 A m).filter (fun P => P ∣ n)
  let heights := D.image (carrierHeight8 A m)
  have hsplit : F8 A m n = ∑ h ∈ heights,
      lamScale (scaleJ8 h) (scaleL8 h) *
        ∑ P ∈ heightCarriers8 A m n h,
          coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h)) := by
    unfold F8
    rw [← sum_filter]
    rw [← sum_fiberwise_of_maps_to (fun P hP => mem_image_of_mem (carrierHeight8 A m) hP)]
    apply sum_congr rfl
    intro h _
    rw [mul_sum]
    apply sum_congr
    · ext P; simp only [D, heightCarriers8, mem_filter]; tauto
    · intro P hP
      have hh : carrierHeight8 A m P = h := (mem_filter.mp hP).2.2
      rw [hh, mul_assoc]
  have hbound (h : ℕ) :
      lamScale (scaleJ8 h) (scaleL8 h) *
        (∑ P ∈ heightCarriers8 A m n h,
          coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h))) ≤
      globalTerm8 h * max (B8 A m n - 1) 0 := by
    by_cases hh : h < 49
    · let eps : ℕ → ℝ := fun d =>
        min (epsilon8 ((scaleJ8 h : ℝ) / scaleL8 h) (1 + (d : ℝ) / scaleL8 h))
          (tailEpsilon8 ((scaleJ8 h : ℝ) / scaleL8 h))
      have hlam0 := lamScale_nonneg_finite h hh
      have hpt := height_bound_from_scale8 A m hH n h eps (fun _ _ => le_rfl)
        (fun _ _ => le_min
          (epsilon8_nonneg _ _ (div_pos
            (by have := (Rounded8.scaleJ8_bounds h).1; exact_mod_cast (by omega : 0 < scaleJ8 h))
            (by exact_mod_cast Rounded8.scaleL8_pos h)))
          (tailEpsilon8_nonneg _ (by positivity)))
      have hscale := finite_bound_scale h (activePrimes8 A m n h).card hh
      have hmul1 := mul_le_mul_of_nonneg_left hpt hlam0
      have hmul2 := mul_le_mul_of_nonneg_right hscale (le_max_right (B8 A m n - 1) 0)
      calc
        _ ≤ lamScale (scaleJ8 h) (scaleL8 h) *
            (scaleSumK8 (scaleJ8 h) (scaleL8 h) (activePrimes8 A m n h).card eps * max (B8 A m n - 1) 0) := hmul1
        _ = (lamScale (scaleJ8 h) (scaleL8 h) *
            scaleSumK8 (scaleJ8 h) (scaleL8 h) (activePrimes8 A m n h).card eps) * max (B8 A m n - 1) 0 := by ring
        _ ≤ finiteBound8 h * max (B8 A m n - 1) 0 := hmul2
        _ = globalTerm8 h * max (B8 A m n - 1) 0 := by simp [globalTerm8, hh]
    · have hh49 : 49 ≤ h := by omega
      have hj : scaleJ8 h ∈ Icc (8 : ℕ) 15 := mem_Icc.mpr (Rounded8.scaleJ8_bounds h)
      have hLge : 1024 ≤ scaleL8 h := by
        rw [scaleL8_tail h hh49]
        exact Nat.le_mul_of_pos_right 1024 (Nat.one_le_pow _ 2 (by omega))
      have hlam0 : 0 ≤ lamScale (scaleJ8 h) (scaleL8 h) :=
        (lamScale_pos_and_le_61 (scaleJ8 h) (scaleL8 h) hj hLge).1.le
      let eps : ℕ → ℝ := fun _ => tailEpsilon8 ((scaleJ8 h : ℝ) / scaleL8 h)
      have hpt := height_bound_from_scale8 A m hH n h eps (fun _ _ => min_le_right _ _)
        (fun _ _ => tailEpsilon8_nonneg _ (by positivity))
      have htail := tail_scale_bound8 (scaleJ8 h) ((h - 49) / 8) (activePrimes8 A m n h).card hj
      rw [← scaleL8_tail h hh49] at htail
      have hmul1 := mul_le_mul_of_nonneg_left hpt hlam0
      have hmul2 := mul_le_mul_of_nonneg_right htail (le_max_right (B8 A m n - 1) 0)
      calc
        _ ≤ lamScale (scaleJ8 h) (scaleL8 h) *
            (scaleSumK8 (scaleJ8 h) (scaleL8 h) (activePrimes8 A m n h).card eps * max (B8 A m n - 1) 0) := hmul1
        _ = (lamScale (scaleJ8 h) (scaleL8 h) *
            scaleSumK8 (scaleJ8 h) (scaleL8 h) (activePrimes8 A m n h).card eps) * max (B8 A m n - 1) 0 := by ring
        _ ≤ tailAScale8 (scaleJ8 h) ((h - 49) / 8) * max (B8 A m n - 1) 0 := hmul2
        _ = globalTerm8 h * max (B8 A m n - 1) 0 := by simp [globalTerm8, hh]
  obtain ⟨hs, htsum⟩ := tail_summable_and_bound8
  have htot : (∑ h ∈ range 49, finiteBound8 h) + ∑' r, tailTerm8 r ≤ 1 := by
    linarith [finite_total8]
  rw [hsplit]
  calc
    _ ≤ ∑ h ∈ heights, globalTerm8 h * max (B8 A m n - 1) 0 := sum_le_sum (fun h _ => hbound h)
    _ = (∑ h ∈ heights, globalTerm8 h) * max (B8 A m n - 1) 0 := by rw [sum_mul]
    _ ≤ ((∑ h ∈ range 49, finiteBound8 h) + ∑' r, tailTerm8 r) * max (B8 A m n - 1) 0 :=
      mul_le_mul_of_nonneg_right (finite_global_sum8 heights hs) (le_max_right _ _)
    _ ≤ 1 * max (B8 A m n - 1) 0 := mul_le_mul_of_nonneg_right htot (le_max_right _ _)
    _ = max (B8 A m n - 1) 0 := one_mul _

lemma B8_le_S (A : AtomSystem) (m n : ℕ) : B8 A m n ≤ S A n :=
  (Rounded8.B_le_S (small A m) m n).trans (Erdos708H17.Proofs.S_restrict_le A _ n)

lemma F8_le_max_S (A : AtomSystem) (m n : ℕ) (hH : H A m < Hstar) :
    F8 A m n ≤ max (S A n - 1) 0 :=
  (F8_le_max_B8 A m n hH).trans (max_le_max (sub_le_sub_right (B8_le_S A m n) 1) le_rfl)

lemma split_dense_branch9 (A : AtomSystem) (m : ℕ) (_hm : 1 ≤ m)
    (hH : Hstar ≤ H A m) (x : ℕ) :
    Erdos708Split.splitHingeSum (S A) c9 m ≤ R A x m := by
  have h7 : ∀ k ∈ Icc 1 m, (7 : ℝ) ≤ Erdos708Split.splitThreshold c9 m k := by
    intro k _
    by_cases h : Erdos708Split.hasLargePrime m k <;>
      simp [Erdos708Split.splitThreshold, h, c9] <;> norm_num
  have hdel : Erdos708Split.splitHingeSum (S A) c9 m =
      Erdos708Split.splitHingeSum (S_0 A m) c9 m := by
    unfold Erdos708Split.splitHingeSum
    apply sum_congr rfl
    intro k hk
    exact Erdos708H97.Proofs.deletion_hinge A m (Erdos708Split.splitThreshold c9 m k) (h7 k hk) k hk
  have htrunc7 : (m : ℝ) ≤ ∑ k ∈ Icc 1 m, min (S_0 A m k) 7 := by
    classical
    have hH0 : 0 < H A m := lt_of_lt_of_le (by norm_num [Hstar]) hH
    let c := Hstar / H A m
    have hc : 0 ≤ c := div_nonneg (by norm_num [Hstar]) hH0.le
    have hc1 : c ≤ 1 := (div_le_one hH0).mpr hH
    let V := Erdos708H17.Proofs.scale (small A m) c hc hc1
    have hmean : Erdos708H17.mean V = Hstar := by
      rw [Erdos708H17.Proofs.scale_mean]
      exact div_mul_cancel₀ _ hH0.ne'
    have hV (k : ℕ) : S V k ≤ S_0 A m k := by
      rw [Erdos708H17.Proofs.scale_value]
      have hS : 0 ≤ S (small A m) k :=
        sum_nonneg (fun a ha => (small A m).weight_nonneg a (mem_filter.mp ha).1)
      exact (mul_le_mul_of_nonneg_right hc1 hS).trans_eq (one_mul _)
    have hfirst := Erdos708H17.Proofs.first_moment_lower V m (by
      intro a ha
      simp only [V, Erdos708H17.Proofs.scale, small, Erdos708H17.restrict, mem_filter] at ha
      exact ha.2)
    rw [hmean] at hfirst
    have heighth := Erdos708H17.Proofs.atom_hinge_moment V m 7
    rw [hmean] at heighth
    have hid : (∑ k ∈ Icc 1 m, S V k) = (∑ k ∈ Icc 1 m, min (S V k) 7) +
        ∑ k ∈ Icc 1 m, max (S V k - 7) 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      simp only [min_def, max_def]
      split_ifs <;> linarith
    have hnum : 1 < (65535 / 65536 : ℝ) * Hstar - Hstar ^ 8 / (Nat.factorial 8 : ℝ) := by
      norm_num [Hstar]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have htr : (m : ℝ) ≤ ∑ k ∈ Icc 1 m, min (S V k) 7 := by nlinarith
    exact htr.trans (sum_le_sum (fun k _ => min_le_min (hV k) le_rfl))
  have hmass : (m : ℝ) ≤ ∑ k ∈ Icc 1 m, min (S_0 A m k) (Erdos708Split.splitThreshold c9 m k) :=
    htrunc7.trans (sum_le_sum (fun k hk => min_le_min le_rfl (h7 k hk)))
  have heq : Erdos708Split.splitHingeSum (S_0 A m) c9 m = (∑ k ∈ Icc 1 m, S_0 A m k) -
      ∑ k ∈ Icc 1 m, min (S_0 A m k) (Erdos708Split.splitThreshold c9 m k) := by
    simp only [Erdos708Split.splitHingeSum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have hwin := Erdos708H17.Proofs.affine_window (small A m) x m
  change (∑ k ∈ Icc 1 m, S_0 A m k) - m ≤ R (small A m) x m at hwin
  have hR : R (small A m) x m ≤ R A x m := by
    unfold R hingeSum
    apply sum_le_sum
    intro k _
    exact max_le_max (sub_le_sub_right (Erdos708H17.Proofs.S_restrict_le A _ k) 1) le_rfl
  rw [hdel, heq]
  linarith

/-- **Split Hinge at `c9 = 57389/6400`** (8-mantissa, 49 explicit scales + geometric tail):
proves `(H^{split, S}_{57389/6400, 50989/6400})` unconditionally for all atom systems
supported on primes `≤ Nat.sqrt m`. -/
theorem split_hinge9 : Erdos708Split.SplitHinge c9 := by
  intro A m x hm hsupp
  change Erdos708Split.splitHingeSum (S A) c9 m ≤ R A x m
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hs := Erdos708H17.Proofs.S_le_prime_card A 1 (by omega)
    norm_num at hs
    have hth : (50989 / 6400 : ℝ) ≤ Erdos708Split.splitThreshold c9 1 1 := by
      by_cases h : Erdos708Split.hasLargePrime 1 1 <;>
        simp [Erdos708Split.splitThreshold, h, c9] <;> norm_num
    have hL : Erdos708Split.splitHingeSum (S A) c9 1 = 0 := by
      unfold Erdos708Split.splitHingeSum
      rw [Icc_self, sum_singleton]
      exact max_eq_right (by linarith)
    rw [hL]
    unfold R hingeSum
    exact sum_nonneg (fun _ _ => le_max_right _ _)
  have hm2 : 2 ≤ m := by omega
  by_cases hH : Hstar ≤ H A m
  · exact split_dense_branch9 A m hm hH x
  have hH' := lt_of_not_ge hH
  have hdel : Erdos708Split.splitHingeSum (S A) c9 m =
      Erdos708Split.splitHingeSum (S_0 A m) c9 m := by
    unfold Erdos708Split.splitHingeSum
    apply sum_congr rfl
    intro k hk
    have h7 : (7 : ℝ) ≤ Erdos708Split.splitThreshold c9 m k := by
      by_cases h : Erdos708Split.hasLargePrime m k <;>
        simp [Erdos708Split.splitThreshold, h, c9] <;> norm_num
    exact Erdos708H97.Proofs.deletion_hinge A m (Erdos708Split.splitThreshold c9 m k) h7 k hk
  have hround := Rounded8.split_hinge_rounding8 A m hm2 hsupp
  have hwin := window_value8 A m x hH'
  have hp_feas : ∀ n, F8 A m n ≤ max (S A n - 1) 0 := fun n => F8_le_max_S A m n hH'
  calc
    Erdos708Split.splitHingeSum (S A) c9 m = Erdos708Split.splitHingeSum (S_0 A m) c9 m := hdel
    _ ≤ rho * LB8 A m := hround
    _ ≤ ∑ n ∈ Icc (x + 1) (x + m), F8 A m n := hwin
    _ ≤ R A x m := sum_le_sum (fun n _ => hp_feas n)

/-- **Erdős 708 world-record formal bound `g(n) ≤ 9 n` for all `n ≥ 1`**
(via 8-mantissa Split-Hinge `c9 = 57389/6400 ≈ 8.96703 < 8.97`). -/
theorem g_le_9 : Erdos708Statement.g_le 9 :=
  Erdos708Split.g_le_9_of_split_hinge c9 (by norm_num [c9]) (by norm_num [c9]) split_hinge9

end
end Erdos708H883Split
