import Erdos708.H883.Split.Retention

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split.Rounded8
noncomputable section
attribute [local instance] Classical.propDecidable

lemma local_rounding_cost8 (A : AtomSystem) (m p k : ℕ) (hm : 2 ≤ m) :
    ∃ (e : ℕ) (v : Option ℕ), p ^ e ∣ k ∧
      ((v = none ∧
        ap A p k * Real.log m ≤ (9 / 8 : ℝ) * bp A m p k * Real.log m +
          (243 / 128 : ℝ) * Real.log (p ^ e : ℕ)) ∨
      (∃ u ∈ Erdos708H883.Knapsack.levels, v = some u ∧
        (Erdos708H883.Knapsack.E u : ℝ) / 720 * Real.log m < Real.log (p ^ e : ℕ) ∧
        ap A p k ≤ (Erdos708H883.Knapsack.succ u : ℝ) / 64)) := by
  have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hb0 := bp_nonneg A m p k
  by_cases hf : 0 < ap A p k
  · obtain ⟨a, ha, hap, hak, hnear, hsucc⟩ := rounded_current_level8 A p k hf
    by_cases hr : (modulus a : ℝ) ≤ (m : ℝ) ^ eta8 (levelHeight A a)
    · have ham : a ∈ retained A m := mem_filter.mpr ⟨ha, hr⟩
      have hbp : (levelValue A a : ℝ) ≤ bp A m p k := by
        exact_mod_cast (Finset.le_sup (f := levelValue A) (mem_filter.mpr ⟨ham, hap, hak⟩) :
          levelValue A a ≤ bpNN A m p k)
      refine ⟨0, none, by simp, Or.inl ⟨rfl, ?_⟩⟩
      simp only [pow_zero, Nat.cast_one, Real.log_one, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right hnear hmlog.le,
        mul_le_mul_of_nonneg_right hbp hmlog.le]
    · have hlog : eta8 (levelHeight A a) * Real.log m < Real.log (modulus a : ℝ) := by
        have hh := Real.log_lt_log (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _)
          (lt_of_not_ge hr)
        rwa [Real.log_rpow (by exact_mod_cast (show 0 < m by omega))] at hh
      by_cases hi : levelHeight A a < 24
      · obtain ⟨humem, _⟩ := levelV_spec (levelHeight A a) hi
        refine ⟨a.2, some (levelV (levelHeight A a)), by simpa only [modulus, hap] using hak, ?_⟩
        refine Or.inr ⟨levelV (levelHeight A a), humem, rfl, ?_, ?_⟩
        · have heta : eta8 (levelHeight A a) =
              (Erdos708H883.Knapsack.E (levelV (levelHeight A a)) : ℝ) / 720 := by
            simp [eta8, hi]
          have he : Real.log (p ^ a.2 : ℕ) = Real.log (modulus a : ℝ) := by simp only [modulus, hap]
          rw [he, ← heta]
          exact hlog
        · have hls := level8_succ_eq (levelHeight A a) hi
          linarith
      · refine ⟨a.2, none, by simpa only [modulus, hap] using hak, Or.inl ⟨rfl, ?_⟩⟩
        have heta : eta8 (levelHeight A a) = 16 * (levelValue A a : ℝ) / 27 := by
          simp [eta8, levelValue, hi]
        have he : Real.log (p ^ a.2 : ℕ) = Real.log (modulus a : ℝ) := by simp only [modulus, hap]
        rw [he]
        have hnearlog := mul_le_mul_of_nonneg_right hnear hmlog.le
        have hb := mul_nonneg hb0 hmlog.le
        rw [heta] at hlog
        have h243 : (9 / 8 : ℝ) * (levelValue A a : ℝ) * Real.log m <
            (243 / 128 : ℝ) * Real.log (modulus a : ℝ) := by linarith
        linarith
  · refine ⟨0, none, by simp, Or.inl ⟨rfl, ?_⟩⟩
    have hf0 : ap A p k ≤ 0 := le_of_not_gt hf
    have hl := mul_nonpos_of_nonpos_of_nonneg hf0 hmlog.le
    simp only [pow_zero, Nat.cast_one, Real.log_one, mul_zero, add_zero]
    exact hl.trans (by positivity)

private lemma rounding_combine (A : AtomSystem) (m k : ℕ) (hm : 2 ≤ m)
    (e : ℕ → ℕ) (v : ℕ → Option ℕ)
    (hspec : ∀ p ∈ primes A,
      ((v p = none ∧
        ap A p k * Real.log m ≤ (9 / 8 : ℝ) * bp A m p k * Real.log m +
          (243 / 128 : ℝ) * Real.log (p ^ e p : ℕ)) ∨
      (∃ u ∈ Erdos708H883.Knapsack.levels, v p = some u ∧
        (Erdos708H883.Knapsack.E u : ℝ) / 720 * Real.log m < Real.log (p ^ e p : ℕ) ∧
        ap A p k ≤ (Erdos708H883.Knapsack.succ u : ℝ) / 64)))
    (W_num : ℕ)
    (hlogs : (∑ p ∈ primes A, Real.log (p ^ e p : ℕ)) ≤ (W_num : ℝ) / 720 * Real.log (m : ℝ))
    (hWpos : 0 < W_num) :
    ∃ l : List ℕ, (∀ u ∈ l, u ∈ Erdos708H883.Knapsack.levels) ∧
      (l.map Erdos708H883.Knapsack.E).sum ≤ W_num - 1 ∧
      S A k ≤ (9 / 8 : ℝ) * B A m k +
        ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
          243 * (W_num - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) / 92160 := by
  classical
  have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  let L := (primes A).filter (fun p => (v p).isSome)
  let N := (primes A) \ L
  let uFn : ℕ → ℕ := fun p => (v p).getD 0
  let l : List ℕ := L.toList.map uFn
  have hl_mem : ∀ u ∈ l, u ∈ Erdos708H883.Knapsack.levels := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hpL : p ∈ L := mem_toList.mp hp
    have hpP : p ∈ primes A := (mem_filter.mp hpL).1
    rcases hspec p hpP with ⟨hnone, _⟩ | ⟨u₀, hu₀, hsome, _, _⟩
    · have hsome' := (mem_filter.mp hpL).2
      rw [hnone] at hsome'; simp at hsome'
    · simpa only [uFn, hsome, Option.getD_some] using hu₀
  have hL_spec : ∀ p ∈ L,
      (Erdos708H883.Knapsack.E (uFn p) : ℝ) / 720 * Real.log m < Real.log (p ^ e p : ℕ) ∧
      ap A p k ≤ (Erdos708H883.Knapsack.succ (uFn p) : ℝ) / 64 := by
    intro p hp
    have hpP : p ∈ primes A := (mem_filter.mp hp).1
    rcases hspec p hpP with ⟨hnone, _⟩ | ⟨u₀, _, hsome, hlog, hsucc⟩
    · have hsome' := (mem_filter.mp hp).2
      rw [hnone] at hsome'; simp at hsome'
    · simpa only [uFn, hsome, Option.getD_some] using And.intro hlog hsucc
  have hN_spec : ∀ p ∈ N,
      ap A p k * Real.log m ≤ (9 / 8 : ℝ) * bp A m p k * Real.log m +
        (243 / 128 : ℝ) * Real.log (p ^ e p : ℕ) := by
    intro p hp
    have hmem := mem_sdiff.mp hp
    have hnotL : (v p).isSome = false := by
      by_contra hh
      have : (v p).isSome = true := by cases hvp : v p <;> simp_all
      exact hmem.2 (mem_filter.mpr ⟨hmem.1, this⟩)
    rcases hspec p hmem.1 with ⟨_, hcost⟩ | ⟨u₀, _, hsome, _⟩
    · exact hcost
    · rw [hsome] at hnotL; simp at hnotL
  have hE_sum_eq : (l.map Erdos708H883.Knapsack.E).sum =
      ∑ p ∈ L, Erdos708H883.Knapsack.E (uFn p) := by
    dsimp [l]
    rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList L), Finset.toList_toFinset]
    simp
  have hsucc_sum_eq : (l.map Erdos708H883.Knapsack.succ).sum =
      ∑ p ∈ L, Erdos708H883.Knapsack.succ (uFn p) := by
    dsimp [l]
    rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList L), Finset.toList_toFinset]
    simp
  have hlog_split : (∑ p ∈ L, Real.log (p ^ e p : ℕ)) +
      (∑ p ∈ N, Real.log (p ^ e p : ℕ)) = ∑ p ∈ primes A, Real.log (p ^ e p : ℕ) := by
    dsimp [N]
    rw [add_comm]
    exact sum_sdiff (filter_subset _ _)
  have hw_bound : (l.map Erdos708H883.Knapsack.E).sum ≤ W_num - 1 := by
    by_cases hLne : L.Nonempty
    · have hlt : (((l.map Erdos708H883.Knapsack.E).sum : ℝ) / 720) * Real.log m <
          ∑ p ∈ L, Real.log (p ^ e p : ℕ) := by
        rw [hE_sum_eq, Nat.cast_sum, sum_div, sum_mul]
        exact sum_lt_sum (fun p hp => (hL_spec p hp).1.le)
          (by obtain ⟨p, hp⟩ := hLne; exact ⟨p, hp, (hL_spec p hp).1⟩)
      have hnon : 0 ≤ ∑ p ∈ N, Real.log (p ^ e p : ℕ) :=
        sum_nonneg (fun _ _ => Real.log_natCast_nonneg _)
      have hwR : (((l.map Erdos708H883.Knapsack.E).sum : ℝ) / 720) * Real.log m <
          (W_num : ℝ) / 720 * Real.log m := by linarith
      have hwR2 : ((l.map Erdos708H883.Knapsack.E).sum : ℝ) / 720 < (W_num : ℝ) / 720 :=
        (mul_lt_mul_iff_left₀ hmlog).mp hwR
      have hwNat : (l.map Erdos708H883.Knapsack.E).sum < W_num := by
        have : ((l.map Erdos708H883.Knapsack.E).sum : ℝ) < (W_num : ℝ) := by linarith
        exact_mod_cast this
      omega
    · have hL0 : L = ∅ := not_nonempty_iff_eq_empty.mp hLne
      have hw0 : (l.map Erdos708H883.Knapsack.E).sum = 0 := by rw [hE_sum_eq, hL0, sum_empty]
      rw [hw0]; omega
  have hL_ap : (∑ p ∈ L, ap A p k) * Real.log m ≤
      ((l.map Erdos708H883.Knapsack.succ).sum : ℝ) / 64 * Real.log m := by
    apply mul_le_mul_of_nonneg_right _ hmlog.le
    rw [hsucc_sum_eq, Nat.cast_sum, sum_div]
    exact sum_le_sum (fun p hp => (hL_spec p hp).2)
  have hlogL_ge : ((l.map Erdos708H883.Knapsack.E).sum : ℝ) / 720 * Real.log m ≤
      ∑ p ∈ L, Real.log (p ^ e p : ℕ) := by
    rw [hE_sum_eq, Nat.cast_sum, sum_div, sum_mul]
    exact sum_le_sum (fun p hp => (hL_spec p hp).1.le)
  have hlogN_le : ∑ p ∈ N, Real.log (p ^ e p : ℕ) ≤
      ((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) / 720 * Real.log m := by
    have hsub_cast : ((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) =
        (W_num : ℝ) - ((l.map Erdos708H883.Knapsack.E).sum : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub_cast]
    linarith
  have hN_ap : (∑ p ∈ N, ap A p k) * Real.log m ≤
      (9 / 8 : ℝ) * B A m k * Real.log m +
        (243 / 128 : ℝ) * (((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) / 720 * Real.log m) := by
    calc
      (∑ p ∈ N, ap A p k) * Real.log m = ∑ p ∈ N, ap A p k * Real.log m := sum_mul ..
      _ ≤ ∑ p ∈ N, ((9 / 8 : ℝ) * bp A m p k * Real.log m +
          (243 / 128 : ℝ) * Real.log (p ^ e p : ℕ)) := sum_le_sum hN_spec
      _ = (9 / 8 : ℝ) * (∑ p ∈ N, bp A m p k) * Real.log m +
          (243 / 128 : ℝ) * (∑ p ∈ N, Real.log (p ^ e p : ℕ)) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
      _ ≤ (9 / 8 : ℝ) * B A m k * Real.log m +
          (243 / 128 : ℝ) * (((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) / 720 * Real.log m) := by
        have hbp_sub : ∑ p ∈ N, bp A m p k ≤ B A m k :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => bp_nonneg A m p k)
        have hm1 : (9 / 8 : ℝ) * (∑ p ∈ N, bp A m p k) * Real.log m ≤
            (9 / 8 : ℝ) * B A m k * Real.log m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp_sub (by norm_num)) hmlog.le
        have hm2 : (243 / 128 : ℝ) * (∑ p ∈ N, Real.log (p ^ e p : ℕ)) ≤
            (243 / 128 : ℝ) * (((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) / 720 * Real.log m) :=
          mul_le_mul_of_nonneg_left hlogN_le (by norm_num : (0 : ℝ) ≤ 243 / 128)
        exact add_le_add hm1 hm2
  have hS_split : S A k = (∑ p ∈ L, ap A p k) + ∑ p ∈ N, ap A p k := by
    rw [← sum_ap_eq_S]
    dsimp [N]
    rw [add_comm]
    exact (sum_sdiff (filter_subset _ _)).symm
  have hS_log : S A k * Real.log m ≤
      ((9 / 8 : ℝ) * B A m k +
        ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
          243 * (W_num - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) / 92160) * Real.log m := by
    have hr1 : S A k * Real.log m = (∑ p ∈ L, ap A p k) * Real.log m + (∑ p ∈ N, ap A p k) * Real.log m := by
      rw [hS_split, add_mul]
    have hcomb : ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
          243 * (W_num - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) / 92160 =
        ((l.map Erdos708H883.Knapsack.succ).sum : ℝ) / 64 +
        (243 / 128 : ℝ) * (((W_num - (l.map Erdos708H883.Knapsack.E).sum : ℕ) : ℝ) / 720) := by
      push_cast
      ring
    rw [hcomb]
    nlinarith
  exact ⟨l, hl_mem, hw_bound, (mul_le_mul_iff_left₀ hmlog).mp hS_log⟩

lemma S_le_rounded8 (A : AtomSystem) (m k : ℕ) (hm : 2 ≤ m)
    (hk : 0 < k) (hkm : k ≤ m) : S A k ≤ (9 / 8 : ℝ) * B A m k + D0 := by
  classical
  choose e v hv using (fun p => local_rounding_cost8 A m p k hm)
  have hprime (p : ℕ) (hp : p ∈ primes A) : Nat.Prime p := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact (A.prime_of_mem a ha).1
  have hprod : (∏ p ∈ primes A, p ^ e p) ∣ k := by
    apply prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes (e p) (e q) (hprime p hp) (hprime q hq) hpq)
    · intro p _; exact (hv p).1
  have hprodpos := Nat.pos_of_dvd_of_pos hprod hk
  have hprodle := Nat.le_of_dvd hk hprod
  have hlogs : (∑ p ∈ primes A, Real.log (p ^ e p : ℕ)) ≤ (720 : ℝ) / 720 * Real.log (m : ℝ) := by
    calc
      _ = Real.log (∏ p ∈ primes A, ((p ^ e p : ℕ) : ℝ)) := by
        symm; exact Real.log_prod (fun p hp => by exact_mod_cast (pow_pos (hprime p hp).pos (e p)).ne')
      _ = Real.log ((∏ p ∈ primes A, p ^ e p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (by exact_mod_cast hprodpos) (by exact_mod_cast hprodle)
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkm)
      _ = (720 : ℝ) / 720 * Real.log (m : ℝ) := by ring
  obtain ⟨l, hl, hs, hbound⟩ := rounding_combine A m k hm e v (fun p _ => (hv p).2) 720 hlogs (by omega)
  have hkn := Erdos708H883.Knapsack.rounding_knapsack l hl (by omega)
  have hknR : ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
      243 * (720 - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) / 92160 ≤ D0 := by
    have hh : ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
        243 * (720 - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) ≤ 259272 := by exact_mod_cast hkn
    have hd : (259272 : ℝ) / 92160 = D0 := by norm_num [D0]
    linarith
  linarith

lemma S_le_rounded8_half (A : AtomSystem) (m k : ℕ) (hm : 2 ≤ m)
    (hk : 0 < k) (hkm : k ≤ m)
    (hsupp : ∀ a ∈ A.atoms, a.1 ≤ Nat.sqrt m)
    (hbig : Erdos708Split.hasLargePrime m k) :
    S A k ≤ (9 / 8 : ℝ) * B A m k + D1 := by
  classical
  obtain ⟨q, hqp, hqs, hqd⟩ := hbig
  let k' := k / q
  have hkq : k = q * k' := (Nat.mul_div_cancel' hqd).symm
  have hk'_pos : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk hqd) hqp.pos
  have hk'_le : k' ≤ Nat.sqrt m := by
    by_contra hlt
    have h1 : Nat.sqrt m + 1 ≤ k' := by omega
    have h2 : Nat.sqrt m + 1 ≤ q := by omega
    have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ q * k' := Nat.mul_le_mul h2 h1
    rw [← hkq] at hmul
    have hsq : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
    omega
  choose e v hv using (fun p => local_rounding_cost8 A m p k hm)
  have hprime (p : ℕ) (hp : p ∈ primes A) : Nat.Prime p := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact (A.prime_of_mem a ha).1
  have hp_le (p : ℕ) (hp : p ∈ primes A) : p ≤ Nat.sqrt m := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hsupp a ha
  have hdvd_k' (p : ℕ) (hp : p ∈ primes A) : p ^ e p ∣ k' := by
    have hne : p ≠ q := by have := hp_le p hp; omega
    have hcop : (p ^ e p).Coprime q :=
      Nat.Coprime.pow_left (e p) ((Nat.coprime_primes (hprime p hp) hqp).mpr hne)
    have hd : p ^ e p ∣ q * k' := hkq ▸ (hv p).1
    exact hcop.dvd_of_dvd_mul_left hd
  have hprod : (∏ p ∈ primes A, p ^ e p) ∣ k' := by
    apply prod_dvd_of_isRelPrime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes (e p) (e q') (hprime p hp) (hprime q' hq') hpq)
    · exact hdvd_k'
  have hprodpos := Nat.pos_of_dvd_of_pos hprod hk'_pos
  have hprodle : (∏ p ∈ primes A, p ^ e p) ≤ k' := Nat.le_of_dvd hk'_pos hprod
  have hsq_le : k' * k' ≤ m := (Nat.mul_le_mul hk'_le hk'_le).trans (Nat.sqrt_le m)
  have hlogs : (∑ p ∈ primes A, Real.log (p ^ e p : ℕ)) ≤ (360 : ℝ) / 720 * Real.log (m : ℝ) := by
    have hlog_k' : (∑ p ∈ primes A, Real.log (p ^ e p : ℕ)) ≤ Real.log (k' : ℝ) := by
      calc
        _ = Real.log (∏ p ∈ primes A, ((p ^ e p : ℕ) : ℝ)) := by
          symm; exact Real.log_prod (fun p hp => by exact_mod_cast (pow_pos (hprime p hp).pos (e p)).ne')
        _ = Real.log ((∏ p ∈ primes A, p ^ e p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ Real.log (k' : ℝ) := Real.log_le_log (by exact_mod_cast hprodpos) (by exact_mod_cast hprodle)
    have hlog_sq : 2 * Real.log (k' : ℝ) ≤ Real.log (m : ℝ) := by
      have hk'_R : (0 : ℝ) < k' := by exact_mod_cast hk'_pos
      have h1 : 2 * Real.log (k' : ℝ) = Real.log ((k' * k' : ℕ) : ℝ) := by
        push_cast; rw [← pow_two, Real.log_pow]; ring
      have h2 : Real.log ((k' * k' : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast (Nat.mul_pos hk'_pos hk'_pos)) (by exact_mod_cast hsq_le)
      linarith
    linarith
  obtain ⟨l, hl, hs, hbound⟩ := rounding_combine A m k hm e v (fun p _ => (hv p).2) 360 hlogs (by omega)
  have hkn := Erdos708H883.HalfKnapsack.rounding_knapsack_half l hl (by omega)
  have hknR : ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
      243 * (360 - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) / 92160 ≤ D1 := by
    have hh : ((1440 * (l.map Erdos708H883.Knapsack.succ).sum +
        243 * (360 - (l.map Erdos708H883.Knapsack.E).sum) : ℕ) : ℝ) ≤ 123912 := by exact_mod_cast hkn
    have hd : (123912 : ℝ) / 92160 = D1 := by norm_num [D1]
    linarith
  linarith

end

lemma split_hinge_rounding8 (A : AtomSystem) (m : ℕ) (hm : 2 ≤ m)
    (hsupp : ∀ a ∈ A.atoms, a.1 ≤ Nat.sqrt m) :
    Erdos708Split.splitHingeSum (S_0 A m) c9 m ≤ rho * LB8 A m := by
  have hsupp0 : ∀ a ∈ (small A m).atoms, a.1 ≤ Nat.sqrt m := by
    intro a ha
    simp only [small, Erdos708H17.restrict, mem_filter] at ha
    exact hsupp a ha.1
  simp only [Erdos708Split.splitHingeSum, LB8, hingeSum, zero_add, mul_sum]
  apply sum_le_sum
  intro k hk
  have hk1 : 0 < k := (mem_Icc.mp hk).1
  have hkm : k ≤ m := (mem_Icc.mp hk).2
  by_cases hbig : Erdos708Split.hasLargePrime m k
  · have hth : Erdos708Split.splitThreshold c9 m k = c9 - 1 := by
      simp [Erdos708Split.splitThreshold, hbig]
    rw [hth]
    have hh := S_le_rounded8_half (small A m) m k hm hk1 hkm hsupp0 hbig
    change S_0 A m k ≤ (9 / 8 : ℝ) * B8 A m k + D1 at hh
    apply max_le
    · norm_num [rho, D1, T, c9] at hh ⊢
      have hz : B8 A m k - 547 / 100 ≤ max (B8 A m k - 547 / 100) 0 := le_max_left _ _
      linarith
    · exact mul_nonneg (by norm_num [rho]) (le_max_right _ _)
  · have hth : Erdos708Split.splitThreshold c9 m k = c9 := by
      simp [Erdos708Split.splitThreshold, hbig]
    rw [hth]
    have hh := S_le_rounded8 (small A m) m k hm hk1 hkm
    change S_0 A m k ≤ (9 / 8 : ℝ) * B8 A m k + D0 at hh
    apply max_le
    · norm_num [rho, D0, T, c9] at hh ⊢
      have hz : B8 A m k - 547 / 100 ≤ max (B8 A m k - 547 / 100) 0 := le_max_left _ _
      linarith
    · exact mul_nonneg (by norm_num [rho]) (le_max_right _ _)

end Erdos708H883Split.Rounded8
