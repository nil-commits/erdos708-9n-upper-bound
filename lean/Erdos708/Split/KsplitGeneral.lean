import Erdos708.H17.Chain19.Packing

open Finset BigOperators
namespace Erdos708Split
open Erdos708H17Chain Erdos708H17Chain.Proofs Erdos708H17Chain.Chain19

/-- General `k`-bin atom-packing lemma: `P² ≤ C^(k+1)` packs atoms of size `(1, C]` into `k` bins
of product `≤ C`. -/
lemma k_bin_packing {ι : Type*} [DecidableEq ι] (k : ℕ) (hk : 1 ≤ k)
    (s : Finset ι) (q : ι → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hq : ∀ i ∈ s, 1 < q i ∧ q i ≤ C)
    (hP : (∏ i ∈ s, q i) ^ 2 ≤ C ^ (k + 1)) :
    ∃ f : Fin k → Finset ι,
      (∀ r, f r ⊆ s) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (f r₁) (f r₂)) ∧
      (Finset.univ.biUnion f = s) ∧
      (∀ r, (∏ i ∈ f r, q i) ≤ C) := by
  classical
  induction k, hk using Nat.le_induction generalizing s with
  | base =>
    let P := ∏ i ∈ s, q i
    have hP0 : 0 ≤ P := prod_nonneg (fun i hi => zero_le_one.trans (hq i hi).1.le)
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hPC : P ≤ C := by
      change P ^ 2 ≤ C ^ 2 at hP
      nlinarith
    refine ⟨fun _ => s, fun _ => subset_rfl, ?_, ?_, ?_⟩
    · intro r₁ r₂ hne
      exact False.elim (hne (Subsingleton.elim r₁ r₂))
    · ext x
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨0, by omega⟩, hx⟩⟩
    · intro r
      exact hPC
  | succ k hk ih =>
    let P := ∏ i ∈ s, q i
    have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
    by_cases hsmall : P ≤ C
    · refine ⟨Fin.cons s (fun _ => ∅), ?_, ?_, ?_, ?_⟩
      · intro r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
        · exact subset_rfl
        · exact empty_subset _
      · intro r₁ r₂ hne
        rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨j₂, rfl⟩
        · exact False.elim (hne rfl)
        · simp [Fin.cons]
        · simp [Fin.cons]
        · simp [Fin.cons]
      · ext x
        simp only [mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨r, hr⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · simpa [Fin.cons] using hr
          · simp [Fin.cons] at hr
        · intro hx
          exact ⟨0, by simpa [Fin.cons] using hx⟩
      · intro r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
        · simpa [Fin.cons] using hsmall
        · simpa [Fin.cons] using hC
    · have hC1 : 1 < C := by
        by_contra hle
        have hCe : C = 1 := le_antisymm (le_of_not_gt hle) hC
        have hP0 : 0 ≤ P := prod_nonneg (fun i hi => zero_le_one.trans (hq i hi).1.le)
        have hP1 : P ^ 2 ≤ 1 := by simpa [hCe] using hP
        have hPle1 : P ≤ 1 := by nlinarith
        exact hsmall (hPle1.trans_eq hCe.symm)
      have hroot : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCp
      have hroot2 := Real.sq_sqrt hCp.le
      have hrootC : Real.sqrt C ≤ C := by nlinarith
      have ht : 1 < Real.sqrt C := by nlinarith
      have hchoose : ∃ u ⊆ s, Real.sqrt C ≤ ∏ i ∈ u, q i ∧ (∏ i ∈ u, q i) ≤ C := by
        by_cases hbig : ∃ i ∈ s, Real.sqrt C < q i
        · obtain ⟨i, hi, hlarge⟩ := hbig
          exact ⟨{i}, singleton_subset_iff.mpr hi, by simpa using hlarge.le, by simpa using (hq i hi).2⟩
        · obtain ⟨u, hu, hlo, hhi⟩ := product_crossing s q (Real.sqrt C) (Real.sqrt C) ht hroot
            (fun i hi => ⟨(hq i hi).1.le, le_of_not_gt (fun h => hbig ⟨i, hi, h⟩)⟩)
            (hrootC.trans (le_of_not_ge hsmall))
          exact ⟨u, hu, hlo, by nlinarith⟩
      obtain ⟨u, hu, hlo, hhi⟩ := hchoose
      let U := ∏ i ∈ u, q i
      let R := ∏ i ∈ s \ u, q i
      have hid : R * U = P := prod_sdiff hu
      have hU2 : C ≤ U ^ 2 := by dsimp [U]; nlinarith
      have hrest : R ^ 2 ≤ C ^ (k + 1) := by
        have hR2C : R ^ 2 * C ≤ C ^ (k + 1) * C := by
          calc
            R ^ 2 * C ≤ R ^ 2 * U ^ 2 := mul_le_mul_of_nonneg_left hU2 (sq_nonneg R)
            _ = P ^ 2 := by rw [← mul_pow, hid]
            _ ≤ C ^ (k + 1 + 1) := hP
            _ = C ^ (k + 1) * C := by ring
        exact (mul_le_mul_iff_left₀ hCp).mp hR2C
      obtain ⟨g, hg_sub, hg_disj, hg_union, hg_prod⟩ := ih (s \ u)
        (fun i hi => hq i (mem_sdiff.mp hi).1) hrest
      refine ⟨Fin.cons u g, ?_, ?_, ?_, ?_⟩
      · intro r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
        · simpa [Fin.cons] using hu
        · simpa [Fin.cons] using (hg_sub j).trans sdiff_subset
      · intro r₁ r₂ hne
        rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨j₂, rfl⟩
        · exact False.elim (hne rfl)
        · simpa [Fin.cons] using disjoint_sdiff_self_right.mono_right (hg_sub j₂)
        · simpa [Fin.cons] using (disjoint_sdiff_self_right.mono_right (hg_sub j₁)).symm
        · exact hg_disj j₁ j₂ (fun heq => hne (congrArg Fin.succ heq))
      · ext x
        simp only [mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨r, hr⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · exact hu (by simpa [Fin.cons] using hr)
          · exact sdiff_subset (hg_sub j (by simpa [Fin.cons] using hr))
        · intro hx
          by_cases hxu : x ∈ u
          · exact ⟨0, by simpa [Fin.cons] using hxu⟩
          · have hxs : x ∈ s \ u := mem_sdiff.mpr ⟨hx, hxu⟩
            rw [← hg_union, mem_biUnion] at hxs
            obtain ⟨j, _, hj⟩ := hxs
            exact ⟨j.succ, by simpa [Fin.cons] using hj⟩
      · intro r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
        · simpa [Fin.cons] using hhi
        · simpa [Fin.cons] using hg_prod j

/-- At `m^(k-1) ≥ H^(k+1)`, `a ≤ m` splits into `k` factors, each `≤ m/H` or a full prime power. -/
lemma split_integer_k (k a H m : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ham : a ≤ m)
    (hH : 1 ≤ H) (hm : H ^ (k + 1) ≤ m ^ (k - 1)) :
    ∃ (d : Fin k → ℕ) (p : Fin k → ℕ),
      (∏ r : Fin k, d r) = a ∧
      (∀ r, 0 < d r) ∧
      (∀ r, d r * H ≤ m ∨
        ((p r).Prime ∧ d r = (p r) ^ a.factorization (p r) ∧
          ∀ r', r' ≠ r → ¬ (d r' * H ≤ m) → p r' ≠ p r)) := by
  classical
  let C : ℝ := (m : ℝ) / H
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hmr : (0 : ℝ) < m := by exact_mod_cast (ha.trans_le ham)
  have hHM : (H : ℝ) ^ (k + 1) ≤ m ^ (k - 1) := by exact_mod_cast hm
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHk : (H : ℝ) ^ (k - 1) ≤ m ^ (k - 1) := by
    have hpow : (H : ℝ) ^ (k - 1) ≤ (H : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ hH1 (by omega)
    exact hpow.trans hHM
  have hHm : H ≤ m := by
    have hpow : H ^ (k - 1) ≤ m ^ (k - 1) := by exact_mod_cast hHk
    exact (Nat.pow_le_pow_iff_left (by omega : k - 1 ≠ 0)).mp hpow
  have hC : 1 ≤ C := by
    apply (le_div_iff₀ hHr).mpr
    have : (H : ℝ) ≤ m := by exact_mod_cast hHm
    linarith
  have hCk : (m : ℝ) ^ 2 ≤ C ^ (k + 1) := by
    dsimp [C]
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hHr (k + 1))).mpr
    have hk2 : 2 + (k - 1) = k + 1 := by omega
    calc
      (m : ℝ) ^ 2 * (H : ℝ) ^ (k + 1) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hHM (sq_nonneg _)
      _ = (m : ℝ) ^ (2 + (k - 1)) := (pow_add (m : ℝ) 2 (k - 1)).symm
      _ = (m : ℝ) ^ (k + 1) := by rw [hk2]
  let q : ℕ → ℕ := fun r => r ^ a.factorization r
  have hprod : (∏ r ∈ a.primeFactors, q r) = a := (Nat.prod_primeFactors_pow_factorization ha.ne').symm
  have hqpos : ∀ r ∈ a.primeFactors, 1 < q r := by
    intro r hr
    have hprime := Nat.prime_of_mem_primeFactors hr
    have he := hprime.factorization_pos_of_dvd ha.ne' (Nat.dvd_of_mem_primeFactors hr)
    exact Nat.one_lt_pow (by omega) hprime.one_lt
  let big : Finset ℕ := a.primeFactors.filter (fun r => C < (q r : ℝ))
  let small : Finset ℕ := a.primeFactors \ big
  let j := big.card
  have hbig_dvd : (∏ r ∈ big, q r) ∣ a := by
    rw [← hprod]
    exact prod_dvd_prod_of_subset big a.primeFactors q (filter_subset _ _)
  have hbig_le : (∏ r ∈ big, (q r : ℝ)) ≤ m := by
    have hh : ∏ r ∈ big, q r ≤ m := (Nat.le_of_dvd ha hbig_dvd).trans ham
    exact_mod_cast hh
  have hj_lt : j < k := by
    by_cases hj0 : j = 0
    · omega
    · have hne : big.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hj0)
      have hC1 : 1 < C := by
        by_contra hle
        have hCe : C = 1 := le_antisymm (le_of_not_gt hle) hC
        have hm1 : m = 1 := by
          have : (m : ℝ) ^ 2 ≤ 1 := by simpa [hCe] using hCk
          have : (m : ℝ) ≤ 1 := by nlinarith
          exact le_antisymm (by exact_mod_cast this) (by omega)
        have ha1 : a = 1 := by omega
        subst ha1
        simp [big] at hne
      have hCprod : C ^ j < ∏ r ∈ big, (q r : ℝ) := by
        have hCj : C ^ j = ∏ _r ∈ big, C := by simp [j]
        rw [hCj]
        exact Finset.prod_lt_prod_of_nonempty (fun _ _ => lt_of_lt_of_le zero_lt_one hC)
          (fun r hr => (mem_filter.mp hr).2) hne
      have hC2j : C ^ (2 * j) < C ^ (k + 1) := by
        have hsq : C ^ (2 * j) = (C ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
        have hCjp : 0 ≤ C ^ j := pow_nonneg (zero_le_one.trans hC) j
        have hlt_sq : (C ^ j) ^ 2 < (∏ r ∈ big, (q r : ℝ)) ^ 2 := by nlinarith
        have hprod_sq : (∏ r ∈ big, (q r : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          have h0 : 0 ≤ ∏ r ∈ big, (q r : ℝ) := prod_nonneg (fun _ _ => by positivity)
          nlinarith
        linarith [hsq, hCk]
      have hpow_lt := (pow_lt_pow_iff_right₀ hC1).mp hC2j
      omega
  have hsmall_bound : (∏ r ∈ small, (q r : ℝ)) ^ 2 ≤ C ^ ((k - j) + 1) := by
    have hsplit : (∏ r ∈ small, (q r : ℝ)) * (∏ r ∈ big, (q r : ℝ)) = a := by
      have hh := prod_sdiff (f := q) (filter_subset (fun r => C < (q r : ℝ)) a.primeFactors)
      exact_mod_cast (hh.trans hprod)
    have hCj : C ^ j ≤ ∏ r ∈ big, (q r : ℝ) := by
      rw [show C ^ j = ∏ _r ∈ big, C by simp [j]]
      exact prod_le_prod (fun _ _ => zero_le_one.trans hC) (fun r hr => (mem_filter.mp hr).2.le)
    have hR0 : 0 ≤ ∏ r ∈ small, (q r : ℝ) := prod_nonneg (fun _ _ => by positivity)
    have hCj0 : 0 ≤ C ^ j := pow_nonneg (zero_le_one.trans hC) j
    have haR : (a : ℝ) ≤ m := by exact_mod_cast ham
    have hmul : (∏ r ∈ small, (q r : ℝ)) * C ^ j ≤ m := by
      calc
        (∏ r ∈ small, (q r : ℝ)) * C ^ j ≤ (∏ r ∈ small, (q r : ℝ)) * (∏ r ∈ big, (q r : ℝ)) :=
          mul_le_mul_of_nonneg_left hCj hR0
        _ = a := hsplit
        _ ≤ m := haR
    have hmul_sq : (∏ r ∈ small, (q r : ℝ)) ^ 2 * C ^ (2 * j) ≤ C ^ (k + 1) := by
      have hsq : ((∏ r ∈ small, (q r : ℝ)) * C ^ j) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hR0 hCj0) hmul 2
      calc
        (∏ r ∈ small, (q r : ℝ)) ^ 2 * C ^ (2 * j) = ((∏ r ∈ small, (q r : ℝ)) * C ^ j) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm 2 j]
        _ ≤ (m : ℝ) ^ 2 := hsq
        _ ≤ C ^ (k + 1) := hCk
    have hCpos : 0 < C ^ (2 * j) := pow_pos (lt_of_lt_of_le zero_lt_one hC) (2 * j)
    have hle_exp : C ^ (k + 1) ≤ C ^ ((k - j) + 1) * C ^ (2 * j) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hC (by omega)
    exact (mul_le_mul_iff_left₀ hCpos).mp (hmul_sq.trans hle_exp)
  have hsmall_q : ∀ r ∈ small, 1 < (q r : ℝ) ∧ (q r : ℝ) ≤ C := by
    intro r hr
    have hmem := mem_sdiff.mp hr
    refine ⟨by exact_mod_cast hqpos r hmem.1, ?_⟩
    exact le_of_not_gt (fun h => hmem.2 (mem_filter.mpr ⟨hmem.1, h⟩))
  obtain ⟨bins, hbins_sub, hbins_disj, hbins_union, hbins_prod⟩ :=
    k_bin_packing (k - j) (by omega) small (fun r => (q r : ℝ)) C hC hsmall_q hsmall_bound
  let eBig : Fin j ≃ big := (Fintype.equivFinOfCardEq (Fintype.card_coe big : Fintype.card big = j)).symm
  let d : Fin k → ℕ := fun r =>
    if h : r.val < j then q (eBig ⟨r.val, h⟩).val
    else ∏ x ∈ bins ⟨r.val - j, by omega⟩, q x
  let p : Fin k → ℕ := fun r =>
    if h : r.val < j then (eBig ⟨r.val, h⟩).val else 2
  refine ⟨d, p, ?_, ?_, ?_⟩
  · have hsum : (∏ r : Fin k, d r) =
        (∏ r : Fin j, q (eBig r).val) *
        (∏ r : Fin (k - j), ∏ x ∈ bins r, q x) := by
      let e : Fin k ≃ Fin j ⊕ Fin (k - j) :=
        { toFun := fun r => if h : r.val < j then Sum.inl ⟨r.val, h⟩
            else Sum.inr ⟨r.val - j, by omega⟩
          invFun := Sum.elim (fun r => ⟨r.val, by omega⟩) (fun r => ⟨j + r.val, by omega⟩)
          left_inv := fun r => by
            dsimp
            split_ifs with h
            · ext; rfl
            · ext; dsimp; omega
          right_inv := fun r => by
            rcases r with r | r
            · dsimp; rw [dite_eq_left r.isLt]
            · dsimp; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp; omega }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
      congr 1
      · apply prod_congr rfl
        intro r _
        simp [e, d, r.isLt]
      · apply prod_congr rfl
        intro r _
        simp [e, d]
    rw [hsum]
    have h1 : (∏ r : Fin j, q (eBig r).val) = ∏ x ∈ big, q x := by
      rw [Equiv.prod_comp eBig (fun x : big => q x.val)]
      exact prod_coe_sort big q
    have h2 : (∏ r : Fin (k - j), ∏ x ∈ bins r, q x) = ∏ x ∈ small, q x := by
      rw [← prod_biUnion]
      · rw [hbins_union]
      · intro r₁ _ r₂ _ hne
        exact hbins_disj r₁ r₂ hne
    rw [h1, h2, mul_comm, prod_sdiff (filter_subset _ _), hprod]
  · intro r
    dsimp [d]
    split_ifs with h
    · exact Nat.zero_lt_one.trans (hqpos _ (mem_filter.mp (eBig ⟨r.val, h⟩).property).1)
    · exact prod_pos (fun x hx => Nat.zero_lt_one.trans (hqpos _ (mem_sdiff.mp (hbins_sub _ hx)).1))
  · intro r
    by_cases hr : r.val < j
    · right
      have hpr_mem : (eBig ⟨r.val, hr⟩).val ∈ a.primeFactors :=
        (mem_filter.mp (eBig ⟨r.val, hr⟩).property).1
      refine ⟨by simpa [p, hr] using Nat.prime_of_mem_primeFactors hpr_mem, ?_, ?_⟩
      · simp [d, p, hr, q]
      · intro r' hne hnot
        by_cases hr' : r'.val < j
        · dsimp [p]
          rw [dite_eq_left hr, dite_eq_left hr']
          intro hpeq
          have hinj : (⟨r'.val, hr'⟩ : Fin j) = ⟨r.val, hr⟩ := eBig.injective (Subtype.ext hpeq)
          have hval : r'.val = r.val := congrArg (Fin.val : Fin j → ℕ) hinj
          exact hne (Fin.ext hval)
        · have heq : d r' = ∏ x ∈ bins ⟨r'.val - j, by omega⟩, q x := by simp [d, hr']
          have hsmall_r' : (d r' : ℝ) ≤ C := by
            rw [heq]; simpa using hbins_prod ⟨r'.val - j, by omega⟩
          exact False.elim (hnot (by exact_mod_cast (le_div_iff₀ hHr).mp hsmall_r'))
    · left
      have heq : d r = ∏ x ∈ bins ⟨r.val - j, by omega⟩, q x := by simp [d, hr]
      have hsmall_r : (d r : ℝ) ≤ C := by
        rw [heq]; simpa using hbins_prod ⟨r.val - j, by omega⟩
      exact_mod_cast (le_div_iff₀ hHr).mp hsmall_r

/-- General `k`-split theorem: `m^(k-1) ≥ (k n)^(k+1)` implies `g(A, x) ≤ k n`. -/
theorem ksplit_general (k : ℕ) (hk : 2 ≤ k) (D : Problem)
    (hm : (k * D.n) ^ (k + 1) ≤ D.m ^ (k - 1)) :
    ∃ B : Finset ℕ, Covers D B ∧ B.card ≤ k * D.n := by
  classical
  have hn : 0 < D.n := card_pos.mpr D.nonempty
  let H := k * D.n
  have hH : 1 ≤ H := by dsimp [H]; nlinarith
  have hmH : H ^ (k + 1) ≤ D.m ^ (k - 1) := hm
  have hs (a : D.A) := split_integer_k k a.val H D.m hk
    (by have := D.two_le a.val a.property; omega) (le_max' _ _ a.property) hH hmH
  choose d p hprod hdpos hcase using hs
  have hpick (a : D.A) (r : Fin k) :
      ∃ q' : ℕ, q'.Prime ∧
        (d a r * H ≤ D.m ∨
          (q' = p a r ∧ d a r = q' ^ a.val.factorization q' ∧
            ∀ r', r' ≠ r → ¬ (d a r' * H ≤ D.m) → p a r' ≠ q')) := by
    rcases hcase a r with h | ⟨hp, hq, huniq⟩
    · exact ⟨2, Nat.prime_two, Or.inl h⟩
    · exact ⟨p a r, hp, Or.inr ⟨rfl, hq, huniq⟩⟩
  choose p' hp' hdp' using hpick
  let tr (pr : ℕ) (hpr : pr.Prime) : D.A → ℕ := Classical.choose (prime_transport D pr hpr)
  have htr (pr : ℕ) (hpr : pr.Prime) : Function.Injective (tr pr hpr) ∧
      ∀ a : D.A, tr pr hpr a ∈ D.interval ∧ pr ^ a.val.factorization pr ∣ tr pr hpr a :=
    Classical.choose_spec (prime_transport D pr hpr)
  let q : D.A × Fin k → ℕ := fun ar => d ar.1 ar.2
  let f : D.A × Fin k → ℕ := fun ar => tr (p' ar.1 ar.2) (hp' ar.1 ar.2) ar.1
  let Lg : Finset (D.A × Fin k) := univ.filter (fun i => ¬ q i * H ≤ D.m)
  have hLg (i : D.A × Fin k) : i ∈ Lg ↔ ¬ q i * H ≤ D.m := by simp [Lg]
  have hd (i : D.A × Fin k) (hi : i ∈ Lg) :
      q i = (p' i.1 i.2) ^ i.1.val.factorization (p' i.1 i.2) ∧
      (p' i.1 i.2 = p i.1 i.2) ∧
      (∀ r', r' ≠ i.2 → ¬ (d i.1 r' * H ≤ D.m) → p i.1 r' ≠ p i.1 i.2) := by
    have hh := (hdp' i.1 i.2).resolve_left ((hLg i).mp hi)
    exact ⟨hh.2.1, hh.1, fun r' hne hnot => hh.1 ▸ hh.2.2 r' hne hnot⟩
  have hlarge : ∀ i ∈ Lg, f i ∈ Icc (D.x + 1) (D.x + D.m) ∧ q i ∣ f i := by
    intro i hi
    have hh := (htr (p' i.1 i.2) (hp' i.1 i.2)).2 i.1
    exact ⟨hh.1, by simpa only [(hd i hi).1] using hh.2⟩
  have hcop : ∀ i ∈ Lg, ∀ j ∈ Lg, i ≠ j → f i = f j → (q i).Coprime (q j) := by
    intro i hi j hj hne heq
    rw [(hd i hi).1, (hd j hj).1]
    apply Nat.coprime_pow_primes _ _ (hp' i.1 i.2) (hp' j.1 j.2)
    intro hab
    have hsub : (⟨p' i.1 i.2, hp' i.1 i.2⟩ : {pr : ℕ // pr.Prime}) = ⟨p' j.1 j.2, hp' j.1 j.2⟩ :=
      Subtype.ext hab
    have hfun : tr (p' i.1 i.2) (hp' i.1 i.2) = tr (p' j.1 j.2) (hp' j.1 j.2) :=
      congrArg (fun z : {pr : ℕ // pr.Prime} => tr z.val z.property) hsub
    have heq' : tr (p' i.1 i.2) (hp' i.1 i.2) i.1 = tr (p' i.1 i.2) (hp' i.1 i.2) j.1 := by
      simpa only [f, ← hfun] using heq
    have ha_eq : i.1 = j.1 := (htr (p' i.1 i.2) (hp' i.1 i.2)).1 heq'
    have hr_ne : j.2 ≠ i.2 := by
      intro hr
      exact hne (Prod.ext ha_eq hr.symm)
    have hji : ¬ d i.1 j.2 * H ≤ D.m := by
      have hh := (hLg j).mp hj
      dsimp only [q] at hh
      rw [← ha_eq] at hh
      exact hh
    have hp_ne := (hd i hi).2.2 j.2 hr_ne hji
    have hpi : p' i.1 i.2 = p i.1 i.2 := (hd i hi).2.1
    have hpj : p' i.1 j.2 = p i.1 j.2 := by
      have hh := (hd j hj).2.1
      rw [← ha_eq] at hh
      exact hh
    have hpeq' : p' i.1 j.2 = p' i.1 i.2 := by
      calc
        p' i.1 j.2 = p' j.1 j.2 := by rw [ha_eq]
        _ = p' i.1 i.2 := hab.symm
    exact hp_ne (by rw [← hpj, ← hpi, hpeq'])
  have hsmall : ∀ i ∈ (univ : Finset (D.A × Fin k)) \ Lg, 0 < q i ∧ q i * H ≤ D.m := by
    intro i hi
    have hnL := (mem_sdiff.mp hi).2
    have hbound : q i * H ≤ D.m := by simpa only [hLg, not_not] using hnL
    exact ⟨hdpos i.1 i.2, hbound⟩
  have hcard : (univ : Finset (D.A × Fin k)).card = k * D.n := by
    simp [Problem.n, mul_comm]
  obtain ⟨B, hBI, hBc, hBprod⟩ := assemble_demands univ Lg (subset_univ _) q f D.x D.m H
    (by rw [hcard]) hlarge hcop hsmall
  have hprod_eq : (∏ i : D.A × Fin k, q i) = D.product := by
    rw [Fintype.prod_prod_type]
    have hh : (fun a : D.A => ∏ r : Fin k, d a r) = (fun a => a.val) := by
      funext a; exact hprod a
    simp only [q, hh]
    exact prod_coe_sort D.A id
  exact ⟨B, ⟨hBI, hprod_eq ▸ hBprod⟩, hcard ▸ hBc⟩

end Erdos708Split
