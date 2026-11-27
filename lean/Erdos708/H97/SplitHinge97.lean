import Erdos708.H97.Proofs.Hinge
import Erdos708.Split.PrimorialClosure

open Finset BigOperators
namespace Erdos708H97
attribute [local instance] Classical.propDecidable
open Erdos708H97.Proofs Erdos708Split

noncomputable section

/-- Half-budget rounding loss `D₁ = 47/32 ≤ D₀ - 1 = 31/16` when `k` has a prime factor `> √m`. -/
lemma S_le_rounded_half (A : AtomSystem) (m k : ℕ) (hm : 2 ≤ m)
    (hk : 0 < k) (hkm : k ≤ m)
    (hsupp : ∀ a ∈ A.atoms, a.1 ≤ Nat.sqrt m)
    (hbig : hasLargePrime m k) :
    S A k ≤ (5 / 4 : ℝ) * Rounded.B A m k + 47 / 32 := by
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
  choose e b he using (fun p => Rounded.local_rounding_cost A m p k hm)
  have hprime (p : ℕ) (hp : p ∈ Rounded.primes A) : Nat.Prime p := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact (A.prime_of_mem a ha).1
  have hp_le (p : ℕ) (hp : p ∈ Rounded.primes A) : p ≤ Nat.sqrt m := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hsupp a ha
  have hdvd_k' (p : ℕ) (hp : p ∈ Rounded.primes A) : p ^ e p ∣ k' := by
    have hne : p ≠ q := by have := hp_le p hp; omega
    have hcop : (p ^ e p).Coprime q :=
      Nat.Coprime.pow_left (e p) ((Nat.coprime_primes (hprime p hp) hqp).mpr hne)
    have hd : p ^ e p ∣ q * k' := hkq ▸ (he p).1
    exact hcop.dvd_of_dvd_mul_left hd
  have hprod : (∏ p ∈ Rounded.primes A, p ^ e p) ∣ k' := by
    apply prod_dvd_of_isRelPrime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes (e p) (e q') (hprime p hp) (hprime q' hq') hpq)
    · exact hdvd_k'
  have hprodpos := Nat.pos_of_dvd_of_pos hprod hk'_pos
  have hprodle : (∏ p ∈ Rounded.primes A, p ^ e p) ≤ k' := Nat.le_of_dvd hk'_pos hprod
  have hsq_le : k' * k' ≤ m :=
    (Nat.mul_le_mul hk'_le hk'_le).trans (Nat.sqrt_le m)
  have hlogs : (∑ p ∈ Rounded.primes A, Real.log (p ^ e p : ℕ)) ≤ (1 / 2 : ℝ) * Real.log (m : ℝ) := by
    have hlog_k' : (∑ p ∈ Rounded.primes A, Real.log (p ^ e p : ℕ)) ≤ Real.log (k' : ℝ) := by
      calc
        _ = Real.log (∏ p ∈ Rounded.primes A, ((p ^ e p : ℕ) : ℝ)) := by
          symm
          exact Real.log_prod (fun p hp => by exact_mod_cast (pow_pos (hprime p hp).pos (e p)).ne')
        _ = Real.log ((∏ p ∈ Rounded.primes A, p ^ e p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ Real.log (k' : ℝ) := Real.log_le_log (by exact_mod_cast hprodpos) (by exact_mod_cast hprodle)
    have hlog_sq : 2 * Real.log (k' : ℝ) ≤ Real.log (m : ℝ) := by
      have hk'_R : (0 : ℝ) < k' := by exact_mod_cast hk'_pos
      have h1 : 2 * Real.log (k' : ℝ) = Real.log ((k' * k' : ℕ) : ℝ) := by
        push_cast
        rw [← pow_two, Real.log_pow]
        ring
      have h2 : Real.log ((k' * k' : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast (Nat.mul_pos hk'_pos hk'_pos)) (by exact_mod_cast hsq_le)
      linarith
    linarith
  have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  let high := (Rounded.primes A).filter (fun p => b p = true)
  have hcard : high.card ≤ 1 := by
    by_contra hn
    have hne : high.Nonempty := card_pos.mp (by omega)
    have hh : (high.card : ℝ) * Real.log m < 3 * ∑ p ∈ high, Real.log (p ^ e p : ℕ) := by
      have hs := sum_lt_sum (s := high)
        (fun p hp => ((he p).2.2 (mem_filter.mp hp).2).le)
        (by obtain ⟨p, hp⟩ := hne; exact ⟨p, hp, (he p).2.2 (mem_filter.mp hp).2⟩)
      simpa only [sum_const, nsmul_eq_mul, ← mul_sum] using hs
    have hsub : (∑ p ∈ high, Real.log (p ^ e p : ℕ)) ≤
        ∑ p ∈ Rounded.primes A, Real.log (p ^ e p : ℕ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Real.log_natCast_nonneg _)
    have hc : (2 : ℝ) ≤ high.card := by exact_mod_cast (show 2 ≤ high.card by omega)
    nlinarith [mul_le_mul_of_nonneg_right hc hmlog.le]
  have hsum := sum_le_sum (s := Rounded.primes A) (fun p _ => (he p).2.1)
  have hif : (∑ p ∈ Rounded.primes A, if b p then Real.log (m : ℝ) / 16 else 0) =
      (high.card : ℝ) * Real.log m / 16 := by
    rw [← sum_filter]
    simp [high, mul_div_assoc]
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, Rounded.sum_ap_eq_S, hif] at hsum
  have hc : (high.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hbound : S A k * Real.log m ≤ ((5 / 4 : ℝ) * Rounded.B A m k + 47 / 32) * Real.log m := by
    change S A k * Real.log m ≤ _ at hsum
    change S A k * Real.log m ≤ (5 / 4) * Rounded.B A m k * Real.log m +
      (45 / 16) * (∑ p ∈ Rounded.primes A, Real.log (p ^ e p : ℕ)) +
      (high.card : ℝ) * Real.log m / 16 at hsum
    nlinarith [mul_le_mul_of_nonneg_right hc hmlog.le]
  exact (mul_le_mul_iff_left₀ hmlog).mp hbound

lemma split_hinge_rounding97 (A : AtomSystem) (m : ℕ) (hm : 2 ≤ m)
    (hsupp : ∀ a ∈ A.atoms, a.1 ≤ Nat.sqrt m) :
    splitHingeSum (S_0 A m) (97 / 10) m ≤ (5 / 4 : ℝ) * LB A m := by
  have hsupp0 : ∀ a ∈ (small A m).atoms, a.1 ≤ Nat.sqrt m := by
    intro a ha
    simp only [small, Erdos708H17.restrict, mem_filter] at ha
    exact hsupp a ha.1
  simp only [splitHingeSum, LB, hingeSum, zero_add, mul_sum]
  apply sum_le_sum
  intro k hk
  have hk1 : 0 < k := (mem_Icc.mp hk).1
  have hkm : k ≤ m := (mem_Icc.mp hk).2
  by_cases hbig : hasLargePrime m k
  · have hth : splitThreshold (97 / 10) m k = (97 / 10 : ℝ) - 1 := by
      simp [splitThreshold, hbig]
    rw [hth]
    have hh := S_le_rounded_half (small A m) m k hm hk1 hkm hsupp0 hbig
    change S_0 A m k ≤ (5 / 4 : ℝ) * B A m k + 47 / 32 at hh
    apply max_le
    · have hz := le_max_left (B A m k - T) 0
      dsimp only [T] at hz ⊢
      linarith
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
  · have hth : splitThreshold (97 / 10) m k = (97 / 10 : ℝ) := by
      simp [splitThreshold, hbig]
    rw [hth]
    have hh := Rounded.S_le_rounded (small A m) m k hm hk1 hkm
    change S_0 A m k ≤ (5 / 4 : ℝ) * B A m k + 47 / 16 at hh
    apply max_le
    · have hz := le_max_left (B A m k - T) 0
      dsimp only [T] at hz ⊢
      linarith
    · exact mul_nonneg (by norm_num) (le_max_right _ _)

lemma split_dense_branch97 (A : AtomSystem) (m : ℕ) (hm : 1 ≤ m)
    (hH : Hstar ≤ H A m) (x : ℕ) :
    splitHingeSum (S A) (97 / 10) m ≤ R A x m := by
  have h7 : ∀ k ∈ Icc 1 m, (7 : ℝ) ≤ splitThreshold (97 / 10) m k := by
    intro k _
    by_cases h : hasLargePrime m k
    · simp [splitThreshold, h]; norm_num
    · simp [splitThreshold, h]; norm_num
  have hdel : splitHingeSum (S A) (97 / 10) m =
      splitHingeSum (S_0 A m) (97 / 10) m := by
    unfold splitHingeSum
    apply sum_congr rfl
    intro k hk
    exact Proofs.deletion_hinge A m (splitThreshold (97 / 10) m k) (h7 k hk) k hk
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
  have hmass : (m : ℝ) ≤ ∑ k ∈ Icc 1 m, min (S_0 A m k) (splitThreshold (97 / 10) m k) :=
    htrunc7.trans (sum_le_sum (fun k hk => min_le_min le_rfl (h7 k hk)))
  have heq : splitHingeSum (S_0 A m) (97 / 10) m = (∑ k ∈ Icc 1 m, S_0 A m k) -
      ∑ k ∈ Icc 1 m, min (S_0 A m k) (splitThreshold (97 / 10) m k) := by
    simp only [splitHingeSum, ← sum_sub_distrib]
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

/-- **Split Hinge at `97/10`** (29 scales): proves `(H^{split, S}_{97/10, 87/10})` unconditionally
for all atom systems supported on primes `≤ Nat.sqrt m`. -/
theorem split_hinge97 : SplitHinge (97 / 10) := by
  intro A m x hm hsupp
  change splitHingeSum (S A) (97 / 10) m ≤ R A x m
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hs := Erdos708H17.Proofs.S_le_prime_card A 1 (by omega)
    norm_num at hs
    have hth : (87 / 10 : ℝ) ≤ splitThreshold (97 / 10 : ℝ) 1 1 := by
      by_cases h : hasLargePrime 1 1 <;> simp [splitThreshold, h] <;> norm_num
    have hL : splitHingeSum (S A) (97 / 10) 1 = 0 := by
      unfold splitHingeSum
      rw [Icc_self, sum_singleton]
      exact max_eq_right (by linarith)
    rw [hL]
    unfold R hingeSum
    exact sum_nonneg (fun _ _ => le_max_right _ _)
  have hm2 : 2 ≤ m := by omega
  by_cases hH : Hstar ≤ H A m
  · exact split_dense_branch97 A m hm hH x
  have hH' := lt_of_not_ge hH
  have hdel : splitHingeSum (S A) (97 / 10) m =
      splitHingeSum (S_0 A m) (97 / 10) m := by
    unfold splitHingeSum
    apply sum_congr rfl
    intro k hk
    have h7 : (7 : ℝ) ≤ splitThreshold (97 / 10) m k := by
      by_cases h : hasLargePrime m k <;> simp [splitThreshold, h] <;> norm_num
    exact Proofs.deletion_hinge A m (splitThreshold (97 / 10) m k) h7 k hk
  have hround := split_hinge_rounding97 A m hm2 hsupp
  have hwin := lemma9 A m hH' x
  have hLB : 0 ≤ LB A m := by
    unfold LB hingeSum
    exact sum_nonneg (fun _ _ => le_max_right _ _)
  have hp_feas : ∀ n, F A m n ≤ max (S A n - 1) 0 :=
    Proofs.pointwise_feasible Proofs.finite_total_bound
      Proofs.tail_summable_and_bound.1
      (Proofs.tail_summable_and_bound.2.trans_lt Proofs.tail_scalar_bound) A m hH'
  calc
    splitHingeSum (S A) (97 / 10) m = splitHingeSum (S_0 A m) (97 / 10) m := hdel
    _ ≤ rho * LB A m := by simpa only [rho] using hround
    _ ≤ (718539 / 573440 : ℝ) * LB A m :=
      mul_le_mul_of_nonneg_right Proofs.window_margin.2.2.le hLB
    _ ≤ ∑ n ∈ Icc (x + 1) (x + m), F A m n := hwin
    _ ≤ R A x m := sum_le_sum (fun n _ => hp_feas n)

/-- **Erdős 708 world-record formal bound `g(n) ≤ 10 n` for all `n ≥ 1`** (via 29-scale Split-Hinge `97/10`). -/
theorem g_le_10 : Erdos708Statement.g_le 10 :=
  g_le_10_of_split_hinge (97 / 10) (by norm_num) (by norm_num) split_hinge97

end

end Erdos708H97
