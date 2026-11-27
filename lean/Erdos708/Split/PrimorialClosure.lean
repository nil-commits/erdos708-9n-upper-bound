import Erdos708.Split.KsplitGeneral
import Erdos708.Split.LargePrimeSplit
import Erdos708.Statement

open Finset BigOperators
namespace Erdos708Split
open Erdos708H17Chain Erdos708H17Chain.Proofs

lemma prod_primes_ge_range (B : ℕ) (hB : 1 ≤ B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hcard : ((Finset.range (B + 1)).filter Nat.Prime).card ≤ S.card) :
    ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ≤ ∏ p ∈ S, p := by
  classical
  let P := (Finset.range (B + 1)).filter Nat.Prime
  have hcard_diff : (P \ S).card ≤ (S \ P).card := by
    change P.card ≤ S.card at hcard
    have h1 : (P ∩ S).card + (P \ S).card = P.card := card_inter_add_card_sdiff P S
    have h2 : (S ∩ P).card + (S \ P).card = S.card := card_inter_add_card_sdiff S P
    rw [inter_comm] at h2
    omega
  have hP_le : ∏ p ∈ P \ S, p ≤ B ^ (P \ S).card := by
    calc
      ∏ p ∈ P \ S, p ≤ ∏ _p ∈ P \ S, B := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpr := mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
        omega
      _ = B ^ (P \ S).card := by simp
  have hpow : B ^ (P \ S).card ≤ B ^ (S \ P).card := Nat.pow_le_pow_right hB hcard_diff
  have hS_ge : B ^ (S \ P).card ≤ ∏ q ∈ S \ P, q := by
    calc
      B ^ (S \ P).card = ∏ _q ∈ S \ P, B := by simp
      _ ≤ ∏ q ∈ S \ P, q := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        have hqm := mem_sdiff.mp hq
        have hqp := hS q hqm.1
        by_contra hlt
        exact hqm.2 (mem_filter.mpr ⟨mem_range.mpr (by omega), hqp⟩)
  have hmul := Nat.mul_le_mul_left (∏ p ∈ P ∩ S, p) (hP_le.trans (hpow.trans hS_ge))
  have hlhs : (∏ p ∈ P ∩ S, p) * ∏ p ∈ P \ S, p = ∏ p ∈ P, p :=
    prod_inter_mul_prod_sdiff P S id
  have hrhs : (∏ p ∈ P ∩ S, p) * ∏ p ∈ S \ P, p = ∏ p ∈ S, p := by
    rw [inter_comm]; exact prod_inter_mul_prod_sdiff S P id
  linarith [hlhs, hrhs]

lemma Q9_eq : ∏ p ∈ (Finset.range 24).filter Nat.Prime, p = 223092870 ∧
    ((Finset.range 24).filter Nat.Prime).card = 9 := by
  decide +kernel

lemma Q10_eq : ∏ p ∈ (Finset.range 30).filter Nat.Prime, p = 6469693230 ∧
    ((Finset.range 30).filter Nat.Prime).card = 10 := by
  decide +kernel

lemma omega_le_8_of_lt_Q9 (a : ℕ) (ha : 0 < a) (hlt : a < 223092870) :
    a.primeFactors.card ≤ 8 := by
  by_contra hbad
  have h9 : ((Finset.range 24).filter Nat.Prime).card ≤ a.primeFactors.card := by
    rw [Q9_eq.2]; omega
  have hprod := prod_primes_ge_range 23 (by omega) a.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) h9
  rw [Q9_eq.1] at hprod
  have hdvd := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  omega

lemma omega_le_9_of_lt_Q10 (a : ℕ) (ha : 0 < a) (hlt : a < 6469693230) :
    a.primeFactors.card ≤ 9 := by
  by_contra hbad
  have h10 : ((Finset.range 30).filter Nat.Prime).card ≤ a.primeFactors.card := by
    rw [Q10_eq.2]; omega
  have hprod := prod_primes_ge_range 29 (by omega) a.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) h10
  rw [Q10_eq.1] at hprod
  have hdvd := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  omega

/-- Covering via primewise transport when every `a ∈ D.A` has `ω(a) ≤ K`. -/
lemma cover_of_omega_le (D : Problem) (K : ℕ)
    (hω : ∀ a ∈ D.A, a.primeFactors.card ≤ K) :
    ∃ B : Finset ℕ, Covers D B ∧ B.card ≤ K * D.n := by
  classical
  let tr (p : ℕ) (hp : p.Prime) : D.A → ℕ := Classical.choose (prime_transport D p hp)
  have htr (p : ℕ) (hp : p.Prime) : Function.Injective (tr p hp) ∧
      ∀ a : D.A, tr p hp a ∈ D.interval ∧ p ^ a.val.factorization p ∣ tr p hp a :=
    Classical.choose_spec (prime_transport D p hp)
  let Ba (a : D.A) : Finset ℕ :=
    a.val.primeFactors.attach.image (fun p => tr p.val (Nat.prime_of_mem_primeFactors p.property) a)
  let B : Finset ℕ := D.A.attach.biUnion Ba
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    rw [mem_biUnion] at hb
    obtain ⟨a, _, hba⟩ := hb
    rw [mem_image] at hba
    obtain ⟨p, _, rfl⟩ := hba
    exact ((htr p.val (Nat.prime_of_mem_primeFactors p.property)).2 a).1
  · have hA0 : ∀ a ∈ D.A, a ≠ 0 := fun a ha => by have := D.two_le a ha; omega
    have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb => by
      rw [mem_biUnion] at hb
      obtain ⟨a, _, hba⟩ := hb
      rw [mem_image] at hba
      obtain ⟨p, _, rfl⟩ := hba
      have hbi := ((htr p.val (Nat.prime_of_mem_primeFactors p.property)).2 a).1
      have := (mem_Icc.mp hbi).1
      omega
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA0) (prod_ne_zero_iff.mpr hB0)).mp
    intro p
    by_cases hp : p ∈ D.primes
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      let Ap : Finset D.A := D.A.attach.filter (fun a => p ∣ a.val)
      have hA_fact : (∏ a ∈ D.A, a).factorization p = ∑ a ∈ Ap, a.val.factorization p := by
        rw [Nat.factorization_prod_apply hA0, ← sum_attach D.A (fun a => a.factorization p)]
        rw [sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases hpd : p ∣ a.val
        · simp [hpd]
        · simp [hpd, Nat.factorization_eq_zero_of_not_dvd hpd]
      have himg_sub : Ap.image (tr p hpp) ⊆ B := by
        intro b hb
        rw [mem_image] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have hpd : p ∣ a.val := (mem_filter.mp ha).2
        have hp_mem : p ∈ a.val.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hA0 a.val a.property⟩
        refine mem_biUnion.mpr ⟨a, mem_attach _ _, mem_image.mpr ⟨⟨p, hp_mem⟩, mem_attach _ _, rfl⟩⟩
      rw [hA_fact, Nat.factorization_prod_apply hB0]
      calc
        ∑ a ∈ Ap, a.val.factorization p ≤ ∑ a ∈ Ap, (tr p hpp a).factorization p := by
          apply sum_le_sum
          intro a _
          have hh := ((htr p hpp).2 a).2
          have htr0 : tr p hpp a ≠ 0 := by
            have := (mem_Icc.mp ((htr p hpp).2 a).1).1
            omega
          exact (hpp.pow_dvd_iff_le_factorization htr0).mp hh
        _ = ∑ b ∈ Ap.image (tr p hpp), b.factorization p := by
          rw [sum_image (fun x _ y _ hxy => (htr p hpp).1 hxy)]
        _ ≤ ∑ b ∈ B, b.factorization p :=
          sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)
    · have hzero : D.product.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      change D.product.factorization p ≤ _
      rw [hzero]
      exact Nat.zero_le _
  · calc
      B.card ≤ ∑ a ∈ D.A.attach, (Ba a).card := card_biUnion_le
      _ ≤ ∑ a ∈ D.A.attach, a.val.primeFactors.card := by
        apply sum_le_sum
        intro a _
        exact (card_image_le).trans_eq (by simp)
      _ ≤ ∑ _a ∈ D.A.attach, K := sum_le_sum (fun a _ => hω a.val a.property)
      _ = K * D.n := by simp [Problem.n, mul_comm]

/-- **Theorem 2 (`C = 10`):** Any `SplitHinge c` with `1 ≤ c ≤ 999/100` implies `g(n) ≤ 10 n` for all `n ≥ 1`. -/
theorem g_le_10_of_split_hinge (c : ℝ) (hc1 : 1 ≤ c) (hc : c ≤ 999 / 100)
    (hsplit : SplitHinge c) : Erdos708Statement.g_le 10 := by
  intro A M hM hub h2 x
  have hne : A.Nonempty := ⟨M, hM⟩
  let D : Problem := ⟨A, hne, h2, x⟩
  have hmax : D.m = M := le_antisymm (max'_le _ _ _ hub) (le_max' _ _ hM)
  by_cases hsmall : D.m < 6469693230
  · obtain ⟨B, hB, hcard⟩ := cover_of_omega_le D 9 (fun a ha => by
      have ha0 : 0 < a := by have := D.two_le a ha; omega
      have hal : a < 6469693230 := (le_max' _ _ ha).trans_lt hsmall
      exact omega_le_9_of_lt_Q10 a ha0 hal)
    exact ⟨B, hmax ▸ hB.1, by change B.card ≤ 10 * D.n; omega, hB.2⟩
  · have hm_ge : 6469693230 ≤ D.m := le_of_not_gt hsmall
    by_cases hlarge : (10 * D.n) ^ 11 ≤ D.m ^ 9
    · obtain ⟨B, hB, hcard⟩ := ksplit_general 10 (by omega) D (by simpa using hlarge)
      exact ⟨B, hmax ▸ hB.1, hcard, hB.2⟩
    · have hm_lt : D.m ^ 9 < (10 * D.n) ^ 11 := lt_of_not_ge hlarge
      have hpow_q : 6469693230 ^ 9 < (10 * D.n) ^ 11 :=
        (Nat.pow_le_pow_left hm_ge 9).trans_lt hm_lt
      have hn_min : 10643554 ≤ D.n := by
        by_contra hbad
        have hn_le : D.n ≤ 10643553 := by omega
        have h1 : (10 * D.n) ^ 11 ≤ (10 * 10643553) ^ 11 :=
          Nat.pow_le_pow_left (by omega) 11
        have h2 : (10 * 10643553 : ℕ) ^ 11 ≤ 6469693230 ^ 9 := by norm_num
        omega
      have hsqrt_lt : (Nat.sqrt D.m : ℝ) < (1 / 100 : ℝ) * D.n := by
        have hsqrt_sq : (Nat.sqrt D.m : ℝ) ^ 2 ≤ D.m := by
          exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le D.m)
        have h18 : (Nat.sqrt D.m : ℝ) ^ 18 ≤ (D.m : ℝ) ^ 9 := by
          calc
            (Nat.sqrt D.m : ℝ) ^ 18 = ((Nat.sqrt D.m : ℝ) ^ 2) ^ 9 := by ring
            _ ≤ (D.m : ℝ) ^ 9 := pow_le_pow_left₀ (sq_nonneg _) hsqrt_sq 9
        have hm_ltR : (D.m : ℝ) ^ 9 < (10 * (D.n : ℝ)) ^ 11 := by exact_mod_cast hm_lt
        have hnR : (10643554 : ℝ) ≤ D.n := by exact_mod_cast hn_min
        have hconst : (10 : ℝ) ^ 11 * (100 : ℝ) ^ 18 ≤ (10643554 : ℝ) ^ 7 := by norm_num
        have hn7 : (10 : ℝ) ^ 11 * (100 : ℝ) ^ 18 ≤ (D.n : ℝ) ^ 7 :=
          hconst.trans (pow_le_pow_left₀ (by positivity) hnR 7)
        have hmul11 : (10 * (D.n : ℝ)) ^ 11 ≤ ((1 / 100 : ℝ) * D.n) ^ 18 := by
          have h1 : (10 : ℝ) ^ 11 * (100 : ℝ) ^ 18 * (D.n : ℝ) ^ 11 ≤ (D.n : ℝ) ^ 7 * (D.n : ℝ) ^ 11 :=
            mul_le_mul_of_nonneg_right hn7 (pow_nonneg (Nat.cast_nonneg _) 11)
          have h2 : (100 : ℝ) ^ 18 * (10 * (D.n : ℝ)) ^ 11 ≤ (D.n : ℝ) ^ 18 := by
            linarith [show (100 : ℝ) ^ 18 * (10 * (D.n : ℝ)) ^ 11 = (10 : ℝ) ^ 11 * (100 : ℝ) ^ 18 * (D.n : ℝ) ^ 11 by ring,
              show (D.n : ℝ) ^ 7 * (D.n : ℝ) ^ 11 = (D.n : ℝ) ^ 18 by ring]
          have hd : (0 : ℝ) < (100 : ℝ) ^ 18 := by positivity
          calc
            (10 * (D.n : ℝ)) ^ 11 ≤ (D.n : ℝ) ^ 18 / (100 : ℝ) ^ 18 := (le_div_iff₀' hd).mpr h2
            _ = ((1 / 100 : ℝ) * D.n) ^ 18 := by ring
        have hpow_lt : (Nat.sqrt D.m : ℝ) ^ 18 < ((1 / 100 : ℝ) * D.n) ^ 18 :=
          (h18.trans_lt hm_ltR).trans_le hmul11
        exact lt_of_pow_lt_pow_left₀ 18 (by positivity) hpow_lt
      obtain ⟨B, hB, hcard⟩ := bound_of_split_hinge c hsplit D
      have hn0 : (0 : ℝ) < D.n := by exact_mod_cast (card_pos.mpr D.nonempty)
      have hB_lt : (B.card : ℝ) < 10 * (D.n : ℝ) := by
        have hcn : c * (D.n : ℝ) ≤ (999 / 100 : ℝ) * D.n := mul_le_mul_of_nonneg_right hc hn0.le
        linarith
      have hB_nat : B.card < 10 * D.n := by exact_mod_cast hB_lt
      change B.card < 10 * A.card at hB_nat
      exact ⟨B, hmax ▸ hB.1, by omega, hB.2⟩

/-- **Theorem 2 (`C = 9`):** Any `SplitHinge c` with `1 ≤ c ≤ 897/100` implies `g(n) ≤ 9 n` for all `n ≥ 1`. -/
theorem g_le_9_of_split_hinge (c : ℝ) (hc1 : 1 ≤ c) (hc : c ≤ 897 / 100)
    (hsplit : SplitHinge c) : Erdos708Statement.g_le 9 := by
  intro A M hM hub h2 x
  have hne : A.Nonempty := ⟨M, hM⟩
  let D : Problem := ⟨A, hne, h2, x⟩
  have hmax : D.m = M := le_antisymm (max'_le _ _ _ hub) (le_max' _ _ hM)
  by_cases hsmall : D.m < 223092870
  · obtain ⟨B, hB, hcard⟩ := cover_of_omega_le D 8 (fun a ha => by
      have ha0 : 0 < a := by have := D.two_le a ha; omega
      have hal : a < 223092870 := (le_max' _ _ ha).trans_lt hsmall
      exact omega_le_8_of_lt_Q9 a ha0 hal)
    exact ⟨B, hmax ▸ hB.1, by change B.card ≤ 9 * D.n; omega, hB.2⟩
  · have hm_ge : 223092870 ≤ D.m := le_of_not_gt hsmall
    by_cases hlarge : (9 * D.n) ^ 10 ≤ D.m ^ 8
    · obtain ⟨B, hB, hcard⟩ := ksplit_general 9 (by omega) D (by simpa using hlarge)
      exact ⟨B, hmax ▸ hB.1, hcard, hB.2⟩
    · have hm_lt : D.m ^ 8 < (9 * D.n) ^ 10 := lt_of_not_ge hlarge
      have hpow_q : 223092870 ^ 8 < (9 * D.n) ^ 10 :=
        (Nat.pow_le_pow_left hm_ge 8).trans_lt hm_lt
      have hn_min : 530330 ≤ D.n := by
        by_contra hbad
        have hn_le : D.n ≤ 530329 := by omega
        have h1 : (9 * D.n) ^ 10 ≤ (9 * 530329) ^ 10 :=
          Nat.pow_le_pow_left (by omega) 10
        have h2 : (9 * 530329 : ℕ) ^ 10 ≤ 223092870 ^ 8 := by norm_num
        omega
      have hsqrt_lt : (Nat.sqrt D.m : ℝ) < (3 / 100 : ℝ) * D.n := by
        have hsqrt_sq : (Nat.sqrt D.m : ℝ) ^ 2 ≤ D.m := by
          exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le D.m)
        have h16 : (Nat.sqrt D.m : ℝ) ^ 16 ≤ (D.m : ℝ) ^ 8 := by
          calc
            (Nat.sqrt D.m : ℝ) ^ 16 = ((Nat.sqrt D.m : ℝ) ^ 2) ^ 8 := by ring
            _ ≤ (D.m : ℝ) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) hsqrt_sq 8
        have hm_ltR : (D.m : ℝ) ^ 8 < (9 * (D.n : ℝ)) ^ 10 := by exact_mod_cast hm_lt
        have hnR : (530330 : ℝ) ≤ D.n := by exact_mod_cast hn_min
        have hconst : (9 : ℝ) ^ 10 * (100 : ℝ) ^ 16 ≤ (3 : ℝ) ^ 16 * (530330 : ℝ) ^ 6 := by norm_num
        have hn6 : (9 : ℝ) ^ 10 * (100 : ℝ) ^ 16 ≤ (3 : ℝ) ^ 16 * (D.n : ℝ) ^ 6 :=
          hconst.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnR 6) (by positivity))
        have hmul10 : (9 * (D.n : ℝ)) ^ 10 ≤ ((3 / 100 : ℝ) * D.n) ^ 16 := by
          have h1 : (9 : ℝ) ^ 10 * (100 : ℝ) ^ 16 * (D.n : ℝ) ^ 10 ≤
              (3 : ℝ) ^ 16 * (D.n : ℝ) ^ 6 * (D.n : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_right hn6 (pow_nonneg (Nat.cast_nonneg _) 10)
          have h2 : (100 : ℝ) ^ 16 * (9 * (D.n : ℝ)) ^ 10 ≤ ((3 : ℝ) * D.n) ^ 16 := by
            linarith [show (100 : ℝ) ^ 16 * (9 * (D.n : ℝ)) ^ 10 = (9 : ℝ) ^ 10 * (100 : ℝ) ^ 16 * (D.n : ℝ) ^ 10 by ring,
              show (3 : ℝ) ^ 16 * (D.n : ℝ) ^ 6 * (D.n : ℝ) ^ 10 = ((3 : ℝ) * D.n) ^ 16 by ring]
          have hd : (0 : ℝ) < (100 : ℝ) ^ 16 := by positivity
          calc
            (9 * (D.n : ℝ)) ^ 10 ≤ ((3 : ℝ) * D.n) ^ 16 / (100 : ℝ) ^ 16 := (le_div_iff₀' hd).mpr h2
            _ = ((3 / 100 : ℝ) * D.n) ^ 16 := by ring
        have hpow_lt : (Nat.sqrt D.m : ℝ) ^ 16 < ((3 / 100 : ℝ) * D.n) ^ 16 :=
          (h16.trans_lt hm_ltR).trans_le hmul10
        exact lt_of_pow_lt_pow_left₀ 16 (by positivity) hpow_lt
      obtain ⟨B, hB, hcard⟩ := bound_of_split_hinge c hsplit D
      have hn0 : (0 : ℝ) < D.n := by exact_mod_cast (card_pos.mpr D.nonempty)
      have hB_lt : (B.card : ℝ) < 9 * (D.n : ℝ) := by
        have hcn : c * (D.n : ℝ) ≤ (897 / 100 : ℝ) * D.n := mul_le_mul_of_nonneg_right hc hn0.le
        linarith
      have hB_nat : B.card < 9 * D.n := by exact_mod_cast hB_lt
      change B.card < 9 * A.card at hB_nat
      exact ⟨B, hmax ▸ hB.1, by omega, hB.2⟩

end Erdos708Split
