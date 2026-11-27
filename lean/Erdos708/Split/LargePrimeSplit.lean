import Erdos708.H17.Chain19.Rounding
import Erdos708.H17.Chain
import Erdos708.H97.Proofs.WeightTransfer

open Finset BigOperators
namespace Erdos708Split
attribute [local instance] Classical.propDecidable
open Erdos708H17Chain Erdos708H17Chain.Proofs Erdos708H17Chain.Chain19

/-- `k` has a prime factor strictly exceeding `Nat.sqrt m`. -/
def hasLargePrime (m k : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ Nat.sqrt m < q ∧ q ∣ k

/-- The split hinge threshold: `c - 1` on `A₁` (integers with a prime `> √m`), `c` on `A₂`. -/
noncomputable def splitThreshold (c : ℝ) (m k : ℕ) : ℝ :=
  by classical exact if hasLargePrime m k then c - 1 else c

/-- Split hinge sum over `k ∈ [1, m]`. -/
noncomputable def splitHingeSum (f : ℕ → ℝ) (c : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 m, max (f k - splitThreshold c m k) 0

/-- Large-Prime Split Hinge inequality for atom systems supported on primes `≤ Nat.sqrt m`. -/
def SplitHinge (c : ℝ) : Prop :=
  ∀ (A : Erdos708H17.AtomSystem) (m x : ℕ), 1 ≤ m →
    (∀ a ∈ A.atoms, a.1 ≤ Nat.sqrt m) →
    splitHingeSum (Erdos708H17.S A) c m ≤ Erdos708H17.hingeSum (Erdos708H17.S A) 1 x m

lemma large_prime_unique (m a q₁ q₂ : ℕ) (ha0 : 0 < a) (ham : a ≤ m)
    (hq₁ : q₁.Prime ∧ Nat.sqrt m < q₁ ∧ q₁ ∣ a)
    (hq₂ : q₂.Prime ∧ Nat.sqrt m < q₂ ∧ q₂ ∣ a) : q₁ = q₂ := by
  by_contra hne
  have hcop := (Nat.coprime_primes hq₁.1 hq₂.1).mpr hne
  have hdvd : q₁ * q₂ ∣ a := hcop.mul_dvd_of_dvd_of_dvd hq₁.2.2 hq₂.2.2
  have hle : q₁ * q₂ ≤ m := (Nat.le_of_dvd ha0 hdvd).trans ham
  have hsq : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ q₁ * q₂ :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

lemma large_prime_factorization_eq_one (m a q : ℕ) (ha0 : 0 < a) (ham : a ≤ m)
    (hq : q.Prime ∧ Nat.sqrt m < q ∧ q ∣ a) : a.factorization q = 1 := by
  have hge : 1 ≤ a.factorization q := hq.1.factorization_pos_of_dvd ha0.ne' hq.2.2
  by_contra hne
  have hge2 : 2 ≤ a.factorization q := by omega
  have hdvd : q ^ 2 ∣ a :=
    (Nat.pow_dvd_pow q hge2).trans (hq.1.pow_dvd_iff_le_factorization ha0.ne' |>.mpr le_rfl)
  have hle : q * q ≤ m := by
    have := Nat.le_of_dvd ha0 hdvd
    simpa [pow_two] using this.trans ham
  have hsq : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ q * q :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Greedy covering of all primes `q > Nat.sqrt D.m` dividing `D.product` in at most `|A_big|` slots. -/
lemma cover_large_primes (D : Problem) :
    ∃ B_big : Finset ℕ, B_big ⊆ D.interval ∧
      B_big.card ≤ (D.A.filter (hasLargePrime D.m)).card ∧
      ∀ q ∈ D.primes.filter (fun q => Nat.sqrt D.m < q),
        D.product.factorization q ≤ (∏ b ∈ B_big, b).factorization q := by
  classical
  let P_big := D.primes.filter (fun q => Nat.sqrt D.m < q)
  let A_big := D.A.filter (hasLargePrime D.m)
  have hpick : ∀ q ∈ P_big, ∃ Bq ⊆ D.interval.filter (q ∣ ·),
      Bq.card = (D.A.filter (q ∣ ·)).card := by
    intro q _
    exact Finset.exists_subset_card_eq (input_multiples_le D q)
  choose Bq hBq_sub hBq_card using hpick
  let B_big : Finset ℕ := P_big.attach.biUnion (fun q => Bq q.val q.property)
  refine ⟨B_big, ?_, ?_, ?_⟩
  · intro b hb
    rw [mem_biUnion] at hb
    obtain ⟨q, _, hbq⟩ := hb
    exact (mem_filter.mp (hBq_sub q.val q.property hbq)).1
  · have hsum_card : (∑ q ∈ P_big, (D.A.filter (q ∣ ·)).card) = A_big.card := by
      have h1 : ∀ q ∈ P_big, (D.A.filter (q ∣ ·)).card = ∑ a ∈ D.A, if q ∣ a then 1 else 0 := by
        intro q _; rw [card_filter]
      rw [sum_congr rfl h1, sum_comm]
      have h2 : ∀ a ∈ D.A, (∑ q ∈ P_big, if q ∣ a then 1 else 0) = if hasLargePrime D.m a then 1 else 0 := by
        intro a ha
        have ha0 : 0 < a := by have := D.two_le a ha; omega
        have ham : a ≤ D.m := le_max' _ _ ha
        by_cases hbig : hasLargePrime D.m a
        · rw [if_pos hbig]
          obtain ⟨q₀, hq₀p, hq₀s, hq₀d⟩ := hbig
          have hq₀_mem : q₀ ∈ P_big := by
            refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq₀p, ?_, (problem_product_pos D).ne'⟩, hq₀s⟩
            exact hq₀d.trans (dvd_prod_of_mem id ha)
          rw [sum_eq_single q₀]
          · simp [hq₀d]
          · intro q hq hne
            by_cases hqd : q ∣ a
            · have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
              have hqs : Nat.sqrt D.m < q := (mem_filter.mp hq).2
              exact False.elim (hne (large_prime_unique D.m a q q₀ ha0 ham ⟨hqp, hqs, hqd⟩ ⟨hq₀p, hq₀s, hq₀d⟩))
            · simp [hqd]
          · intro habs; exact False.elim (habs hq₀_mem)
        · rw [if_neg hbig]
          apply sum_eq_zero
          intro q hq
          have hqd : ¬ q ∣ a := by
            intro hd
            have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
            have hqs := (mem_filter.mp hq).2
            exact hbig ⟨q, hqp, hqs, hd⟩
          simp [hqd]
      rw [sum_congr rfl h2]
      dsimp only [A_big]
      rw [card_filter]
    calc
      B_big.card ≤ ∑ q ∈ P_big.attach, (Bq q.val q.property).card := card_biUnion_le
      _ = ∑ q ∈ P_big, (D.A.filter (q ∣ ·)).card := by
        have : (∑ q ∈ P_big.attach, (Bq q.val q.property).card) =
            ∑ q ∈ P_big.attach, (D.A.filter (q.val ∣ ·)).card := by
          apply sum_congr rfl; intro q _; exact hBq_card q.val q.property
        rw [this, sum_attach P_big (fun q => (D.A.filter (q ∣ ·)).card)]
      _ = A_big.card := hsum_card
  · intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hqs : Nat.sqrt D.m < q := (mem_filter.mp hq).2
    have hA0 : ∀ a ∈ D.A, a ≠ 0 := fun a ha => by have := D.two_le a ha; omega
    have hB0 : ∀ b ∈ B_big, b ≠ 0 := fun b hb => by
      rw [mem_biUnion] at hb
      obtain ⟨r, _, hbr⟩ := hb
      have hbi := (mem_filter.mp (hBq_sub r.val r.property hbr)).1
      have := (mem_Icc.mp hbi).1
      omega
    have hD_fact : D.product.factorization q = (D.A.filter (q ∣ ·)).card := by
      unfold Problem.product
      rw [Nat.factorization_prod_apply hA0, card_filter]
      apply sum_congr rfl
      intro a ha
      have ha0 : 0 < a := by have := D.two_le a ha; omega
      have ham : a ≤ D.m := le_max' _ _ ha
      by_cases hqd : q ∣ a
      · simp [hqd, large_prime_factorization_eq_one D.m a q ha0 ham ⟨hqP, hqs, hqd⟩]
      · simp [hqd, Nat.factorization_eq_zero_of_not_dvd hqd]
    have hBq_sub_big : Bq q hq ⊆ B_big := by
      intro b hb
      exact mem_biUnion.mpr ⟨⟨q, hq⟩, mem_attach _ _, hb⟩
    have hB_fact : (D.A.filter (q ∣ ·)).card ≤ (∏ b ∈ B_big, b).factorization q := by
      rw [Nat.factorization_prod_apply hB0]
      calc
        (D.A.filter (q ∣ ·)).card = (Bq q hq).card := (hBq_card q hq).symm
        _ = ∑ _b ∈ Bq q hq, 1 := by simp
        _ ≤ ∑ b ∈ Bq q hq, b.factorization q := by
          apply sum_le_sum
          intro b hb
          have hbd := (mem_filter.mp (hBq_sub q hq hb)).2
          have hb0 := hB0 b (hBq_sub_big hb)
          exact hqP.factorization_pos_of_dvd hb0 hbd
        _ ≤ ∑ b ∈ B_big, b.factorization q :=
          sum_le_sum_of_subset_of_nonneg hBq_sub_big (fun _ _ _ => Nat.zero_le _)
    exact hD_fact ▸ hB_fact

noncomputable def smallPrimes (D : Problem) : Finset ℕ :=
  D.primes.filter (fun p => p ≤ Nat.sqrt D.m)

def SmallFractionalCover (D : Problem) (y : ℕ → ℝ) : Prop :=
  (∀ b ∈ D.interval, 0 ≤ y b ∧ y b ≤ 1) ∧
  ∀ p ∈ smallPrimes D, demand D p ≤ ∑ b ∈ D.interval, (b.factorization p : ℝ) * y b

noncomputable def smallFractionalValue (D : Problem) : ℝ :=
  sInf {t : ℝ | ∃ y : ℕ → ℝ, SmallFractionalCover D y ∧ coverCost D y = t}

noncomputable def smallDualObjective (D : Problem) (z : ℕ → ℝ) : ℝ :=
  (∑ a ∈ D.A, weightedValuation (smallPrimes D) z a) -
    hingeSum (weightedValuation (smallPrimes D) z) 1 D.x D.m

lemma small_ones_cover (D : Problem) : SmallFractionalCover D (fun _ => 1) := by
  refine ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun p hp => ?_⟩
  exact (ones_cover D).2 p (mem_filter.mp hp).1

lemma small_fractional_min (D : Problem) :
    ∃ y : ℕ → ℝ, SmallFractionalCover D y ∧ coverCost D y = smallFractionalValue D := by
  classical
  let K : Set (D.interval → ℝ) := Set.Icc 0 1 ∩
    {y | ∀ p : smallPrimes D, demand D p.val ≤ ∑ b, (b.val.factorization p.val : ℝ) * y b}
  have hclosed : IsClosed {y : D.interval → ℝ | ∀ p : smallPrimes D,
      demand D p.val ≤ ∑ b, (b.val.factorization p.val : ℝ) * y b} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    exact isClosed_le continuous_const (by fun_prop)
  have hcompact : IsCompact K := isCompact_Icc.inter_right hclosed
  have hne : K.Nonempty := by
    refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun _ => le_rfl⟩, ?_⟩
    intro p
    rw [sum_coe_sort D.interval (fun b => (b.factorization p.val : ℝ) * 1)]
    exact (small_ones_cover D).2 p.val p.property
  have hcont : Continuous (fun y : D.interval → ℝ => ∑ b, y b) := by fun_prop
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  let y₀ : ℕ → ℝ := fun b => if h : b ∈ D.interval then y ⟨b, h⟩ else 0
  have heval (b : D.interval) : y₀ b.val = y b := by simp [y₀, b.property]
  have hfeas : SmallFractionalCover D y₀ := by
    refine ⟨fun b hb => ?_, fun p hp => ?_⟩
    · simpa only [y₀, dite_eq_left hb, Pi.zero_apply, Pi.one_apply] using
        And.intro (hy.1.1 ⟨b, hb⟩) (hy.1.2 ⟨b, hb⟩)
    · rw [← sum_coe_sort D.interval (fun b => (b.factorization p : ℝ) * y₀ b)]
      simpa only [heval] using hy.2 ⟨p, hp⟩
  have hcost : coverCost D y₀ = ∑ b, y b := by
    unfold coverCost
    rw [← sum_coe_sort D.interval y₀]
    simp only [heval]
  refine ⟨y₀, hfeas, le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨coverCost D y₀, y₀, hfeas, rfl⟩
    rintro t ⟨v, hv, rfl⟩
    have hvK : (fun b : D.interval => v b.val) ∈ K := by
      refine ⟨⟨fun b => (hv.1 b.val b.property).1, fun b => (hv.1 b.val b.property).2⟩, ?_⟩
      intro p
      rw [sum_coe_sort D.interval (fun b => (b.factorization p.val : ℝ) * v b)]
      exact hv.2 p.val p.property
    rw [hcost]
    exact (hmin hvK).trans_eq (sum_coe_sort D.interval v)
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro t ⟨v, hv, rfl⟩
      exact sum_nonneg (fun b hb => (hv.1 b hb).1)
    · exact ⟨y₀, hfeas, rfl⟩

lemma small_cover_rounding (D : Problem) (y : ℕ → ℝ) (hy : SmallFractionalCover D y) :
    ∃ B_small ⊆ D.interval,
      (∀ p ∈ smallPrimes D, D.product.factorization p ≤ (∏ b ∈ B_small, b).factorization p) ∧
      (B_small.card : ℝ) ≤ coverCost D y + (smallPrimes D).card := by
  classical
  obtain ⟨z, hz, hrow, hcost, hcount⟩ := cube_round
    (fun (p : smallPrimes D) (b : D.interval) => (b.val.factorization p.val : ℝ))
    (fun b : D.interval => y b.val) (fun b => hy.1 b.val b.property)
  let z₀ : ℕ → ℝ := fun b => if h : b ∈ D.interval then z ⟨b, h⟩ else 0
  have hz₀ (b : D.interval) : z₀ b.val = z b := by simp [z₀, b.property]
  have hfeas : SmallFractionalCover D z₀ := by
    refine ⟨?_, ?_⟩
    · intro b hb
      simpa only [z₀, dite_eq_left hb] using hz ⟨b, hb⟩
    · intro p hp
      have hh := hrow ⟨p, hp⟩
      have heq : (∑ b ∈ D.interval, (b.factorization p : ℝ) * z₀ b) =
          ∑ b ∈ D.interval, (b.factorization p : ℝ) * y b := by
        rw [← sum_coe_sort D.interval (fun b => (b.factorization p : ℝ) * z₀ b),
          ← sum_coe_sort D.interval (fun b => (b.factorization p : ℝ) * y b)]
        simpa only [hz₀] using hh
      rw [heq]
      exact hy.2 p hp
  have hcost₀ : coverCost D z₀ ≤ coverCost D y := by
    unfold coverCost
    rw [← sum_coe_sort D.interval z₀, ← sum_coe_sort D.interval y]
    simpa only [hz₀] using hcost
  have hcount₀ : fractionalCount D z₀ ≤ (smallPrimes D).card := by
    have heq : fractionalCount D z₀ = (fractionalIndices z).card := by
      have himage : (fractionalIndices z).image Subtype.val =
          D.interval.filter (fun b => 0 < z₀ b ∧ z₀ b < 1) := by
        ext b
        simp only [mem_image, fractionalIndices, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i.property, by simpa only [hz₀] using hi⟩
        · rintro ⟨hb, hfrac⟩
          exact ⟨⟨b, hb⟩, by simpa only [z₀, dite_eq_left hb] using hfrac, rfl⟩
      unfold fractionalCount
      rw [← himage, card_image_of_injective _ Subtype.val_injective]
    simpa only [heq, Fintype.card_coe] using hcount
  let B_small := roundedSet D z₀
  refine ⟨B_small, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    have hA0 : ∀ a ∈ D.A, a ≠ 0 := fun a ha => by have := D.two_le a ha; omega
    have hB0 : ∀ b ∈ B_small, b ≠ 0 := fun b hb => by
      have := (mem_Icc.mp (filter_subset _ _ hb)).1; omega
    have hdem : demand D p ≤ ∑ b ∈ B_small, (b.factorization p : ℝ) := by
      apply (hfeas.2 p hp).trans
      dsimp only [B_small, roundedSet]
      rw [sum_filter]
      apply sum_le_sum
      intro b hb
      by_cases hpos : 0 < z₀ b
      · rw [if_pos hpos]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hfeas.1 b hb).2
      · rw [if_neg hpos]
        have hz0 : z₀ b = 0 := le_antisymm (le_of_not_gt hpos) (hfeas.1 b hb).1
        rw [hz0, mul_zero]
    unfold demand at hdem
    unfold Problem.product
    rw [Nat.factorization_prod_apply hA0, Nat.factorization_prod_apply hB0]
    exact_mod_cast hdem
  · have hbound : ((B_small).card : ℝ) ≤ coverCost D z₀ + fractionalCount D z₀ := by
      unfold B_small roundedSet fractionalCount coverCost
      simp only [← sum_boole]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro b hb
      have hh := hfeas.1 b hb
      split_ifs <;> simp_all <;> linarith
    have hn : (fractionalCount D z₀ : ℝ) ≤ (smallPrimes D).card := by exact_mod_cast hcount₀
    linarith

lemma small_weak_dual (D : Problem) (z : ℕ → ℝ) (hz : ∀ p ∈ smallPrimes D, 0 ≤ z p)
    (y : ℕ → ℝ) (hy : SmallFractionalCover D y) :
    smallDualObjective D z ≤ coverCost D y := by
  have hc : (∑ a ∈ D.A, weightedValuation (smallPrimes D) z a) ≤
      ∑ b ∈ D.interval, weightedValuation (smallPrimes D) z b * y b := by
    rw [weighted_sum_swap]
    calc
      (∑ p ∈ smallPrimes D, z p * ∑ a ∈ D.A, (a.factorization p : ℝ)) ≤
          ∑ p ∈ smallPrimes D, z p * ∑ b ∈ D.interval, (b.factorization p : ℝ) * y b :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hy.2 p hp) (hz p hp))
      _ = ∑ b ∈ D.interval, weightedValuation (smallPrimes D) z b * y b := by
        simp only [mul_sum, weightedValuation, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro p _
        ring
  have hp : ∀ b ∈ D.interval, weightedValuation (smallPrimes D) z b * y b ≤
      y b + max (weightedValuation (smallPrimes D) z b - 1) 0 := by
    intro b hb
    have hyb := hy.1 b hb
    by_cases hw : weightedValuation (smallPrimes D) z b ≤ 1
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith)]; nlinarith
  have hs := sum_le_sum hp
  rw [sum_add_distrib] at hs
  unfold smallDualObjective hingeSum coverCost
  change (∑ a ∈ D.A, weightedValuation (smallPrimes D) z a) -
    (∑ b ∈ D.interval, max (weightedValuation (smallPrimes D) z b - 1) 0) ≤ ∑ b ∈ D.interval, y b
  linarith

lemma small_weak_dual_value (D : Problem) (z : ℕ → ℝ) (hz : ∀ p ∈ smallPrimes D, 0 ≤ z p) :
    smallDualObjective D z ≤ smallFractionalValue D := by
  apply le_csInf
  · exact ⟨coverCost D (fun _ => 1), ⟨fun _ => 1, small_ones_cover D, rfl⟩⟩
  rintro t ⟨y, hy, rfl⟩
  exact small_weak_dual D z hz y hy

lemma small_clip_dual (D : Problem) (z : ℕ → ℝ) (hz : ∀ p ∈ smallPrimes D, 0 ≤ z p) :
    smallDualObjective D z ≤ smallDualObjective D (fun p => min (z p) 1) := by
  let P := smallPrimes D
  let zc : ℕ → ℝ := fun p => min (z p) 1
  let dz : ℕ → ℝ := fun p => z p - zc p
  have hdz : ∀ p ∈ P, 0 ≤ dz p := fun p _ => sub_nonneg.mpr (min_le_left _ _)
  have hdemand : (∑ a ∈ D.A, weightedValuation P dz a) ≤
      ∑ b ∈ D.interval, weightedValuation P dz b := by
    rw [weighted_sum_swap, weighted_sum_swap]
    apply sum_le_sum
    intro p hp
    have h := (small_ones_cover D).2 p hp
    simp only [mul_one] at h
    exact mul_le_mul_of_nonneg_left h (hdz p hp)
  have hdiff (n : ℕ) : weightedValuation P dz n =
      weightedValuation P z n - weightedValuation P zc n := by
    simp only [weightedValuation, dz, sub_mul, sum_sub_distrib]
  simp_rw [hdiff, sum_sub_distrib] at hdemand
  have hhinge : hingeSum (weightedValuation P z) 1 D.x D.m =
      hingeSum (weightedValuation P zc) 1 D.x D.m +
      ((∑ b ∈ D.interval, weightedValuation P z b) -
        ∑ b ∈ D.interval, weightedValuation P zc b) := by
    unfold hingeSum
    simp_rw [clip_hinge P z hz, sum_add_distrib, sum_sub_distrib]
    rfl
  unfold smallDualObjective
  change (∑ a ∈ D.A, weightedValuation P z a) - hingeSum (weightedValuation P z) 1 D.x D.m ≤
    (∑ a ∈ D.A, weightedValuation P zc a) - hingeSum (weightedValuation P zc) 1 D.x D.m
  rw [hhinge]
  linarith

noncomputable def smallFiniteDual (D : Problem) (z : smallPrimes D → ℝ) : ℝ :=
  (∑ p, z p * demand D p.val) - ∑ b : D.interval,
    max ((∑ p : smallPrimes D, z p * (b.val.factorization p.val : ℝ)) - 1) 0

lemma smallFiniteDual_eq (D : Problem) (z : smallPrimes D → ℝ) (z₀ : ℕ → ℝ)
    (hz : ∀ p : smallPrimes D, z₀ p.val = z p) : smallFiniteDual D z = smallDualObjective D z₀ := by
  unfold smallFiniteDual smallDualObjective
  rw [weighted_sum_swap]
  unfold hingeSum
  change _ = (∑ p ∈ smallPrimes D, z₀ p * demand D p) -
    ∑ b ∈ D.interval, max (weightedValuation (smallPrimes D) z₀ b - 1) 0
  rw [← sum_coe_sort (smallPrimes D) (fun p => z₀ p * demand D p),
    ← sum_coe_sort D.interval (fun b => max (weightedValuation (smallPrimes D) z₀ b - 1) 0)]
  simp only [hz]
  congr 1
  apply sum_congr rfl
  intro b _
  congr 2
  unfold weightedValuation
  rw [← sum_coe_sort (smallPrimes D) (fun p => z₀ p * (b.val.factorization p : ℝ))]
  simp only [hz]

lemma small_dual_above (D : Problem) (r : ℝ) (hr : r < smallFractionalValue D) :
    ∃ z : ℕ → ℝ, (∀ p ∈ smallPrimes D, 0 ≤ z p) ∧ r < smallDualObjective D z := by
  classical
  have hfeas : ∃ y : D.interval → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      ∀ p : smallPrimes D, demand D p.val ≤ ∑ b, (b.val.factorization p.val : ℝ) * y b := by
    refine ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro p
    have h := (small_ones_cover D).2 p.val p.property
    rw [sum_coe_sort D.interval (fun b => (b.factorization p.val : ℝ) * 1)]
    exact h
  have hstrict (y : D.interval → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
      (hc : ∀ p : smallPrimes D, demand D p.val ≤ ∑ b, (b.val.factorization p.val : ℝ) * y b) :
      r < ∑ i, y i := by
    let y₀ : ℕ → ℝ := fun i => if h : i ∈ D.interval then y ⟨i, h⟩ else 0
    have hy₀ (i : D.interval) : y₀ i.val = y i := by simp [y₀, i.property]
    have hcover : SmallFractionalCover D y₀ := by
      refine ⟨fun i hi => ?_, fun p hp => ?_⟩
      · simpa only [y₀, dite_eq_left hi] using hy ⟨i, hi⟩
      · rw [← sum_coe_sort D.interval (fun b => (b.factorization p : ℝ) * y₀ b)]
        simpa only [hy₀] using hc ⟨p, hp⟩
    have hval : smallFractionalValue D ≤ coverCost D y₀ := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro t ⟨v, hv, rfl⟩
        exact sum_nonneg (fun i hi => (hv.1 i hi).1)
      · exact ⟨y₀, hcover, rfl⟩
    have hcost : coverCost D y₀ = ∑ i, y i := by
      unfold coverCost
      rw [← sum_coe_sort D.interval y₀]
      simp only [hy₀]
    exact hr.trans_le (hcost ▸ hval)
  obtain ⟨z, hz, hobj⟩ := separating_dual
    (fun (p : smallPrimes D) (b : D.interval) => (b.val.factorization p.val : ℝ))
    (fun p : smallPrimes D => demand D p.val) r hfeas hstrict
  let z₀ : ℕ → ℝ := fun p => if h : p ∈ smallPrimes D then z ⟨p, h⟩ else 0
  have hz₀ (p : smallPrimes D) : z₀ p.val = z p := by simp [z₀, p.property]
  refine ⟨z₀, ?_, ?_⟩
  · intro p hp
    simpa only [z₀, dite_eq_left hp] using hz ⟨p, hp⟩
  · exact (smallFiniteDual_eq D z z₀ hz₀) ▸ hobj

theorem small_dual (D : Problem) :
    ∃ z : ℕ → ℝ, (∀ p ∈ smallPrimes D, 0 ≤ z p ∧ z p ≤ 1) ∧
      smallFractionalValue D = smallDualObjective D z := by
  classical
  have hcont : Continuous (smallFiniteDual D) := by
    unfold smallFiniteDual
    fun_prop
  have hcompact : IsCompact (Set.Icc (0 : smallPrimes D → ℝ) 1) := isCompact_Icc
  have hnonempty : (Set.Icc (0 : smallPrimes D → ℝ) 1).Nonempty := ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hnonempty hcont.continuousOn
  let z₀ : ℕ → ℝ := fun p => if h : p ∈ smallPrimes D then z ⟨p, h⟩ else 0
  have hz₀ (p : smallPrimes D) : z₀ p.val = z p := by simp [z₀, p.property]
  have hbounds : ∀ p ∈ smallPrimes D, 0 ≤ z₀ p ∧ z₀ p ≤ 1 := by
    intro p hp
    have hh : 0 ≤ z ⟨p, hp⟩ ∧ z ⟨p, hp⟩ ≤ 1 := ⟨hz.1 ⟨p, hp⟩, hz.2 ⟨p, hp⟩⟩
    simpa only [z₀, dite_eq_left hp] using hh
  have hglobal : ∀ z' : ℕ → ℝ, (∀ p ∈ smallPrimes D, 0 ≤ z' p) →
      smallDualObjective D z' ≤ smallDualObjective D z₀ := by
    intro z' hz'
    let zc : smallPrimes D → ℝ := fun p => min (z' p.val) 1
    have hzc : zc ∈ Set.Icc 0 1 :=
      ⟨fun p => le_min (hz' p.val p.property) zero_le_one, fun p => min_le_right _ _⟩
    have hh : smallFiniteDual D zc ≤ smallFiniteDual D z := hmax hzc
    have hleft := smallFiniteDual_eq D zc (fun p => min (z' p) 1) (fun _ => rfl)
    have hright := smallFiniteDual_eq D z z₀ hz₀
    rw [hleft, hright] at hh
    exact (small_clip_dual D z' hz').trans hh
  refine ⟨z₀, hbounds, le_antisymm ?_ ?_⟩
  · by_contra hbad
    obtain ⟨v, hv, hgt⟩ := small_dual_above D (smallDualObjective D z₀) (lt_of_not_ge hbad)
    exact (not_lt_of_ge (hglobal v hv)) hgt
  · exact small_weak_dual_value D z₀ (fun p hp => (hbounds p hp).1)

lemma weighted_split_hinge (c : ℝ) (hc : SplitHinge c)
    (z : Weight) (m : ℕ) (hm : 1 ≤ m) (hsupp : ∀ p ∈ z.primes, p ≤ Nat.sqrt m) (x : ℕ) :
    splitHingeSum (w z) c m ≤ hingeSum (w z) 1 x m := by
  have hatoms : splitHingeSum (Erdos708H17.S (Erdos708H17.toCore (ofWeight z m))) c m ≤
      Erdos708H17.hingeSum (Erdos708H17.S (Erdos708H17.toCore (ofWeight z m))) 1 x m := by
    apply hc (Erdos708H17.toCore (ofWeight z m)) m x hm
    intro a ha
    have ha' : a ∈ weightAtoms z m := ha
    exact hsupp a.1 (mem_product.mp ha').1
  have hS : ∀ k ∈ Icc 1 m,
      Erdos708H17.S (Erdos708H17.toCore (ofWeight z m)) k = capped z k := by
    intro k hk
    rw [Erdos708H17.toCore_value]
    exact ofWeight_capped_eq z m k hk
  have hS_le : ∀ b ∈ Icc (x + 1) (x + m),
      Erdos708H17.S (Erdos708H17.toCore (ofWeight z m)) b ≤ capped z b := by
    intro b hb
    rw [Erdos708H17.toCore_value]
    exact ofWeight_capped_le z m b (by have := (mem_Icc.mp hb).1; omega)
  have hcap : splitHingeSum (capped z) c m ≤ hingeSum (capped z) 1 x m := by
    have hL : splitHingeSum (Erdos708H17.S (Erdos708H17.toCore (ofWeight z m))) c m =
        splitHingeSum (capped z) c m := by
      unfold splitHingeSum
      apply sum_congr rfl
      intro k hk
      rw [hS k hk]
    have hR : Erdos708H17.hingeSum (Erdos708H17.S (Erdos708H17.toCore (ofWeight z m))) 1 x m ≤
        hingeSum (capped z) 1 x m := by
      unfold Erdos708H17.hingeSum hingeSum
      apply sum_le_sum
      intro b hb
      exact max_le_max (sub_le_sub_right (hS_le b hb) 1) le_rfl
    rw [hL] at hatoms
    exact hatoms.trans hR
  have hL : splitHingeSum (w z) c m ≤ (∑ k ∈ Icc 1 m, excess z k) + splitHingeSum (capped z) c m := by
    have h := sum_le_sum (s := Icc 1 m) (fun k _ => peel_left z k (splitThreshold c m k))
    rw [sum_add_distrib] at h
    exact h
  have hR : hingeSum (w z) 1 x m = (∑ b ∈ Icc (x + 1) (x + m), excess z b) + hingeSum (capped z) 1 x m := by
    unfold hingeSum
    simp_rw [peel_right, sum_add_distrib]
  have he := excess_window z m x
  rw [hR]
  linarith

lemma smallPrimes_card_le (D : Problem) : (smallPrimes D).card ≤ Nat.sqrt D.m := by
  have hsub : smallPrimes D ⊆ Icc 1 (Nat.sqrt D.m) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hle := (mem_filter.mp hp).2
    exact mem_Icc.mpr ⟨hprime.one_le, hle⟩
  calc
    (smallPrimes D).card ≤ (Icc 1 (Nat.sqrt D.m)).card := card_le_card hsub
    _ = Nat.sqrt D.m := by simp

/-- **Theorem 1 (Large-Prime Split Reduction):**
A Split-Hinge `(H^{split, S}_{c, c-1})` on primes `≤ √m` implies `g(A, x) ≤ c n + √m`. -/
theorem bound_of_split_hinge (c : ℝ) (hsplit : SplitHinge c) (D : Problem) :
    ∃ B, Covers D B ∧ (B.card : ℝ) ≤ c * D.n + Nat.sqrt D.m := by
  classical
  obtain ⟨B_big, hB_big_sub, hB_big_card, hB_big_dvd⟩ := cover_large_primes D
  obtain ⟨y, hy, hcost⟩ := small_fractional_min D
  obtain ⟨B_small, hB_small_sub, hB_small_dvd, hB_small_card⟩ := small_cover_rounding D y hy
  obtain ⟨v, hv, hdual⟩ := small_dual D
  let z : Weight := ⟨smallPrimes D, v,
    fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, hv⟩
  have hm : 1 ≤ D.m := by
    have hh := D.two_le D.m (max'_mem D.A D.nonempty)
    omega
  have hsupp : ∀ p ∈ z.primes, p ≤ Nat.sqrt D.m := fun p hp => (mem_filter.mp hp).2
  have hH := weighted_split_hinge c hsplit z D.m hm hsupp D.x
  let A_big := D.A.filter (hasLargePrime D.m)
  let A_small := D.A \ A_big
  have hsum : (∑ a ∈ D.A, w z a) ≤
      (c - 1) * (A_big.card : ℝ) + c * (A_small.card : ℝ) + splitHingeSum (w z) c D.m := by
    have hA_big : (∑ a ∈ A_big, w z a) ≤
        (c - 1) * (A_big.card : ℝ) + ∑ a ∈ A_big, max (w z a - splitThreshold c D.m a) 0 := by
      calc
        (∑ a ∈ A_big, w z a) ≤ ∑ a ∈ A_big, ((c - 1) + max (w z a - splitThreshold c D.m a) 0) := by
          apply sum_le_sum
          intro a ha
          have ha_big : hasLargePrime D.m a := (mem_filter.mp ha).2
          have hth : splitThreshold c D.m a = c - 1 := by simp [splitThreshold, ha_big]
          rw [hth]
          have := le_max_left (w z a - (c - 1)) 0
          linarith
        _ = (c - 1) * (A_big.card : ℝ) + ∑ a ∈ A_big, max (w z a - splitThreshold c D.m a) 0 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (c - 1)]
    have hA_small : (∑ a ∈ A_small, w z a) ≤
        c * (A_small.card : ℝ) + ∑ a ∈ A_small, max (w z a - splitThreshold c D.m a) 0 := by
      calc
        (∑ a ∈ A_small, w z a) ≤ ∑ a ∈ A_small, (c + max (w z a - splitThreshold c D.m a) 0) := by
          apply sum_le_sum
          intro a ha
          have ha_nbig : ¬ hasLargePrime D.m a := by
            intro h
            exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
          have hth : splitThreshold c D.m a = c := by simp [splitThreshold, ha_nbig]
          rw [hth]
          have := le_max_left (w z a - c) 0
          linarith
        _ = c * (A_small.card : ℝ) + ∑ a ∈ A_small, max (w z a - splitThreshold c D.m a) 0 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm c]
    have hsplitA := (sum_sdiff (filter_subset (hasLargePrime D.m) D.A) (f := w z)).symm
    have hsplitH := (sum_sdiff (filter_subset (hasLargePrime D.m) D.A)
      (f := fun a => max (w z a - splitThreshold c D.m a) 0)).symm
    have hsubset : (∑ a ∈ D.A, max (w z a - splitThreshold c D.m a) 0) ≤
        splitHingeSum (w z) c D.m :=
      sum_le_sum_of_subset_of_nonneg (problem_subset_initial D) (fun _ _ _ => le_max_right _ _)
    change (∑ a ∈ D.A, w z a) ≤ _
    rw [hsplitA]
    dsimp [A_big, A_small] at hA_big hA_small ⊢
    linarith
  have htau : smallFractionalValue D ≤ (c - 1) * (A_big.card : ℝ) + c * (A_small.card : ℝ) := by
    rw [hdual]
    change (∑ a ∈ D.A, w z a) - hingeSum (w z) 1 D.x D.m ≤ _
    linarith
  let B := B_big ∪ B_small
  have hB_sub : B ⊆ D.interval := union_subset hB_big_sub hB_small_sub
  have hB_dvd : D.product ∣ ∏ b ∈ B, b := by
    have hA0 : ∀ a ∈ D.A, a ≠ 0 := fun a ha => by have := D.two_le a ha; omega
    have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb => by have := (mem_Icc.mp (hB_sub hb)).1; omega
    have hBbig0 : ∀ b ∈ B_big, b ≠ 0 := fun b hb => hB0 b (mem_union_left _ hb)
    have hBsmall0 : ∀ b ∈ B_small, b ≠ 0 := fun b hb => hB0 b (mem_union_right _ hb)
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA0) (prod_ne_zero_iff.mpr hB0)).mp
    intro p
    by_cases hp : p ∈ D.primes
    · by_cases hbig : Nat.sqrt D.m < p
      · have hp_big : p ∈ D.primes.filter (fun q => Nat.sqrt D.m < q) := mem_filter.mpr ⟨hp, hbig⟩
        have h1 := hB_big_dvd p hp_big
        have h2 : (∏ b ∈ B_big, b).factorization p ≤ (∏ b ∈ B, b).factorization p := by
          rw [Nat.factorization_prod_apply hBbig0, Nat.factorization_prod_apply hB0]
          exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
        exact h1.trans h2
      · have hp_small : p ∈ smallPrimes D := mem_filter.mpr ⟨hp, by omega⟩
        have h1 := hB_small_dvd p hp_small
        have h2 : (∏ b ∈ B_small, b).factorization p ≤ (∏ b ∈ B, b).factorization p := by
          rw [Nat.factorization_prod_apply hBsmall0, Nat.factorization_prod_apply hB0]
          exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => Nat.zero_le _)
        exact h1.trans h2
    · have hzero : D.product.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      change D.product.factorization p ≤ _
      rw [hzero]
      exact Nat.zero_le _
  refine ⟨B, ⟨hB_sub, hB_dvd⟩, ?_⟩
  have hcard_split : A_big.card + A_small.card = D.n := by
    have := card_sdiff_add_card_eq_card (filter_subset (hasLargePrime D.m) D.A)
    dsimp only [A_big, A_small, Problem.n]
    omega
  have hn_eq : (A_big.card : ℝ) + (A_small.card : ℝ) = D.n := by exact_mod_cast hcard_split
  have hB_union : (B.card : ℝ) ≤ B_big.card + B_small.card := by exact_mod_cast card_union_le B_big B_small
  have hB_big_R : (B_big.card : ℝ) ≤ A_big.card := by exact_mod_cast hB_big_card
  have hP_le : ((smallPrimes D).card : ℝ) ≤ Nat.sqrt D.m := by exact_mod_cast smallPrimes_card_le D
  have hexp : (c - 1) * (A_big.card : ℝ) + c * (A_small.card : ℝ) = c * D.n - A_big.card := by
    rw [← hn_eq]; ring
  rw [hcost] at hB_small_card
  linarith

end Erdos708Split
