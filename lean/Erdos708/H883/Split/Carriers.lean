import Erdos708.H883.Split.CarrierBudget
import Erdos708.H97.Proofs.ExponentialMoment
import Erdos708.H97.Proofs.ScalarHinge
import Erdos708.H97.Proofs.ScalarConstants
import Erdos708.H97.Proofs.Chernoff

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split.Rounded8
noncomputable section
attribute [local instance] Classical.propDecidable

lemma cap_moment8 (A : AtomSystem) (m N r : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (s : Finset ℕ) (_hs : s ⊆ primes A) :
    (∑ n ∈ Icc 1 N, esymm s (fun p => min (bp A m p n) θ / θ) r) ≤
      (N : ℝ) * (HB A m / θ) ^ r / (Nat.factorial r : ℝ) := by
  classical
  let C := unitCap A m θ hθ
  have hcomp (p n : ℕ) : min (bp A m p n) θ / θ = component C p n :=
    (unitCap_component A m p n θ hθ).symm
  have hmono (n : ℕ) : esymm s (fun p => component C p n) r ≤
      esymm (primes C) (fun p => component C p n) r := by
    let t := s ∪ primes C
    have hst : s.powersetCard r ⊆ t.powersetCard r := powersetCard_mono subset_union_left
    have hCt : (primes C).powersetCard r ⊆ t.powersetCard r := powersetCard_mono subset_union_right
    apply le_trans (sum_le_sum_of_subset_of_nonneg hst
      (fun u _ _ => prod_nonneg (fun p _ => Erdos708H17.Proofs.component_nonneg C p n)))
    apply le_of_eq
    symm
    apply sum_subset hCt
    intro u hu hnot
    have hn : ¬ u ⊆ primes C := by
      intro hh
      exact hnot (mem_powersetCard.mpr ⟨hh, (mem_powersetCard.mp hu).2⟩)
    obtain ⟨p, hpu, hpC⟩ := not_subset.mp hn
    exact prod_eq_zero hpu (Erdos708H17.Proofs.component_eq_zero_of_not_mem C p n hpC)
  simp_rw [hcomp]
  apply (sum_le_sum (fun n _ => hmono n)).trans
  apply (Erdos708H17.Proofs.atom_moment C N r).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀
  · exact sum_nonneg (fun a ha => div_nonneg (C.weight_nonneg a ha) (by positivity))
  · exact unitCap_mean A m θ hθ

end
end Erdos708H883Split.Rounded8

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

lemma prime_dvd_carrier8 (A : AtomSystem) (m P p : ℕ) (hP : P ∈ carriers8 A m)
    (hp : Nat.Prime p) : p ∣ P ↔ ∃ a ∈ Rounded8.effective (small A m) m P, a.1 = p := by
  conv_lhs => rw [(carrier_data8 A m P hP).2.1]
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨a, ha, hpa⟩
    have hap := (Rounded8.carrier_retained_prime (small A m) m (mem_filter.mp ha).1).1
    exact ⟨a, ha, ((Nat.prime_dvd_prime_iff_eq hp hap).mp (hp.dvd_of_dvd_pow hpa)).symm⟩
  · rintro ⟨a, ha, hap⟩
    refine ⟨a, ha, ?_⟩
    have hj := (Rounded8.carrier_retained_prime (small A m) m (mem_filter.mp ha).1).2
    dsimp only [Rounded8.modulus]
    rw [hap]
    exact dvd_pow_self p (by omega : a.2 ≠ 0)

lemma bp8_on_carrier_prime (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m)
    (p : ℕ) (hp : p.Prime) (hpP : p ∣ carrierAt8 A m k) :
    bp8 A m p k = bp8 A m p (carrierAt8 A m k) := by
  have hP : carrierAt8 A m k ∈ carriers8 A m := mem_image_of_mem _ hk
  obtain ⟨a, ha, hap⟩ := (prime_dvd_carrier8 A m _ p hP hp).mp hpP
  unfold bp8
  rw [← hap, Rounded8.effective_value_eq_bp (small A m) m k a
    (Rounded8.effective_prefix_subset (small A m) m k (carrierLength8 A m k) ha),
    Rounded8.effective_value_eq_bp (small A m) m _ a ha]

lemma carrier_divides8 (A : AtomSystem) (m k : ℕ) : carrierAt8 A m k ∣ k :=
  Rounded8.prefix_dvd (small A m) m k (carrierLength8 A m k)

lemma carrier_split8 (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m) :
    B8 A m k = mu8 A m (carrierAt8 A m k) +
      ∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ carrierAt8 A m k),
        bp8 A m p (k / carrierAt8 A m k) := by
  classical
  let P := carrierAt8 A m k
  have hdiv : P ∣ k := carrier_divides8 A m k
  have hkeq : P * (k / P) = k := Nat.mul_div_cancel' hdiv
  have hin : (∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => p ∣ P), bp8 A m p k) =
      mu8 A m P := by
    calc
      _ = ∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => p ∣ P), bp8 A m p P := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨a, ha, hap⟩ := mem_image.mp (mem_filter.mp hp).1
        have hprime : Nat.Prime p := hap ▸ ((small A m).prime_of_mem a ha).1
        exact bp8_on_carrier_prime A m k hk p hprime (mem_filter.mp hp).2
      _ = _ := by
        change _ = ∑ p ∈ Rounded8.primes (small A m), bp8 A m p P
        apply sum_subset (filter_subset _ _)
        intro p hp hn
        exact Rounded8.bp_zero_of_not_dvd (small A m) m p P (fun h => hn (mem_filter.mpr ⟨hp, h⟩))
  calc
    _ = (∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => p ∣ P), bp8 A m p k) +
        ∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P), bp8 A m p k :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ = _ := by
      rw [hin]
      congr 1
      apply sum_congr rfl
      intro p hp
      change Rounded8.bp (small A m) m p k = Rounded8.bp (small A m) m p (k / P)
      conv_lhs => rw [← hkeq]
      exact Rounded8.bp_remove_coprime (small A m) m P p _ (mem_filter.mp hp).2

lemma outside_value_le_theta8 (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m)
    {a : ℕ × ℕ} (ha : a ∈ Rounded8.effective (small A m) m k)
    (haP : ¬ a.1 ∣ carrierAt8 A m k) :
    (Rounded8.levelValue (small A m) a : ℝ) ≤ theta8 A m (carrierAt8 A m k) := by
  let P := carrierAt8 A m k
  let l := Rounded8.effectiveList (small A m) m k
  let i := carrierLength8 A m k
  have hP : P ∈ carriers8 A m := mem_image_of_mem _ hk
  have hpre : (Rounded8.prefixLevels (small A m) m k i).toFinset = Rounded8.effective (small A m) m P := by
    have he := congrArg List.toFinset (Rounded8.effectiveList_prefix (small A m) m k i)
    rw [Rounded8.effectiveList, Rounded8.orderedLevels_toFinset] at he
    exact he.symm
  have hnot : a ∉ Rounded8.prefixLevels (small A m) m k i := by
    intro hh
    have he : a ∈ Rounded8.effective (small A m) m P := hpre ▸ List.mem_toFinset.mpr hh
    exact haP ((prime_dvd_carrier8 A m P a.1 hP
      (Rounded8.carrier_retained_prime (small A m) m (mem_filter.mp ha).1).1).mpr ⟨a, he, rfl⟩)
  have hal : a ∈ l := by
    apply List.mem_toFinset.mp
    simpa only [l, Rounded8.effectiveList, Rounded8.orderedLevels_toFinset] using ha
  have hadrop : a ∈ l.drop i := by
    have hh : a ∈ l.take i ++ l.drop i := by rw [List.take_append_drop]; exact hal
    exact (List.mem_append.mp hh).resolve_left hnot
  have hlast : lastLevel8 A m P ∈ l.take i := by
    apply List.mem_toFinset.mp
    rw [show l.take i = Rounded8.prefixLevels (small A m) m k i from rfl, hpre]
    exact (carrier_data8 A m P hP).1
  have hord : l.Pairwise (fun a b => Rounded8.orderKey (small A m) a ≤ Rounded8.orderKey (small A m) b) := by
    have hh : (l.map (Rounded8.orderKey (small A m))).Pairwise (· ≤ ·) := by
      rw [show l = Rounded8.orderedLevels (small A m) (Rounded8.effective (small A m) m k) from rfl,
        Rounded8.map_orderedLevels]
      convert pairwise_sort ((Rounded8.effective (small A m) m k).image (Rounded8.orderKey (small A m))) (· ≤ ·) using 1
    simpa only [List.pairwise_map] using hh
  rw [← List.take_append_drop i l] at hord
  have hkey := (List.pairwise_append.mp hord).2.2 _ hlast _ hadrop
  have hheight : Rounded8.levelHeight (small A m) (lastLevel8 A m P) ≤ Rounded8.levelHeight (small A m) a :=
    Prod.Lex.monotone_fst _ _ hkey
  exact_mod_cast Rounded8.level8_antitone hheight

lemma bp8_outside_le_theta8 (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m)
    (p : ℕ) (hpP : ¬ p ∣ carrierAt8 A m k) :
    bp8 A m p (k / carrierAt8 A m k) ≤ theta8 A m (carrierAt8 A m k) := by
  classical
  have hdiv := carrier_divides8 A m k
  have heq := Nat.mul_div_cancel' hdiv
  unfold bp8
  rw [← Rounded8.bp_remove_coprime (small A m) m _ p _ hpP, heq]
  by_cases hh : ((Rounded8.effective (small A m) m k).filter (fun a => a.1 = p)).Nonempty
  · obtain ⟨a, ha⟩ := hh
    rw [← (mem_filter.mp ha).2, Rounded8.effective_value_eq_bp (small A m) m k a (mem_filter.mp ha).1]
    exact outside_value_le_theta8 A m k hk (mem_filter.mp ha).1 ((mem_filter.mp ha).2 ▸ hpP)
  · rw [Rounded8.bp_eq_effective_sum, not_nonempty_iff_eq_empty.mp hh, sum_empty]
    exact (theta8_pos A m _).le

lemma total_carried_mass8 (A : AtomSystem) (m : ℕ) :
    (∑ P ∈ carriers8 A m, M8 A m P) = LB8 A m := by
  classical
  calc
    _ = ∑ P ∈ (hot8 A m).image (carrierAt8 A m),
        ∑ k ∈ (hot8 A m).filter (fun k => carrierAt8 A m k = P), (B8 A m k - T) := rfl
    _ = ∑ k ∈ hot8 A m, (B8 A m k - T) := by
      rw [sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem (carrierAt8 A m) hk)]
    _ = ∑ k ∈ Icc 1 m, if T < B8 A m k then B8 A m k - T else 0 := by rw [hot8, sum_filter]
    _ = LB8 A m := by
      unfold LB8 hingeSum
      simp only [zero_add]
      apply sum_congr rfl
      intro k _
      split_ifs with h
      · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
      · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm

lemma mass_le_sum8 (A : AtomSystem) (m P : ℕ) (f : ℕ → ℝ)
    (hf : ∀ u, 0 ≤ f u)
    (hpoint : ∀ k ∈ hot8 A m, carrierAt8 A m k = P → B8 A m k - T ≤ f (k / P)) :
    M8 A m P ≤ ∑ u ∈ Icc 1 (nu m P), f u := by
  classical
  let s := (hot8 A m).filter (fun k => carrierAt8 A m k = P)
  have hdiv (k : ℕ) (hk : k ∈ s) : P ∣ k := by
    rw [← (mem_filter.mp hk).2]
    exact carrier_divides8 A m k
  have hmap : ∀ k ∈ s, k / P ∈ Icc 1 (nu m P) := by
    intro k hk
    have hkm := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1
    have heq : P * (k / P) = k := Nat.mul_div_cancel' (hdiv k hk)
    refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hkm.2⟩
    have hh : k / P ≠ 0 := by intro hz; rw [hz, mul_zero] at heq; omega
    exact Nat.one_le_iff_ne_zero.mpr hh
  have hinj : Set.InjOn (fun k => k / P) (s : Set ℕ) := by
    intro k hk l hl he
    calc
      k = P * (k / P) := (Nat.mul_div_cancel' (hdiv k hk)).symm
      _ = P * (l / P) := congrArg (P * ·) he
      _ = l := Nat.mul_div_cancel' (hdiv l hl)
  calc
    _ ≤ ∑ k ∈ s, f (k / P) := sum_le_sum (fun k hk => hpoint k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    _ = ∑ u ∈ s.image (fun k => k / P), f u := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun u _ _ => hf u)

lemma source_cofactor_ge_210_8 (A : AtomSystem) (m k : ℕ) (hk : k ∈ hot8 A m) :
    210 ≤ k / carrierAt8 A m k := by
  classical
  let P := carrierAt8 A m k
  let u := k / P
  let s := (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P)
  let t := s.filter (fun p => 0 < bp8 A m p u)
  have hP : P ∈ carriers8 A m := mem_image_of_mem _ hk
  have hsplit := carrier_split8 A m k hk
  have hmu : mu8 A m P ≤ 2 := (carrier_mu_upper8 A m P hP).trans (by linarith [theta8_le_one A m P])
  have hh : T < B8 A m k := (mem_filter.mp hk).2
  have hmass : 3 < ∑ p ∈ s, bp8 A m p u := by
    change B8 A m k = mu8 A m P + ∑ p ∈ s, bp8 A m p u at hsplit
    norm_num [T] at hh
    linarith
  have hsum : (∑ p ∈ s, bp8 A m p u) = ∑ p ∈ t, bp8 A m p u := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hnp : ¬ 0 < bp8 A m p u := fun h => hn (mem_filter.mpr ⟨hp, h⟩)
    exact le_antisymm (le_of_not_gt hnp) (Rounded8.bp_nonneg (small A m) m p u)
  have hcard : 4 ≤ t.card := by
    have hs : (∑ p ∈ t, bp8 A m p u) ≤ (t.card : ℝ) := by
      calc
        _ ≤ ∑ _p ∈ t, (1 : ℝ) := sum_le_sum (fun p _ => Rounded8.bp_le_one (small A m) m p u)
        _ = _ := by simp
    rw [hsum] at hmass
    have hc : (3 : ℝ) < t.card := hmass.trans_le hs
    have hc' : 3 < t.card := by exact_mod_cast hc
    omega
  have hp (p : ℕ) (hp : p ∈ t) : Nat.Prime p := by
    obtain ⟨a, ha, he⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact he ▸ ((small A m).prime_of_mem a ha).1
  have hdiv (p : ℕ) (hp : p ∈ t) : p ∣ u := by
    by_contra hn
    have hz := Rounded8.bp_zero_of_not_dvd (small A m) m p u hn
    have hh := (mem_filter.mp hp).2
    change 0 < Rounded8.bp (small A m) m p u at hh
    rw [hz] at hh
    exact (lt_irrefl 0) hh
  have hprod := Erdos708H17.Proofs.prime_product_lower t hp 4 hcard ![2, 3, 5, 7] (by decide)
  norm_num [Fin.prod_univ_succ] at hprod
  have hprodd : (∏ p ∈ t, p) ∣ u := by
    apply prod_dvd_of_isRelPrime
    · intro p hpt q hqt hpq
      exact Nat.coprime_iff_isRelPrime.mp ((hp p hpt).coprime_iff_not_dvd.mpr
        (fun h => hpq ((Nat.prime_dvd_prime_iff_eq (hp p hpt) (hp q hqt)).mp h)))
    · exact hdiv
  have hu : 0 < u := by
    have he : P * (k / P) = k := Nat.mul_div_cancel' (carrier_divides8 A m k)
    have hk0 := (mem_Icc.mp (mem_filter.mp hk).1).1
    change 0 < k / P
    by_contra hn
    have hz : (k / P : ℕ) = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, mul_zero] at he
    omega
  exact hprod.trans (Nat.le_of_dvd hu hprodd)

lemma carrier_nu_ge_210_8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) : 210 ≤ nu m P := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hP
  exact (source_cofactor_ge_210_8 A m k hk).trans
    (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hk).1).2)

lemma carrier_nu_pos8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) : 0 < nu m P := by
  have := carrier_nu_ge_210_8 A m P hP
  omega

lemma coeff8_nonneg (A : AtomSystem) (m P : ℕ) : 0 ≤ coeff8 A m P := by
  unfold coeff8 M8
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro k hk
  exact sub_nonneg.mpr (mem_filter.mp (mem_filter.mp hk).1).2.le

lemma carrier_parameter_bounds8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    3 ≤ (T - mu8 A m P) / theta8 A m P := by
  have hθ := theta8_pos A m P
  have hθ1 := theta8_le_one A m P
  have hmu := carrier_mu_upper8 A m P hP
  apply (le_div_iff₀ hθ).mpr
  norm_num [T]
  linarith

lemma coefficient_moment_bound8 (A : AtomSystem) (m : ℕ) (hH : H A m < Hstar)
    (P : ℕ) (hP : P ∈ carriers8 A m) (r : ℕ) (hr : 2 ≤ r)
    (hra : (r : ℝ) - 1 ≤ (T - mu8 A m P) / theta8 A m P) :
    coeff8 A m P ≤ momentBound8 (theta8 A m P) (mu8 A m P) r := by
  let θ := theta8 A m P
  let a := (T - mu8 A m P) / θ
  let C := Erdos708H97.hingeMajorant a r
  let s := (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P)
  let u := fun j p => min (bp8 A m p j) θ / θ
  let e := fun j => esymm s (u j) r
  have hθ : 0 < θ := theta8_pos A m P
  have hC : 0 ≤ C :=
    div_nonneg (sub_nonneg.mpr (Erdos708H97.Proofs.maximizingVertex_bounds a r hr hra).2.1.le) (Nat.cast_nonneg _)
  have he (j : ℕ) : 0 ≤ e j := Erdos708H17.Proofs.esymm_nonneg s (u j)
    (fun p _ => div_nonneg (le_min (Rounded8.bp_nonneg (small A m) m p j) hθ.le) hθ.le) r
  have hmass : M8 A m P ≤ θ * C * ∑ j ∈ Icc 1 (nu m P), e j := by
    rw [mul_sum]
    apply mass_le_sum8 A m P (fun j => θ * C * e j) (fun j => mul_nonneg (mul_nonneg hθ.le hC) (he j))
    intro k hk hPk
    have hsplit := carrier_split8 A m k hk
    rw [hPk] at hsplit
    have hsum : (∑ p ∈ s, u (k / P) p) = (∑ p ∈ s, bp8 A m p (k / P)) / θ := by
      rw [sum_div]
      apply sum_congr rfl
      intro p hp
      change min (bp8 A m p (k / P)) θ / θ = _
      have hb := bp8_outside_le_theta8 A m k hk p (by rw [hPk]; exact (mem_filter.mp hp).2)
      rw [hPk] at hb
      rw [min_eq_left hb]
    have hid : B8 A m k - T = θ * ((∑ p ∈ s, u (k / P) p) - a) := by
      rw [hsum]
      dsimp only [a]
      field_simp
      linarith
    have hu : ∀ p ∈ s, 0 ≤ u (k / P) p ∧ u (k / P) p ≤ 1 := by
      intro p hp
      exact ⟨div_nonneg (le_min (Rounded8.bp_nonneg (small A m) m p (k / P)) hθ.le) hθ.le,
        (div_le_one hθ).mpr (min_le_right _ _)⟩
    have hh := (le_max_left _ _).trans (Erdos708H97.Proofs.optimized_hinge s (u (k / P)) hu a r hr hra)
    rw [hid]
    exact (mul_le_mul_of_nonneg_left hh hθ.le).trans_eq (by ring)
  have hmoment := Rounded8.cap_moment8 (small A m) m (nu m P) r θ hθ s (filter_subset _ _)
  have hHB : Rounded8.HB (small A m) m ≤ Hstar := (Rounded8.HB_le_mean (small A m) m).trans hH.le
  have hHB0 : 0 ≤ Rounded8.HB (small A m) m := sum_nonneg (fun b hb =>
    div_nonneg (Rounded8.increment_nonneg (small A m) m hb) (Nat.cast_nonneg _))
  have hmoment' : (∑ j ∈ Icc 1 (nu m P), e j) ≤
      (nu m P : ℝ) * (Hstar / θ) ^ r / (Nat.factorial r : ℝ) := by
    apply hmoment.trans
    gcongr
  have hnu : (0 : ℝ) < nu m P := by exact_mod_cast carrier_nu_pos8 A m P hP
  unfold coeff8
  apply (div_le_iff₀ hnu).mpr
  have hh := hmass.trans (mul_le_mul_of_nonneg_left hmoment' (mul_nonneg hθ.le hC))
  convert hh using 1 <;> dsimp [momentBound8, θ, C, a] <;> ring

lemma coefficient_bound8 (A : AtomSystem) (m : ℕ) (hH : H A m < Hstar)
    (P : ℕ) (hP : P ∈ carriers8 A m) :
    coeff8 A m P ≤ epsilon8 (theta8 A m P) (mu8 A m P) := by
  have ha := carrier_parameter_bounds8 A m P hP
  have hfloor : 3 ≤ ⌊(T - mu8 A m P) / theta8 A m P⌋₊ := Nat.le_floor ha
  have hne : (momentRange8 (theta8 A m P) (mu8 A m P)).Nonempty :=
    ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rw [epsilon8, dite_eq_left hne]
  apply le_inf'
  intro r hr
  have hr' := mem_Icc.mp hr
  apply coefficient_moment_bound8 A m hH P hP r hr'.1
  have hf : (⌊(T - mu8 A m P) / theta8 A m P⌋₊ : ℝ) ≤ (T - mu8 A m P) / theta8 A m P :=
    Nat.floor_le (by linarith)
  have hrr : (r : ℝ) ≤ (⌊(T - mu8 A m P) / theta8 A m P⌋₊ : ℝ) + 1 := by exact_mod_cast hr'.2
  linarith

def tailEpsilon8 (θ : ℝ) : ℝ := (9 * θ / 8) * a0 ^ (1 / θ)

lemma tailEpsilon8_nonneg (θ : ℝ) (hθ : 0 ≤ θ) : 0 ≤ tailEpsilon8 θ := by
  unfold tailEpsilon8 a0
  positivity

lemma chernoff_base_rational8 : (133 / 4 : ℝ) ^ 100 < a0 ^ 100 * (9 / 2 : ℝ) ^ 447 := by
  have h : (133 / 4 : ℝ) ^ 100 < (407 / 10000 : ℝ) ^ 100 * ((9 / 2 : ℝ) ^ 223 * (9 / 2 : ℝ) ^ 224) := by
    norm_num
  rw [← pow_add] at h
  simpa only [a0] using h

lemma chernoff_log_base8 : (7 / 2 : ℝ) * Hstar - (447 / 100 : ℝ) * Real.log (9 / 2) < Real.log a0 := by
  have h1 := Real.log_lt_log (Real.exp_pos _) Erdos708H97.Proofs.exp_Hstar_upper
  rw [Real.log_exp] at h1
  have h2 := Real.log_lt_log (by positivity : (0 : ℝ) < (133 / 4 : ℝ) ^ 100) chernoff_base_rational8
  rw [Real.log_mul (pow_ne_zero _ (by norm_num [a0])) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  linarith

lemma coefficient_exponential8 (A : AtomSystem) (m : ℕ) (hH : H A m < Hstar)
    (P : ℕ) (hP : P ∈ carriers8 A m) (t : ℝ) (ht : 0 < t) :
    coeff8 A m P ≤ theta8 A m P / (Real.exp 1 * t) *
      Real.exp (((Real.exp t - 1) * Hstar - t * (T - mu8 A m P)) / theta8 A m P) := by
  let θ := theta8 A m P
  let a := (T - mu8 A m P) / θ
  let s := (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P)
  let u := fun j p => min (bp8 A m p j) θ / θ
  have hθ : 0 < θ := theta8_pos A m P
  have hden : 0 < Real.exp 1 * t := mul_pos (Real.exp_pos _) ht
  have hu : ∀ j ∈ Icc 1 (nu m P), ∀ p ∈ s, 0 ≤ u j p ∧ u j p ≤ 1 := by
    intro j _ p _
    exact ⟨div_nonneg (le_min (Rounded8.bp_nonneg (small A m) m p j) hθ.le) hθ.le,
      (div_le_one hθ).mpr (min_le_right _ _)⟩
  have hHB : Rounded8.HB (small A m) m ≤ Hstar := (Rounded8.HB_le_mean (small A m) m).trans hH.le
  have hHB0 : 0 ≤ Rounded8.HB (small A m) m := sum_nonneg (fun b hb =>
    div_nonneg (Rounded8.increment_nonneg (small A m) m hb) (Nat.cast_nonneg _))
  have hmom (r : ℕ) : (∑ j ∈ Icc 1 (nu m P), esymm s (u j) r) ≤
      (nu m P : ℝ) * (Hstar / θ) ^ r / (Nat.factorial r : ℝ) := by
    apply (Rounded8.cap_moment8 (small A m) m (nu m P) r θ hθ s (filter_subset _ _)).trans
    gcongr
  have hexp := Erdos708H97.Proofs.finite_exponential_moment s u (nu m P) (Hstar / θ) t
    (div_nonneg (by norm_num [Hstar]) hθ.le) ht.le hu hmom
  let c := θ / (Real.exp 1 * t) * Real.exp (-t * a)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmass : M8 A m P ≤ c * ∑ j ∈ Icc 1 (nu m P), Real.exp (t * ∑ p ∈ s, u j p) := by
    rw [mul_sum]
    apply mass_le_sum8 A m P _ (fun j => mul_nonneg hc (Real.exp_pos _).le)
    intro k hk hPk
    have hsplit := carrier_split8 A m k hk
    rw [hPk] at hsplit
    have hsum : (∑ p ∈ s, u (k / P) p) = (∑ p ∈ s, bp8 A m p (k / P)) / θ := by
      rw [sum_div]
      apply sum_congr rfl
      intro p hp
      change min (bp8 A m p (k / P)) θ / θ = _
      have hb := bp8_outside_le_theta8 A m k hk p (by rw [hPk]; exact (mem_filter.mp hp).2)
      rw [hPk] at hb
      rw [min_eq_left hb]
    have hid : B8 A m k - T = θ * ((∑ p ∈ s, u (k / P) p) - a) := by
      rw [hsum]
      dsimp only [a]
      field_simp
      linarith
    rw [hid]
    have hh := mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (Erdos708H97.Proofs.hinge_exp_bound ((∑ p ∈ s, u (k / P) p) - a) t ht)) hθ.le
    exact hh.trans_eq (by
      dsimp only [c]
      rw [mul_sub, Real.exp_sub, neg_mul, Real.exp_neg]
      ring)
  have hnu : (0 : ℝ) < nu m P := by exact_mod_cast carrier_nu_pos8 A m P hP
  unfold coeff8
  apply (div_le_iff₀ hnu).mpr
  have hh := hmass.trans (mul_le_mul_of_nonneg_left hexp hc)
  convert hh using 1
  dsimp only [c, a, θ]
  have hid : ((Real.exp t - 1) * Hstar - t * (T - mu8 A m P)) / theta8 A m P =
      -t * ((T - mu8 A m P) / theta8 A m P) + (Real.exp t - 1) * (Hstar / theta8 A m P) := by ring
  rw [hid, Real.exp_add]
  ring

lemma coefficient_tail_bound8 (A : AtomSystem) (m : ℕ) (hH : H A m < Hstar)
    (P : ℕ) (hP : P ∈ carriers8 A m) :
    coeff8 A m P ≤ tailEpsilon8 (theta8 A m P) := by
  let θ := theta8 A m P
  let t := Real.log (9 / 2)
  have hθ : 0 < θ := theta8_pos A m P
  have ht : 0 < t := by dsimp [t]; linarith [Erdos708H97.Proofs.log_z_bounds.1]
  have hmu := carrier_mu_upper8 A m P hP
  have hbase := chernoff_log_base8
  have harg : ((Real.exp t - 1) * Hstar - t * (T - mu8 A m P)) / θ ≤ t + Real.log a0 / θ := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 9 / 2)]
    apply (div_le_iff₀ hθ).mpr
    have hid : (t + Real.log a0 / θ) * θ = t * θ + Real.log a0 := by field_simp
    rw [hid]
    dsimp only [t, T] at *
    nlinarith
  have hh := (coefficient_exponential8 A m hH P hP t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))
  apply hh.trans
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 9 / 2)]
  have hid : Real.exp (Real.log a0 / θ) = a0 ^ (1 / θ) := by
    rw [Real.rpow_def_of_pos (by norm_num [a0])]
    congr 1
    ring
  rw [hid]
  change θ / (Real.exp 1 * t) * ((9 / 2) * a0 ^ (1 / θ)) ≤ 9 * θ / 8 * a0 ^ (1 / θ)
  have hd : 4 ≤ Real.exp 1 * t := Erdos708H97.Proofs.log_z_bounds.2.le
  have hc : θ / (Real.exp 1 * t) ≤ θ / 4 := div_le_div_of_nonneg_left hθ.le (by norm_num) hd
  nlinarith [Real.rpow_pos_of_pos (by norm_num [a0] : (0 : ℝ) < a0) (1 / θ)]

end
end Erdos708H883Split
