import Erdos708.H883.Split.WindowBound
import Erdos708.H97.Proofs.CountBounds
import Mathlib.Algebra.Polynomial.BigOperators

open Finset BigOperators Polynomial
open scoped NNReal

namespace Erdos708H883Split.Rounded8
noncomputable section
attribute [local instance] Classical.propDecidable

def scaleH8 (i : ℕ) : ℕ := if i = 0 then 3 else (i - 1) / 8 + 4

lemma scaleH8_ge_three (i : ℕ) : 3 ≤ scaleH8 i := by
  unfold scaleH8; split_ifs <;> omega

lemma scaleL8_eq_pow (i : ℕ) : scaleL8 i = 2 ^ scaleH8 i := by
  unfold scaleL8 scaleH8
  split_ifs <;> simp

lemma scaleJ8_bounds (i : ℕ) : 8 ≤ scaleJ8 i ∧ scaleJ8 i ≤ 15 := by
  unfold scaleJ8; split_ifs <;> omega

lemma scaleH8_mono {i h : ℕ} (hih : i ≤ h) : scaleH8 i ≤ scaleH8 h := by
  unfold scaleH8; split_ifs <;> omega

def levelDegree8 (h i : ℕ) : ℕ := scaleJ8 i * 2 ^ (scaleH8 h - scaleH8 i)

lemma levelDegree8_eq (h i : ℕ) (hih : i ≤ h) :
    (levelDegree8 h i : ℝ) = (level8 i : ℝ) * (scaleL8 h : ℝ) := by
  have hH := scaleH8_mono hih
  rw [levelDegree8, level8_eq_scale, scaleL8_eq_pow h, scaleL8_eq_pow i]
  push_cast
  have hp : (2 : ℝ) ^ scaleH8 h = 2 ^ (scaleH8 h - scaleH8 i) * 2 ^ scaleH8 i := by
    rw [← pow_add, Nat.sub_add_cancel hH]
  rw [hp]
  have hpow0 : (2 : ℝ) ^ scaleH8 i ≠ 0 := by positivity
  field_simp

lemma levelDegree8_pos (h i : ℕ) : 0 < levelDegree8 h i := by
  have hh := (scaleJ8_bounds i).1
  unfold levelDegree8
  positivity

lemma levelDegree8_injective (h : ℕ) : Set.InjOn (levelDegree8 h) (Iic h : Set ℕ) := by
  intro i hi k hk he
  have heR : (level8 i : ℝ) * (scaleL8 h : ℝ) = (level8 k : ℝ) * (scaleL8 h : ℝ) := by
    rw [← levelDegree8_eq h i (mem_Iic.mp hi), ← levelDegree8_eq h k (mem_Iic.mp hk), he]
  have hh : (level8 i : ℝ) = level8 k :=
    mul_right_cancel₀ (by exact_mod_cast (scaleL8_pos h).ne') heR
  exact level8_strictAnti.injective (NNReal.coe_injective hh)

lemma levelDegree8_mem (h i : ℕ) (hih : i ≤ h) :
    levelDegree8 h i ∈ exponents8 (scaleJ8 h) (scaleL8 h) := by
  have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast scaleL8_pos h
  have hlo : (scaleJ8 h : ℝ) ≤ levelDegree8 h i := by
    rw [levelDegree8_eq h i hih]
    have hh : (level8 h : ℝ) ≤ level8 i := by exact_mod_cast level8_antitone hih
    have he : (level8 h : ℝ) * (scaleL8 h : ℝ) = scaleJ8 h := by
      rw [level8_eq_scale]; field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_right hh hL.le
  have hhi : (levelDegree8 h i : ℝ) ≤ scaleL8 h := by
    rw [levelDegree8_eq h i hih]
    exact mul_le_of_le_one_left hL.le (by exact_mod_cast level8_le_one i)
  have hpow : scaleH8 h - scaleH8 i < scaleL8 h + 1 := by
    have hh := Nat.lt_two_pow_self (n := scaleH8 h)
    rw [scaleL8_eq_pow]
    omega
  simp only [exponents8, mem_filter]
  exact ⟨mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩,
    scaleJ8 i, mem_Icc.mpr (scaleJ8_bounds i), scaleH8 h - scaleH8 i, mem_range.mpr hpow, rfl⟩

lemma self_degree8 (h : ℕ) : levelDegree8 h h = scaleJ8 h := by
  simp [levelDegree8]

lemma carrier_height_injective8 (A : AtomSystem) (m p : ℕ) :
    Set.InjOn (levelHeight A) {a | a ∈ retained A m ∧ a.1 = p} := by
  intro a ha b hb hab
  have ha' := (mem_filter.mp (mem_filter.mp ha.1).1).2
  have hb' := (mem_filter.mp (mem_filter.mp hb.1).1).2
  apply Prod.ext (ha.2.trans hb.2.symm)
  exact le_antisymm
    (ha'.2 b (rounding_retained_mem_atoms A m hb.1) (hb.2.trans ha.2.symm) hb'.1 hab.symm)
    (hb'.2 a (rounding_retained_mem_atoms A m ha.1) (ha.2.trans hb.2.symm) ha'.1 hab)

end
end Erdos708H883Split.Rounded8

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def carrierDegree8 (A : AtomSystem) (m P : ℕ) : ℕ :=
  ∑ a ∈ Rounded8.effective (small A m) m P,
    Rounded8.levelDegree8 (carrierHeight8 A m P) (Rounded8.levelHeight (small A m) a)

def carrierMassIndex8 (A : AtomSystem) (m P : ℕ) : ℕ :=
  carrierDegree8 A m P - scaleL8 (carrierHeight8 A m P)

def carrierPrimeCount8 (A : AtomSystem) (m P : ℕ) : ℕ :=
  (Rounded8.effective (small A m) m P).card

lemma theta8_scale (A : AtomSystem) (m P : ℕ) :
    theta8 A m P = (scaleJ8 (carrierHeight8 A m P) : ℝ) / scaleL8 (carrierHeight8 A m P) :=
  Rounded8.level8_eq_scale _

lemma carrierDegree8_eq (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    (carrierDegree8 A m P : ℝ) = mu8 A m P * (scaleL8 (carrierHeight8 A m P) : ℝ) := by
  rw [carrierDegree8, Nat.cast_sum]
  calc
    _ = ∑ a ∈ Rounded8.effective (small A m) m P,
        (Rounded8.levelValue (small A m) a : ℝ) * (scaleL8 (carrierHeight8 A m P) : ℝ) := by
      apply sum_congr rfl
      intro a ha
      exact Rounded8.levelDegree8_eq _ _ ((carrier_data8 A m P hP).2.2.2 a ha)
    _ = _ := by
      rw [← sum_mul, ← Rounded8.B_eq_effective_sum]
      rfl

lemma carrier_degree_bounds8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    1 ≤ carrierMassIndex8 A m P ∧ carrierMassIndex8 A m P ≤ scaleJ8 (carrierHeight8 A m P) ∧
    carrierDegree8 A m P = scaleL8 (carrierHeight8 A m P) + carrierMassIndex8 A m P := by
  let h := carrierHeight8 A m P
  have hL : (0 : ℝ) < scaleL8 h := by exact_mod_cast Rounded8.scaleL8_pos h
  have hlo : (scaleL8 h : ℝ) < carrierDegree8 A m P := by
    rw [carrierDegree8_eq A m P hP]
    exact lt_mul_of_one_lt_left hL (carrier_mu_gt_one8 A m P hP)
  have hhi : (carrierDegree8 A m P : ℝ) ≤ (scaleL8 h : ℝ) + scaleJ8 h := by
    rw [carrierDegree8_eq A m P hP]
    have hh := mul_le_mul_of_nonneg_right (carrier_mu_upper8 A m P hP) hL.le
    have ht : theta8 A m P * (scaleL8 h : ℝ) = scaleJ8 h := by
      rw [theta8_scale]
      change ((scaleJ8 h : ℝ) / scaleL8 h) * scaleL8 h = _
      exact div_mul_cancel₀ _ hL.ne'
    nlinarith
  have hlon : scaleL8 h < carrierDegree8 A m P := by exact_mod_cast hlo
  have hhin : carrierDegree8 A m P ≤ scaleL8 h + scaleJ8 h := by exact_mod_cast hhi
  change 1 ≤ carrierDegree8 A m P - scaleL8 h ∧ carrierDegree8 A m P - scaleL8 h ≤ scaleJ8 h ∧
    carrierDegree8 A m P = scaleL8 h + (carrierDegree8 A m P - scaleL8 h)
  omega

lemma carrier_mass_scale8 (A : AtomSystem) (m P : ℕ) (hP : P ∈ carriers8 A m) :
    mu8 A m P = 1 + (carrierMassIndex8 A m P : ℝ) / scaleL8 (carrierHeight8 A m P) := by
  have he := carrierDegree8_eq A m P hP
  rw [(carrier_degree_bounds8 A m P hP).2.2, Nat.cast_add] at he
  have hL : (0 : ℝ) < scaleL8 (carrierHeight8 A m P) := by exact_mod_cast Rounded8.scaleL8_pos _
  field_simp
  linarith

def polyP8 (j L : ℕ) : Polynomial ℕ := ∑ e ∈ exponents8 j L, X ^ e
def polyOmit8 (j L : ℕ) : Polynomial ℕ := ∑ e ∈ (exponents8 j L).erase j, X ^ e

def E8_count (j L k d : ℕ) : ℕ :=
  ((polyP8 j L) ^ k).coeff (L + d) - ((polyOmit8 j L) ^ k).coeff (L + d)

lemma assignment_pure_polynomial (S E : Finset ℕ) :
    (∑ f ∈ S.pi (fun _ => E),
      ∏ p ∈ S.attach, (X : Polynomial ℕ) ^ (f p.val p.property)) =
      (∑ e ∈ E, (X : Polynomial ℕ) ^ e) ^ S.card := by
  have hp := Finset.prod_sum S (fun _ => E) (fun (_ : ℕ) e => (X : Polynomial ℕ) ^ e)
  calc
    _ = ∏ _p ∈ S, ∑ e ∈ E, (X : Polynomial ℕ) ^ e := by convert hp.symm using 1
    _ = _ := Finset.prod_const _

lemma family_count_subset (D : Finset ℕ) (S : Finset ℕ) (j L d k : ℕ)
    (hj : 0 < j) (hSk : S.card = k) (enc : ℕ → ∀ p ∈ S, ℕ)
    (hinj : Set.InjOn enc (D : Set ℕ))
    (henc : ∀ P ∈ D, enc P ∈ S.pi (fun _ => exponents8 j L))
    (hdegree : ∀ P ∈ D, (∑ p ∈ S.attach, enc P p.val p.property) = L + d)
    (huses : ∀ P ∈ D, ∃ p, ∃ hp : p ∈ S, enc P p hp = j) :
    D.card ≤ E8_count j L k d := by
  classical
  let all := S.pi (fun _ => exponents8 j L)
  let omitted := S.pi (fun _ => (exponents8 j L).erase j)
  let w : (∀ p ∈ S, ℕ) → ℕ := fun f =>
    (∏ p ∈ S.attach, (X : Polynomial ℕ) ^ (f p.val p.property)).coeff (L + d)
  have hsub : omitted ⊆ all := by
    intro f hf
    apply mem_pi.mpr
    intro p hp
    exact (mem_erase.mp (mem_pi.mp hf p hp)).2
  have hmap : ∀ P ∈ D, enc P ∈ all \ omitted := by
    intro P hP
    refine mem_sdiff.mpr ⟨henc P hP, ?_⟩
    intro ho
    obtain ⟨p, hp, he⟩ := huses P hP
    have hh := mem_pi.mp ho p hp
    rw [he] at hh
    exact (mem_erase.mp hh).1 rfl
  have hw : ∀ P ∈ D, w (enc P) = 1 := by
    intro P hP
    dsimp only [w]
    rw [prod_pow_eq_pow_sum, hdegree P hP]
    simp
  have hall : (∑ f ∈ all, w f) = ((polyP8 j L) ^ k).coeff (L + d) := by
    rw [← finset_sum_coeff, assignment_pure_polynomial S (exponents8 j L), hSk]
    rfl
  have homit : (∑ f ∈ omitted, w f) = ((polyOmit8 j L) ^ k).coeff (L + d) := by
    rw [← finset_sum_coeff, assignment_pure_polynomial S ((exponents8 j L).erase j), hSk]
    rfl
  calc
    _ = ∑ P ∈ D, w (enc P) := by rw [sum_congr rfl hw]; simp
    _ = ∑ f ∈ D.image enc, w f := (sum_image hinj).symm
    _ ≤ ∑ f ∈ all \ omitted, w f :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      have hh := sum_sdiff (f := w) hsub
      rw [hall, homit] at hh
      unfold E8_count
      omega

def activePrimes8 (A : AtomSystem) (m n h : ℕ) : Finset ℕ :=
  (Rounded8.primes (small A m)).filter (fun p => (level8 h : ℝ) ≤ bp8 A m p n)

def scaleCarriersK8 (A : AtomSystem) (m n h k d : ℕ) : Finset ℕ :=
  (carriers8 A m).filter (fun P =>
    P ∣ n ∧ carrierHeight8 A m P = h ∧ carrierPrimeCount8 A m P = k ∧ carrierMassIndex8 A m P = d)

def heightCarriers8 (A : AtomSystem) (m n h : ℕ) : Finset ℕ :=
  (carriers8 A m).filter (fun P => P ∣ n ∧ carrierHeight8 A m P = h)

open Erdos708H17.Proofs in
lemma carrier_count_exact_k (A : AtomSystem) (m n h k d : ℕ) :
    (scaleCarriersK8 A m n h k d).card ≤
      (activePrimes8 A m n h).card.choose k * E8_count (scaleJ8 h) (scaleL8 h) k d := by
  classical
  let D := scaleCarriersK8 A m n h k d
  let Q := activePrimes8 A m n h
  let E := fun P => Rounded8.effective (small A m) m P
  let pset := fun P => (E P).image Prod.fst
  let deg := fun a => Rounded8.levelDegree8 h (Rounded8.levelHeight (small A m) a)
  have hjpos : 0 < scaleJ8 h := by have := (Rounded8.scaleJ8_bounds h).1; omega
  have hdata (P : ℕ) (hP : P ∈ D) :
      Set.InjOn Prod.fst (E P : Set (ℕ × ℕ)) ∧
      (pset P).card = k ∧ pset P ⊆ Q ∧
      ∀ a ∈ E P, a.1 ∈ pset P ∧ Rounded8.levelHeight (small A m) a ≤ h := by
    have hp := mem_filter.mp hP
    have hinj := Rounded8.effective_fst_injective (small A m) m P
    have hcard : (pset P).card = k := by
      rw [card_image_of_injOn hinj]
      exact hp.2.2.2.1
    refine ⟨hinj, hcard, ?_, ?_⟩
    · intro p hpS
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hpS
      have har := (mem_filter.mp ha).1
      have han := (mem_filter.mp ha).2.1.trans hp.2.1
      have hheight := (carrier_data8 A m P hp.1).2.2.2 a ha
      change Rounded8.levelHeight (small A m) a ≤ carrierHeight8 A m P at hheight
      rw [hp.2.2.1] at hheight
      have hval : (level8 h : ℝ) ≤ Rounded8.levelValue (small A m) a := by
        exact_mod_cast Rounded8.level8_antitone hheight
      have hbp : (Rounded8.levelValue (small A m) a : ℝ) ≤ bp8 A m a.1 n := by
        exact_mod_cast (le_sup (f := Rounded8.levelValue (small A m)) (mem_filter.mpr ⟨har, rfl, han⟩) :
          Rounded8.levelValue (small A m) a ≤ Rounded8.bpNN (small A m) m a.1 n)
      exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst (Rounded8.rounding_retained_mem_atoms (small A m) m har),
        hval.trans hbp⟩
    · intro a ha
      have hheight := (carrier_data8 A m P hp.1).2.2.2 a ha
      change Rounded8.levelHeight (small A m) a ≤ carrierHeight8 A m P at hheight
      rw [hp.2.2.1] at hheight
      exact ⟨mem_image_of_mem Prod.fst ha, hheight⟩
  have hmaps : ∀ P ∈ D, pset P ∈ Q.powersetCard k := by
    intro P hP
    exact mem_powersetCard.mpr ⟨(hdata P hP).2.2.1, (hdata P hP).2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _S ∈ Q.powersetCard k, E8_count (scaleJ8 h) (scaleL8 h) k d := by
      apply sum_le_sum
      intro S hS
      have hSk : S.card = k := (mem_powersetCard.mp hS).2
      let DS := D.filter (fun P => pset P = S)
      let enc : ℕ → ∀ p ∈ S, ℕ := fun P p _ => (selectedAt (E P) p).elim 0 deg
      have hrecover (P R : ℕ) (hP : P ∈ DS) (hR : R ∈ DS) (he : enc P = enc R) : E P ⊆ E R := by
        have hPD := (mem_filter.mp hP).1
        have hRD := (mem_filter.mp hR).1
        have hPS := (mem_filter.mp hP).2
        have hRS := (mem_filter.mp hR).2
        intro a ha
        have haS : a.1 ∈ S := hPS ▸ ((hdata P hPD).2.2.2 a ha).1
        have hsel := (selectedAt_some_iff (E P) (hdata P hPD).1 a.1 a).mpr ⟨ha, rfl⟩
        have hh := congrArg (fun f => f a.1 haS) he
        change (selectedAt (E P) a.1).elim 0 deg = (selectedAt (E R) a.1).elim 0 deg at hh
        rw [hsel] at hh
        cases hs : selectedAt (E R) a.1 with
        | none =>
          simp only [hs, Option.elim_some, Option.elim_none] at hh
          have hpos := Rounded8.levelDegree8_pos h (Rounded8.levelHeight (small A m) a)
          change 0 < deg a at hpos
          omega
        | some b =>
          have hb := (selectedAt_some_iff (E R) (hdata R hRD).1 a.1 b).mp hs
          have hheights : Rounded8.levelHeight (small A m) a = Rounded8.levelHeight (small A m) b := by
            have haH := ((hdata P hPD).2.2.2 a ha).2
            have hbH := ((hdata R hRD).2.2.2 b hb.1).2
            simp only [hs, Option.elim_some] at hh
            exact Rounded8.levelDegree8_injective h (mem_Iic.mpr haH) (mem_Iic.mpr hbH) hh
          have heq : a = b := Rounded8.carrier_height_injective8 (small A m) m a.1
            ⟨(mem_filter.mp ha).1, rfl⟩ ⟨(mem_filter.mp hb.1).1, hb.2⟩ hheights
          exact heq ▸ hb.1
      apply family_count_subset DS S (scaleJ8 h) (scaleL8 h) d k hjpos hSk enc
      · intro P hP R hR he
        have heff := Subset.antisymm (hrecover P R hP hR he) (hrecover R P hR hP he.symm)
        calc
          P = ∏ a ∈ E P, Rounded8.modulus a := (carrier_data8 A m P (mem_filter.mp (mem_filter.mp hP).1).1).2.1
          _ = ∏ a ∈ E R, Rounded8.modulus a := congrArg (fun s => ∏ a ∈ s, Rounded8.modulus a) heff
          _ = R := (carrier_data8 A m R (mem_filter.mp (mem_filter.mp hR).1).1).2.1.symm
      · intro P hP
        have hPD := (mem_filter.mp hP).1
        apply mem_pi.mpr
        intro p hpS
        have hpE : p ∈ pset P := (mem_filter.mp hP).2.symm ▸ hpS
        obtain ⟨a, ha, hap⟩ := mem_image.mp hpE
        have hsel := (selectedAt_some_iff (E P) (hdata P hPD).1 p a).mpr ⟨ha, hap⟩
        change (selectedAt (E P) p).elim 0 deg ∈ exponents8 (scaleJ8 h) (scaleL8 h)
        rw [hsel, Option.elim_some]
        exact Rounded8.levelDegree8_mem h _ ((hdata P hPD).2.2.2 a ha).2
      · intro P hP
        have hPD := (mem_filter.mp hP).1
        have hPS := (mem_filter.mp hP).2
        have hp := mem_filter.mp hPD
        have hsum := selectedAt_sum S (E P) deg (hdata P hPD).1
          (fun a ha => hPS ▸ ((hdata P hPD).2.2.2 a ha).1)
        have hmass := (carrier_degree_bounds8 A m P hp.1).2.2
        rw [hp.2.2.1, hp.2.2.2.2] at hmass
        have hdeg : (∑ a ∈ E P, deg a) = carrierDegree8 A m P := by
          unfold carrierDegree8; rw [hp.2.2.1]
        rw [← hmass, ← hdeg, ← hsum, ← sum_attach S]
      · intro P hP
        have hPD := (mem_filter.mp hP).1
        have hPS := (mem_filter.mp hP).2
        have hp := mem_filter.mp hPD
        let a := lastLevel8 A m P
        have ha : a ∈ E P := (carrier_data8 A m P hp.1).1
        have haS : a.1 ∈ S := hPS ▸ ((hdata P hPD).2.2.2 a ha).1
        refine ⟨a.1, haS, ?_⟩
        change (selectedAt (E P) a.1).elim 0 deg = scaleJ8 h
        rw [(selectedAt_some_iff (E P) (hdata P hPD).1 a.1 a).mpr ⟨ha, rfl⟩, Option.elim_some]
        change Rounded8.levelDegree8 h (carrierHeight8 A m P) = scaleJ8 h
        rw [hp.2.2.1, Rounded8.self_degree8]
    _ = (Q.powersetCard k).card * E8_count (scaleJ8 h) (scaleL8 h) k d := by simp
    _ = Q.card.choose k * E8_count (scaleJ8 h) (scaleL8 h) k d := by rw [card_powersetCard]

lemma scaleCarriersK8_range (A : AtomSystem) (m n h k d : ℕ)
    (hne : (scaleCarriersK8 A m n h k d).Nonempty) :
    k ∈ Icc 1 (min (activePrimes8 A m n h).card ((scaleL8 h + scaleJ8 h) / scaleJ8 h)) ∧
    d ∈ Icc 1 (scaleJ8 h) := by
  obtain ⟨P, hP⟩ := hne
  have hp := mem_filter.mp hP
  have hdeg := carrier_degree_bounds8 A m P hp.1
  rw [hp.2.2.1, hp.2.2.2.2] at hdeg
  have hd_mem : d ∈ Icc 1 (scaleJ8 h) := mem_Icc.mpr ⟨hdeg.1, hdeg.2.1⟩
  have hk_pos : 1 ≤ k := by
    have hlast : lastLevel8 A m P ∈ Rounded8.effective (small A m) m P := (carrier_data8 A m P hp.1).1
    have hpos : 0 < (Rounded8.effective (small A m) m P).card := card_pos.mpr ⟨_, hlast⟩
    rw [← hp.2.2.2.1]; exact hpos
  have hinj := Rounded8.effective_fst_injective (small A m) m P
  let pset := (Rounded8.effective (small A m) m P).image Prod.fst
  have hsub : pset ⊆ activePrimes8 A m n h := by
    intro p hpS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hpS
    have har := (mem_filter.mp ha).1
    have han := (mem_filter.mp ha).2.1.trans hp.2.1
    have hheight := (carrier_data8 A m P hp.1).2.2.2 a ha
    change Rounded8.levelHeight (small A m) a ≤ carrierHeight8 A m P at hheight
    rw [hp.2.2.1] at hheight
    have hval : (level8 h : ℝ) ≤ Rounded8.levelValue (small A m) a := by
      exact_mod_cast Rounded8.level8_antitone hheight
    have hbp : (Rounded8.levelValue (small A m) a : ℝ) ≤ bp8 A m a.1 n := by
      exact_mod_cast (le_sup (f := Rounded8.levelValue (small A m)) (mem_filter.mpr ⟨har, rfl, han⟩) :
        Rounded8.levelValue (small A m) a ≤ Rounded8.bpNN (small A m) m a.1 n)
    exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst (Rounded8.rounding_retained_mem_atoms (small A m) m har),
      hval.trans hbp⟩
  have hkN : k ≤ (activePrimes8 A m n h).card := by
    rw [← hp.2.2.2.1]
    change (Rounded8.effective (small A m) m P).card ≤ _
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hsum_ge : k * scaleJ8 h ≤ carrierDegree8 A m P := by
    have heach : ∀ a ∈ Rounded8.effective (small A m) m P,
        scaleJ8 h ≤ Rounded8.levelDegree8 h (Rounded8.levelHeight (small A m) a) := by
      intro a ha
      have hmem := Rounded8.levelDegree8_mem h (Rounded8.levelHeight (small A m) a)
        (by rw [← hp.2.2.1]; exact (carrier_data8 A m P hp.1).2.2.2 a ha)
      simp only [exponents8, mem_filter, mem_Icc] at hmem
      exact hmem.1.1
    calc
      k * scaleJ8 h = (Rounded8.effective (small A m) m P).card * scaleJ8 h := by
        rw [← hp.2.2.2.1]; rfl
      _ = ∑ _a ∈ Rounded8.effective (small A m) m P, scaleJ8 h := by simp
      _ ≤ ∑ a ∈ Rounded8.effective (small A m) m P,
            Rounded8.levelDegree8 h (Rounded8.levelHeight (small A m) a) := sum_le_sum heach
      _ = carrierDegree8 A m P := by unfold carrierDegree8; rw [hp.2.2.1]
  have hk_div : k ≤ (scaleL8 h + scaleJ8 h) / scaleJ8 h := by
    have hjpos : 0 < scaleJ8 h := by have := (Rounded8.scaleJ8_bounds h).1; omega
    exact (Nat.le_div_iff_mul_le hjpos).mpr (by omega)
  exact ⟨mem_Icc.mpr ⟨hk_pos, le_min hkN hk_div⟩, hd_mem⟩

lemma U8_scale_lower_k (A : AtomSystem) (m n h k d P : ℕ) (hP : P ∈ scaleCarriersK8 A m n h k d) :
    (((activePrimes8 A m n h).card - k : ℕ) : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≤ U8 A m P n := by
  classical
  have hp := mem_filter.mp hP
  let Q := activePrimes8 A m n h
  let pset := (Rounded8.effective (small A m) m P).image Prod.fst
  have hinj := Rounded8.effective_fst_injective (small A m) m P
  have hcard : pset.card = k := by
    rw [card_image_of_injOn hinj]; exact hp.2.2.2.1
  have hsub : pset ⊆ Q := by
    intro p hpS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hpS
    have har := (mem_filter.mp ha).1
    have han := (mem_filter.mp ha).2.1.trans hp.2.1
    have hheight := (carrier_data8 A m P hp.1).2.2.2 a ha
    change Rounded8.levelHeight (small A m) a ≤ carrierHeight8 A m P at hheight
    rw [hp.2.2.1] at hheight
    have hval : (level8 h : ℝ) ≤ Rounded8.levelValue (small A m) a := by
      exact_mod_cast Rounded8.level8_antitone hheight
    have hbp : (Rounded8.levelValue (small A m) a : ℝ) ≤ bp8 A m a.1 n := by
      exact_mod_cast (le_sup (f := Rounded8.levelValue (small A m)) (mem_filter.mpr ⟨har, rfl, han⟩) :
        Rounded8.levelValue (small A m) a ≤ Rounded8.bpNN (small A m) m a.1 n)
    exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst (Rounded8.rounding_retained_mem_atoms (small A m) m har),
      hval.trans hbp⟩
  have hdiff_card : (Q \ pset).card = Q.card - k := by
    rw [card_sdiff_of_subset hsub, hcard]
  have hnot_dvd : ∀ p ∈ Q \ pset, ¬ p ∣ P := by
    intro p hpm hdvd
    have hprime : Nat.Prime p := by
      obtain ⟨a, ha, hap⟩ := mem_image.mp (mem_filter.mp (mem_sdiff.mp hpm).1).1
      exact hap ▸ ((small A m).prime_of_mem a ha).1
    obtain ⟨a, ha, hap⟩ := (prime_dvd_carrier8 A m P p hp.1 hprime).mp hdvd
    exact (mem_sdiff.mp hpm).2 (mem_image.mpr ⟨a, ha, hap⟩)
  have hsub2 : Q \ pset ⊆ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P) := by
    intro p hpm
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hpm).1).1, hnot_dvd p hpm⟩
  have hθ : theta8 A m P = (scaleJ8 h : ℝ) / scaleL8 h := by
    rw [theta8_scale, hp.2.2.1]
  rw [← hθ, ← hdiff_card]
  calc
    ((Q \ pset).card : ℝ) * theta8 A m P = ∑ _p ∈ Q \ pset, theta8 A m P := by simp
    _ ≤ ∑ p ∈ Q \ pset, min (bp8 A m p n) (theta8 A m P) := by
      apply sum_le_sum
      intro p hpm
      apply le_min _ le_rfl
      have hact := (mem_filter.mp (mem_sdiff.mp hpm).1).2
      rw [Rounded8.level8_eq_scale h, ← hθ] at hact
      exact hact
    _ ≤ U8 A m P n := by
      unfold U8
      exact sum_le_sum_of_subset_of_nonneg hsub2
        (fun p _ _ => le_min (Rounded8.bp_nonneg (small A m) m p n) (theta8_pos A m P).le)

lemma B8_scale_lower_k (A : AtomSystem) (m n h k d P : ℕ) (hP : P ∈ scaleCarriersK8 A m n h k d) :
    (d : ℝ) / scaleL8 h + (((activePrimes8 A m n h).card - k : ℕ) : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≤
      max (B8 A m n - 1) 0 := by
  classical
  have hp := mem_filter.mp hP
  let Q := activePrimes8 A m n h
  let pset := (Rounded8.effective (small A m) m P).image Prod.fst
  have hinj := Rounded8.effective_fst_injective (small A m) m P
  have hcard : pset.card = k := by
    rw [card_image_of_injOn hinj]; exact hp.2.2.2.1
  have hsub : pset ⊆ Q := by
    intro p hpS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hpS
    have har := (mem_filter.mp ha).1
    have han := (mem_filter.mp ha).2.1.trans hp.2.1
    have hheight := (carrier_data8 A m P hp.1).2.2.2 a ha
    change Rounded8.levelHeight (small A m) a ≤ carrierHeight8 A m P at hheight
    rw [hp.2.2.1] at hheight
    have hval : (level8 h : ℝ) ≤ Rounded8.levelValue (small A m) a := by
      exact_mod_cast Rounded8.level8_antitone hheight
    have hbp : (Rounded8.levelValue (small A m) a : ℝ) ≤ bp8 A m a.1 n := by
      exact_mod_cast (le_sup (f := Rounded8.levelValue (small A m)) (mem_filter.mpr ⟨har, rfl, han⟩) :
        Rounded8.levelValue (small A m) a ≤ Rounded8.bpNN (small A m) m a.1 n)
    exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst (Rounded8.rounding_retained_mem_atoms (small A m) m har),
      hval.trans hbp⟩
  have hdiff_card : (Q \ pset).card = Q.card - k := by
    rw [card_sdiff_of_subset hsub, hcard]
  have hnot_dvd : ∀ p ∈ Q \ pset, ¬ p ∣ P := by
    intro p hpm hdvd
    have hprime : Nat.Prime p := by
      obtain ⟨a, ha, hap⟩ := mem_image.mp (mem_filter.mp (mem_sdiff.mp hpm).1).1
      exact hap ▸ ((small A m).prime_of_mem a ha).1
    obtain ⟨a, ha, hap⟩ := (prime_dvd_carrier8 A m P p hp.1 hprime).mp hdvd
    exact (mem_sdiff.mp hpm).2 (mem_image.mpr ⟨a, ha, hap⟩)
  let inP := (Rounded8.primes (small A m)).filter (fun p => p ∣ P)
  let outP := (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P)
  have hmu_eq : mu8 A m P = ∑ p ∈ inP, bp8 A m p P := by
    change ∑ p ∈ Rounded8.primes (small A m), bp8 A m p P = _
    symm
    apply sum_subset (filter_subset _ _)
    intro p hpp hn
    exact Rounded8.bp_zero_of_not_dvd (small A m) m p P (fun hd => hn (mem_filter.mpr ⟨hpp, hd⟩))
  have hin_le : mu8 A m P ≤ ∑ p ∈ inP, bp8 A m p n := by
    rw [hmu_eq]
    exact sum_le_sum (fun p _ => Rounded8.bp_dvd_mono (small A m) m p hp.2.1)
  have hout_le : ((Q.card - k : ℕ) : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≤ ∑ p ∈ outP, bp8 A m p n := by
    have hsub_out : Q \ pset ⊆ outP := fun p hpm =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hpm).1).1, hnot_dvd p hpm⟩
    have hth : (level8 h : ℝ) = (scaleJ8 h : ℝ) / scaleL8 h := Rounded8.level8_eq_scale h
    rw [← hdiff_card, ← hth]
    calc
      ((Q \ pset).card : ℝ) * (level8 h : ℝ) = ∑ _p ∈ Q \ pset, (level8 h : ℝ) := by simp
      _ ≤ ∑ p ∈ Q \ pset, bp8 A m p n := sum_le_sum (fun p hpm => (mem_filter.mp (mem_sdiff.mp hpm).1).2)
      _ ≤ ∑ p ∈ outP, bp8 A m p n :=
        sum_le_sum_of_subset_of_nonneg hsub_out (fun p _ _ => Rounded8.bp_nonneg (small A m) m p n)
  have hsplit_B : B8 A m n = (∑ p ∈ inP, bp8 A m p n) + ∑ p ∈ outP, bp8 A m p n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hmu : mu8 A m P = 1 + (d : ℝ) / scaleL8 h := by
    rw [carrier_mass_scale8 A m P hp.1, hp.2.2.1, hp.2.2.2.2]
  have hB : 1 + (d : ℝ) / scaleL8 h + ((Q.card - k : ℕ) : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≤ B8 A m n := by
    linarith
  exact (show (d : ℝ) / scaleL8 h + ((Q.card - k : ℕ) : ℝ) * ((scaleJ8 h : ℝ) / scaleL8 h) ≤ B8 A m n - 1 by linarith).trans
    (le_max_left _ _)

private lemma K40_pos (j L : ℕ) : 41 ≤ K40 j L := by
  unfold K40
  split_ifs <;> (try split) <;> omega

lemma KScale_pos (j L : ℕ) : 0 < KScale j L := by
  unfold KScale
  have h : (41 : ℝ) ≤ K40 j L := by exact_mod_cast K40_pos j L
  linarith

def countRatioK (j L d r : ℕ) : ℝ :=
  max (1 - (r : ℝ) * ((j : ℝ) / L) / KScale j L) 0 / ((d : ℝ) / L + (r : ℝ) * ((j : ℝ) / L))

lemma countRatioK_nonneg (j L d r : ℕ) : 0 ≤ countRatioK j L d r := by
  unfold countRatioK; positivity

lemma countRatioK_le_L (j L d r : ℕ) (hL : 0 < L) (hd : 1 ≤ d) : countRatioK j L d r ≤ L := by
  unfold countRatioK
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hK := KScale_pos j L
  have hden : 0 < (d : ℝ) / L + (r : ℝ) * ((j : ℝ) / L) := by positivity
  have hden_ge : (1 : ℝ) / L ≤ (d : ℝ) / L + (r : ℝ) * ((j : ℝ) / L) := by
    have h1 : (1 : ℝ) / L ≤ (d : ℝ) / L := div_le_div_of_nonneg_right hd0 hL0.le
    linarith [mul_nonneg hr0 (div_nonneg hj0 hL0.le)]
  have hnum_le : max (1 - (r : ℝ) * ((j : ℝ) / L) / KScale j L) 0 ≤ 1 := by
    apply max_le _ (by norm_num)
    have : 0 ≤ (r : ℝ) * ((j : ℝ) / L) / KScale j L := by positivity
    linarith
  apply (div_le_div_of_nonneg_right hnum_le hden.le).trans
  apply (div_le_iff₀ hden).mpr
  have hmul := mul_le_mul_of_nonneg_left hden_ge hL0.le
  rw [mul_one_div_cancel hL0.ne'] at hmul
  linarith

lemma countRatioK_zero_of_large (j L d r : ℕ) (hL : 0 < L)
    (hr : KScale j L ≤ (r : ℝ) * ((j : ℝ) / L)) : countRatioK j L d r = 0 := by
  unfold countRatioK
  have hK := KScale_pos j L
  have h1 : 1 ≤ (r : ℝ) * ((j : ℝ) / L) / KScale j L := (one_le_div hK).mpr hr
  rw [max_eq_right (sub_nonpos.mpr h1), zero_div]

def scaleSumK8 (j L N : ℕ) (eps : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (min N ((L + j) / j)), ∑ d ∈ Icc 1 j,
    (N.choose k : ℝ) * (E8_count j L k d : ℝ) * eps d * countRatioK j L d (N - k)

lemma scaleSumK8_nonneg (j L N : ℕ) (eps : ℕ → ℝ) (he : ∀ d ∈ Icc 1 j, 0 ≤ eps d) :
    0 ≤ scaleSumK8 j L N eps := by
  apply sum_nonneg
  intro k _
  apply sum_nonneg
  intro d hd
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (he d hd))
    (countRatioK_nonneg j L d (N - k))

lemma mass_scale_bound_k (A : AtomSystem) (m n h k d : ℕ) (hd : 1 ≤ d)
    (e : ℝ) (he : 0 ≤ e)
    (heps : ∀ P ∈ scaleCarriersK8 A m n h k d, coeff8 A m P ≤ e) :
    (∑ P ∈ scaleCarriersK8 A m n h k d,
      coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h))) ≤
      ((activePrimes8 A m n h).card.choose k : ℝ) *
        (E8_count (scaleJ8 h) (scaleL8 h) k d : ℝ) * e *
          countRatioK (scaleJ8 h) (scaleL8 h) d ((activePrimes8 A m n h).card - k) *
            max (B8 A m n - 1) 0 := by
  let D := scaleCarriersK8 A m n h k d
  let N := (activePrimes8 A m n h).card
  let j := scaleJ8 h
  let L := scaleL8 h
  let K := KScale j L
  let r := N - k
  let c := max (1 - (r : ℝ) * ((j : ℝ) / L) / K) 0
  let den := (d : ℝ) / L + (r : ℝ) * ((j : ℝ) / L)
  have hL : (0 : ℝ) < L := by exact_mod_cast Rounded8.scaleL8_pos h
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ c := le_max_right _ _
  have hdenpos : 0 < den := by dsimp [den]; positivity
  have hk : 0 < K := KScale_pos j L
  have hb : 0 ≤ max (B8 A m n - 1) 0 := le_max_right _ _
  by_cases hD : D.Nonempty
  · obtain ⟨P0, hP0⟩ := hD
    have hden : den ≤ max (B8 A m n - 1) 0 := B8_scale_lower_k A m n h k d P0 hP0
    have hbound (P : ℕ) (hP : P ∈ D) : coeff8 A m P * (1 - U8 A m P n / K) ≤ e * c := by
      have hl := U8_scale_lower_k A m n h k d P hP
      have hclip : 1 - U8 A m P n / K ≤ c :=
        (sub_le_sub_left (div_le_div_of_nonneg_right hl hk.le) 1).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left hclip (coeff8_nonneg A m P)).trans
        (mul_le_mul_of_nonneg_right (heps P hP) hc)
    have hcount : (D.card : ℝ) ≤ (N.choose k * E8_count j L k d : ℕ) := by
      exact_mod_cast carrier_count_exact_k A m n h k d
    have hr : e * c ≤ (e * c / den) * max (B8 A m n - 1) 0 := by
      calc
        _ = (e * c / den) * den := (div_mul_cancel₀ _ hdenpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (div_nonneg (mul_nonneg he hc) hdenpos.le)
    calc
      _ ≤ ∑ _P ∈ D, e * c := sum_le_sum hbound
      _ = (D.card : ℝ) * (e * c) := by simp
      _ ≤ ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) * (e * c) := by
        rw [Nat.cast_mul] at hcount
        exact mul_le_mul_of_nonneg_right hcount (mul_nonneg he hc)
      _ ≤ ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) * ((e * c / den) * max (B8 A m n - 1) 0) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by change _ = (N.choose k : ℝ) * (E8_count j L k d : ℝ) * e * (c / den) * _; ring
  · have hDe : scaleCarriersK8 A m n h k d = ∅ := not_nonempty_iff_eq_empty.mp hD
    rw [hDe, sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) he)
      (countRatioK_nonneg j L d r)) hb

lemma height_sum_eq_k (A : AtomSystem) (m n h : ℕ) :
    (∑ P ∈ heightCarriers8 A m n h,
      coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h))) =
      ∑ k ∈ Icc 1 (min (activePrimes8 A m n h).card ((scaleL8 h + scaleJ8 h) / scaleJ8 h)),
        ∑ d ∈ Icc 1 (scaleJ8 h),
          ∑ P ∈ scaleCarriersK8 A m n h k d,
            coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h)) := by
  classical
  let ks := Icc 1 (min (activePrimes8 A m n h).card ((scaleL8 h + scaleJ8 h) / scaleJ8 h))
  let ds := Icc 1 (scaleJ8 h)
  let pairFn : ℕ → ℕ × ℕ := fun P => (carrierPrimeCount8 A m P, carrierMassIndex8 A m P)
  have hmaps : ∀ P ∈ heightCarriers8 A m n h, pairFn P ∈ ks.product ds := by
    intro P hP
    have hp := mem_filter.mp hP
    have hmem : P ∈ scaleCarriersK8 A m n h (carrierPrimeCount8 A m P) (carrierMassIndex8 A m P) :=
      mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2, rfl, rfl⟩
    have hr := scaleCarriersK8_range A m n h _ _ ⟨P, hmem⟩
    exact mem_product.mpr hr
  rw [← sum_fiberwise_of_maps_to hmaps, Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro d _
  apply sum_congr
  · ext P
    simp only [heightCarriers8, scaleCarriersK8, pairFn, mem_filter, Prod.ext_iff]
    tauto
  · intros; rfl

lemma height_bound_from_scale8 (A : AtomSystem) (m : ℕ) (hH : H A m < Hstar) (n h : ℕ)
    (eps : ℕ → ℝ)
    (heps : ∀ d ∈ Icc 1 (scaleJ8 h),
      min (epsilon8 ((scaleJ8 h : ℝ) / scaleL8 h) (1 + (d : ℝ) / scaleL8 h))
        (tailEpsilon8 ((scaleJ8 h : ℝ) / scaleL8 h)) ≤ eps d)
    (heps0 : ∀ d ∈ Icc 1 (scaleJ8 h), 0 ≤ eps d) :
    (∑ P ∈ heightCarriers8 A m n h,
      coeff8 A m P * (1 - U8 A m P n / KScale (scaleJ8 h) (scaleL8 h))) ≤
      scaleSumK8 (scaleJ8 h) (scaleL8 h) (activePrimes8 A m n h).card eps * max (B8 A m n - 1) 0 := by
  let j := scaleJ8 h
  let L := scaleL8 h
  let N := (activePrimes8 A m n h).card
  rw [height_sum_eq_k]
  calc
    _ ≤ ∑ k ∈ Icc 1 (min N ((L + j) / j)), ∑ d ∈ Icc 1 j,
        (N.choose k : ℝ) * (E8_count j L k d : ℝ) * eps d * countRatioK j L d (N - k) *
          max (B8 A m n - 1) 0 := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro d hd
      apply mass_scale_bound_k A m n h k d (mem_Icc.mp hd).1 _ (heps0 d hd)
      intro P hP
      have hp := mem_filter.mp hP
      have hmin : coeff8 A m P ≤
          min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L)) := by
        apply le_min
        · have hb := coefficient_bound8 A m hH P hp.1
          rw [carrier_mass_scale8 A m P hp.1, theta8_scale, hp.2.2.1, hp.2.2.2.2] at hb
          exact hb
        · have ht := coefficient_tail_bound8 A m hH P hp.1
          rw [theta8_scale, hp.2.2.1] at ht
          exact ht
      exact hmin.trans (heps d hd)
    _ = scaleSumK8 j L N eps * max (B8 A m n - 1) 0 := by
      simp only [scaleSumK8, sum_mul]

end

section

def exponentsExec8 (j L : ℕ) : Finset ℕ :=
  ((Icc 8 15).biUnion (fun a => (range (L + 1)).image (fun r => a * 2 ^ r))).filter
    (fun e => j ≤ e ∧ e ≤ L)

lemma exponents8_eq_exec (j L : ℕ) : exponents8 j L = exponentsExec8 j L := by
  classical
  ext e
  simp only [exponents8, exponentsExec8, mem_filter, mem_Icc, mem_biUnion, mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, a, ha, r, hr, he⟩
    exact ⟨⟨a, ha, r, hr, he.symm⟩, hlo, hhi⟩
  · rintro ⟨⟨a, ha, r, hr, he⟩, hlo, hhi⟩
    exact ⟨⟨hlo, hhi⟩, a, ha, r, hr, he.symm⟩

def mulRowBase (cap : ℕ) : List ℕ :=
  (List.range (cap + 1)).map (fun s => if s = 0 then 1 else 0)

def mulRowStep (E : Finset ℕ) (cap : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (cap + 1)).map (fun s => ∑ e ∈ E, if e ≤ s then row[s - e]?.getD 0 else 0)

def mulRowStepFast : List ℕ → List ℕ → List ℕ
  | [], row => List.replicate row.length 0
  | e :: es, row =>
    List.zipWith (· + ·) (mulRowStepFast es row) ((List.replicate e 0 ++ row).take row.length)

lemma mulRowStepFast_length (es row : List ℕ) :
    (mulRowStepFast es row).length = row.length := by
  induction es with
  | nil => simp [mulRowStepFast]
  | cons e es ih => simp [mulRowStepFast, ih]

private lemma mul_shifted_get (row : List ℕ) (e s : ℕ) (hs : s < row.length) :
    (((List.replicate e 0 ++ row).take row.length)[s]?.getD 0) =
      if e ≤ s then row[s - e]?.getD 0 else 0 := by
  rw [List.getElem?_take_of_lt hs]
  by_cases he : e ≤ s
  · rw [if_pos he, List.getElem?_append_right (by simpa using he), List.length_replicate]
  · rw [if_neg he, List.getElem?_append_left (by simpa using (lt_of_not_ge he)), List.getElem?_replicate]
    simp [show s < e by omega]

private lemma mul_zip_get (a b : List ℕ) (s : ℕ) (ha : s < a.length) (hb : s < b.length) :
    (List.zipWith (· + ·) a b)[s]?.getD 0 = a[s]?.getD 0 + b[s]?.getD 0 := by
  simp [List.getElem?_eq_getElem, ha, hb, show s < min a.length b.length by omega]

lemma mulRowStepFast_get (es row : List ℕ) (s : ℕ) (hs : s < row.length) :
    (mulRowStepFast es row)[s]?.getD 0 =
      (es.map (fun e => if e ≤ s then row[s - e]?.getD 0 else 0)).sum := by
  induction es with
  | nil => simp [mulRowStepFast, hs]
  | cons e es ih =>
    rw [mulRowStepFast, mul_zip_get _ _ _ (by simpa [mulRowStepFast_length] using hs) (by simpa using hs),
      ih, mul_shifted_get row e s hs]
    simp only [List.map_cons, List.sum_cons]
    omega

lemma mulRowStepFast_eq (es : List ℕ) (E : Finset ℕ) (cap : ℕ) (row : List ℕ)
    (hnd : es.Nodup) (hE : es.toFinset = E) (hlen : row.length = cap + 1) :
    mulRowStepFast es row = mulRowStep E cap row := by
  apply List.ext_getElem?
  intro s
  by_cases hs : s < row.length
  · have hcap : s ≤ cap := by omega
    have hget := mulRowStepFast_get es row s hs
    rw [← List.sum_toFinset _ hnd, hE] at hget
    change (mulRowStepFast es row)[s]?.getD 0 = _ at hget
    have he : (mulRowStep E cap row)[s]?.getD 0 =
        ∑ e ∈ E, if e ≤ s then row[s - e]?.getD 0 else 0 := by
      simp [mulRowStep, List.getElem?_eq_getElem, show s < cap + 1 by omega]
    have hfast : s < (mulRowStepFast es row).length := by simpa [mulRowStepFast_length] using hs
    have hslow : s < (mulRowStep E cap row).length := by simpa [mulRowStep, hlen] using hs
    rw [List.getElem?_eq_getElem hfast, List.getElem?_eq_getElem hslow]
    apply congrArg some
    simpa only [List.getElem?_eq_getElem hfast, List.getElem?_eq_getElem hslow, Option.getD_some] using
      hget.trans he.symm
  · rw [List.getElem?_eq_none (by simpa [mulRowStepFast_length] using (le_of_not_gt hs)),
      List.getElem?_eq_none (by simpa [mulRowStep, hlen] using (le_of_not_gt hs))]

lemma mul_coefficient_recurrence (E : Finset ℕ) (k s : ℕ) :
    (((∑ e ∈ E, (X : Polynomial ℕ) ^ e) ^ (k + 1)).coeff s) =
      ∑ e ∈ E, if e ≤ s then ((∑ e ∈ E, (X : Polynomial ℕ) ^ e) ^ k).coeff (s - e) else 0 := by
  classical
  rw [pow_succ, mul_sum, finsetSum_coeff]
  simp_rw [coeff_mul_X_pow']

lemma mul_row_certificate_correct (E : Finset ℕ) (cap lim : ℕ) (rows : List (List ℕ))
    (hb : rows[0]?.getD [] = mulRowBase cap)
    (hstep : ∀ k ∈ range lim, rows[k + 1]?.getD [] = mulRowStep E cap (rows[k]?.getD [])) :
    ∀ k, k ≤ lim → ∀ s, s ≤ cap →
      (rows[k]?.getD [])[s]?.getD 0 = ((∑ e ∈ E, (X : Polynomial ℕ) ^ e) ^ k).coeff s := by
  intro k hk
  induction k with
  | zero =>
    intro s hs
    rw [hb]
    simp only [mulRowBase, List.getElem?_map, List.getElem?_range (by omega : s < cap + 1),
      Option.map_some, Option.getD_some, pow_zero, coeff_one, eq_comm]
  | succ k ih =>
    intro s hs
    rw [hstep k (mem_range.mpr (by omega))]
    simp only [mulRowStep, List.getElem?_map, List.getElem?_range (by omega : s < cap + 1),
      Option.map_some, Option.getD_some, mul_coefficient_recurrence]
    apply sum_congr rfl
    intro e _
    split_ifs
    · exact ih (by omega) _ ((Nat.sub_le s e).trans hs)
    · rfl

lemma mul_count_from_certificates (j L d k lim : ℕ) (fullRows omitRows : List (List ℕ))
    (hk : k ≤ lim) (hd : d ≤ j)
    (hf0 : fullRows[0]?.getD [] = mulRowBase (L + j))
    (hf : ∀ n ∈ range lim,
      fullRows[n + 1]?.getD [] = mulRowStep (exponentsExec8 j L) (L + j) (fullRows[n]?.getD []))
    (ho0 : omitRows[0]?.getD [] = mulRowBase (L + j))
    (ho : ∀ n ∈ range lim,
      omitRows[n + 1]?.getD [] = mulRowStep ((exponentsExec8 j L).erase j) (L + j) (omitRows[n]?.getD [])) :
    (fullRows[k]?.getD [])[L + d]?.getD 0 - (omitRows[k]?.getD [])[L + d]?.getD 0 = E8_count j L k d := by
  rw [mul_row_certificate_correct _ _ _ fullRows hf0 hf k hk _ (by omega),
    mul_row_certificate_correct _ _ _ omitRows ho0 ho k hk _ (by omega)]
  simp only [E8_count, polyP8, polyOmit8, exponents8_eq_exec]

end
end Erdos708H883Split
