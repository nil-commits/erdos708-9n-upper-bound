import Erdos708.H883.Split.TailSum

open Finset BigOperators

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

lemma epsilon8_le_moment (θ s : ℝ) (r : ℕ) (hr : r ∈ momentRange8 θ s) :
    epsilon8 θ s ≤ momentBound8 θ s r := by
  have hne : (momentRange8 θ s).Nonempty := ⟨r, hr⟩
  rw [epsilon8, dite_eq_left hne]
  exact inf'_le (momentBound8 θ s) hr

lemma momentBound8_eq_desc (θ s : ℝ) (r v : ℕ)
    (hv : Erdos708H97.maximizingVertex ((T - s) / θ) r = v) :
    momentBound8 θ s r =
      θ * ((v : ℝ) - (T - s) / θ) * (Hstar / θ) ^ r / (v.descFactorial r : ℝ) := by
  unfold momentBound8 Erdos708H97.hingeMajorant
  rw [hv]
  have hdesc : (v.choose r : ℝ) * (r.factorial : ℝ) = (v.descFactorial r : ℝ) := by
    exact_mod_cast (mul_comm (v.choose r) r.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose v r).symm
  rw [← hdesc]
  ring

end

def KScaleQ (j L : ℕ) : ℚ := (K40 j L : ℚ) / 40

def lamScaleQ (j L : ℕ) : ℚ :=
  (9 / 8 : ℚ) * KScaleQ j L / (KScaleQ j L - 1025 / 1024 - (1 / 3 : ℚ) * ((j : ℚ) / L))

def ratioKQ (j L d r : ℕ) : ℚ :=
  max (1 - (r : ℚ) * ((j : ℚ) / L) / KScaleQ j L) 0 / ((d : ℚ) / L + (r : ℚ) * ((j : ℚ) / L))

def dpNmax8 (j L : ℕ) : ℕ := (K40 j L * L) / (40 * j) + (L + j) / j

def countsFromMulRows (j L k : ℕ) (fullRows omitRows : List (List ℕ)) : List ℕ :=
  (List.range j).map (fun i =>
    (fullRows[k]?.getD [])[L + (i + 1)]?.getD 0 - (omitRows[k]?.getD [])[L + (i + 1)]?.getD 0)

def dpTermQ (j L N : ℕ) (ep : List ℚ) (counts : List (List ℕ)) : ℚ :=
  ∑ k ∈ Icc 1 (min N ((L + j) / j)), ∑ d ∈ Icc 1 j,
    (N.choose k : ℚ) * ((counts[k]?.getD [])[d - 1]?.getD 0 : ℚ) * (ep[d - 1]?.getD 0) * ratioKQ j L d (N - k)

def midGFTermQ (j L rmax : ℕ) (x P : ℚ) (ep : List ℚ) : ℚ :=
  ∑ r ∈ range (rmax + 1), (1 - P)⁻¹ ^ r * ∑ d ∈ Icc 1 j,
    x⁻¹ ^ (L + d) * (ep[d - 1]?.getD 0) * ratioKQ j L d r

lemma KScaleQ_cast (j L : ℕ) : (KScaleQ j L : ℝ) = KScale j L := by
  simp [KScaleQ, KScale]

lemma lamScaleQ_cast (j L : ℕ) : (lamScaleQ j L : ℝ) = lamScale j L := by
  simp [lamScaleQ, lamScale, KScaleQ, KScale, rho, Hstar]

lemma ratioKQ_cast (j L d r : ℕ) : (ratioKQ j L d r : ℝ) = countRatioK j L d r := by
  simp [ratioKQ, countRatioK, KScaleQ, KScale, Rat.cast_max]

lemma K40_pos (j L : ℕ) : 0 < K40 j L := by
  unfold K40
  split_ifs <;> try norm_num
  all_goals split <;> norm_num

def exponentsFast8 (j L : ℕ) : Finset ℕ :=
  ((Icc 8 15).biUnion (fun a => (range (Nat.log2 L + 1)).image (fun r => a * 2 ^ r))).filter
    (fun e => j ≤ e ∧ e ≤ L)

private lemma lt_two_pow_self_aux (r : ℕ) : r < 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]
    omega

private lemma pow_log2_gt {L : ℕ} : L < 2 ^ (Nat.log2 L + 1) := by
  induction L using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> decide
    · rw [Nat.log2_def, if_pos (by omega), Nat.pow_succ]
      have hsub := ih (n / 2) (Nat.div_lt_self (by omega) (by omega))
      omega

lemma exponentsExec8_eq_fast (j L : ℕ) : exponentsExec8 j L = exponentsFast8 j L := by
  classical
  ext e
  simp only [exponentsExec8, exponentsFast8, mem_filter, mem_Icc, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨⟨a, ha, r, _, he⟩, hlo, hhi⟩
    have h2r : 2 ^ r ≤ L := by
      have hle : 2 ^ r ≤ a * 2 ^ r := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hgt : L < 2 ^ (Nat.log2 L + 1) := pow_log2_gt
    have hr_lt : r < Nat.log2 L + 1 := by
      by_contra hge
      have hge' : Nat.log2 L + 1 ≤ r := by omega
      have hpow : 2 ^ (Nat.log2 L + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hge'
      omega
    exact ⟨⟨a, ha, r, hr_lt, he⟩, hlo, hhi⟩
  · rintro ⟨⟨a, ha, r, _, he⟩, hlo, hhi⟩
    have hr_two : r < 2 ^ r := lt_two_pow_self_aux r
    have hle : 2 ^ r ≤ a * 2 ^ r := Nat.le_mul_of_pos_left _ (by omega)
    have h2r : 2 ^ r ≤ L := hle.trans (by omega : a * 2 ^ r ≤ L)
    exact ⟨⟨a, ha, r, Nat.lt_succ_of_lt (hr_two.trans_le h2r), he⟩, hlo, hhi⟩

lemma exponents8_eq_fast (j L : ℕ) : exponents8 j L = exponentsFast8 j L :=
  (exponents8_eq_exec j L).trans (exponentsExec8_eq_fast j L)

lemma countsFromMulRows_correct (j L lim : ℕ) (es eso : List ℕ)
    (hes_nd : es.Nodup) (hes_eq : es.toFinset = exponentsFast8 j L)
    (heso_nd : eso.Nodup) (heso_eq : eso.toFinset = (exponentsFast8 j L).erase j)
    (fullRows omitRows : List (List ℕ))
    (hf0 : fullRows[0]?.getD [] = mulRowBase (L + j))
    (hf : ∀ n ∈ range lim,
      fullRows[n + 1]?.getD [] = mulRowStepFast es (fullRows[n]?.getD []))
    (ho0 : omitRows[0]?.getD [] = mulRowBase (L + j))
    (ho : ∀ n ∈ range lim,
      omitRows[n + 1]?.getD [] = mulRowStepFast eso (omitRows[n]?.getD []))
    (hlen_f : ∀ n ∈ range lim, (fullRows[n]?.getD []).length = L + j + 1)
    (hlen_o : ∀ n ∈ range lim, (omitRows[n]?.getD []).length = L + j + 1) :
    ∀ k ∈ Icc 1 lim, ∀ d ∈ Icc 1 j,
      (((List.range (lim + 1)).map (fun k => countsFromMulRows j L k fullRows omitRows))[k]?.getD [])[d - 1]?.getD 0 =
        E8_count j L k d := by
  intro k hk d hd
  have hk' := mem_Icc.mp hk
  have hd' := mem_Icc.mp hd
  have hdi : d - 1 < j := by omega
  have hes_exec : es.toFinset = exponentsExec8 j L :=
    hes_eq.trans (exponentsExec8_eq_fast j L).symm
  have heso_exec : eso.toFinset = (exponentsExec8 j L).erase j := by
    rw [heso_eq, exponentsExec8_eq_fast]
  have hf' : ∀ n ∈ range lim,
      fullRows[n + 1]?.getD [] = mulRowStep (exponentsExec8 j L) (L + j) (fullRows[n]?.getD []) := by
    intro n hn
    rw [hf n hn]
    exact mulRowStepFast_eq _ _ _ _ hes_nd hes_exec (hlen_f n hn)
  have ho' : ∀ n ∈ range lim,
      omitRows[n + 1]?.getD [] = mulRowStep ((exponentsExec8 j L).erase j) (L + j) (omitRows[n]?.getD []) := by
    intro n hn
    rw [ho n hn]
    exact mulRowStepFast_eq _ _ _ _ heso_nd heso_exec (hlen_o n hn)
  simp only [List.getElem?_map, List.getElem?_range (by omega : k < lim + 1),
    Option.map_some, Option.getD_some, countsFromMulRows, List.getElem?_range hdi]
  rw [show d - 1 + 1 = d by omega]
  exact mul_count_from_certificates j L d k lim fullRows omitRows hk'.2 hd'.2 hf0 hf' ho0 ho'

lemma numeric_dp_scale_bound (j L : ℕ) (hj : 0 < j) (hL : 0 < L) (b : ℚ) (hb0 : 0 ≤ b)
    (hlam0 : 0 ≤ lamScale j L) (counts : List (List ℕ)) (ep : List ℚ)
    (hc : ∀ k ∈ Icc 1 ((L + j) / j), ∀ d ∈ Icc 1 j,
      (counts[k]?.getD [])[d - 1]?.getD 0 = E8_count j L k d)
    (he : ∀ d ∈ Icc 1 j,
      min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L)) ≤ (ep[d - 1]?.getD 0 : ℚ))
    (he0 : ∀ d ∈ Icc 1 j, 0 ≤ (ep[d - 1]?.getD 0 : ℚ))
    (hb : ∀ N ∈ range (dpNmax8 j L + 1), lamScaleQ j L * dpTermQ j L N ep counts ≤ b) :
    ∀ N, lamScale j L *
        scaleSumK8 j L N (fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))) ≤
      (b : ℝ) := by
  intro N
  let eps : ℕ → ℝ := fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))
  have hle_ep : scaleSumK8 j L N eps ≤ scaleSumK8 j L N (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ)) := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro d hd
    have hmul := mul_le_mul_of_nonneg_left (he d hd) (mul_nonneg (Nat.cast_nonneg (N.choose k)) (Nat.cast_nonneg (E8_count j L k d)))
    exact mul_le_mul_of_nonneg_right hmul (countRatioK_nonneg j L d (N - k))
  by_cases hN : N ≤ dpNmax8 j L
  · have hcast : scaleSumK8 j L N (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ)) =
        (dpTermQ j L N ep counts : ℝ) := by
      simp only [scaleSumK8, dpTermQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, ratioKQ_cast]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro d hd
      have hk_range : k ∈ Icc 1 ((L + j) / j) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (min_le_right _ _)⟩
      rw [hc k hk_range d hd]
    have hbound : lamScale j L * (dpTermQ j L N ep counts : ℝ) ≤ (b : ℝ) := by
      rw [← lamScaleQ_cast]
      exact_mod_cast hb N (mem_range.mpr (by omega))
    calc
      lamScale j L * scaleSumK8 j L N eps ≤
          lamScale j L * scaleSumK8 j L N (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_ep hlam0
      _ = lamScale j L * (dpTermQ j L N ep counts : ℝ) := by rw [hcast]
      _ ≤ (b : ℝ) := hbound
  · have hzero : scaleSumK8 j L N eps = 0 := by
      apply sum_eq_zero
      intro k hk
      apply sum_eq_zero
      intro d _
      have hkd : k ≤ (L + j) / j := (mem_Icc.mp hk).2.trans (min_le_right _ _)
      have hgt : (K40 j L * L) / (40 * j) < N - k := by
        dsimp only [dpNmax8] at hN; omega
      have hdiv_lt : K40 j L * L < (N - k) * (40 * j) := by
        have h1 : (40 * j) * ((K40 j L * L) / (40 * j)) + (K40 j L * L) % (40 * j) = K40 j L * L :=
          Nat.div_add_mod _ _
        have h2 : (K40 j L * L) % (40 * j) < 40 * j := Nat.mod_lt _ (by positivity)
        have h3 : (K40 j L * L) / (40 * j) + 1 ≤ N - k := hgt
        nlinarith
      have hK_le : KScale j L ≤ ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) := by
        have hr : (K40 j L : ℝ) * L < ((N - k : ℕ) : ℝ) * (40 * j) := by exact_mod_cast hdiv_lt
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
        unfold KScale
        apply (div_le_iff₀ (by norm_num)).mpr
        calc
          (K40 j L : ℝ) ≤ ((N - k : ℕ) : ℝ) * (40 * (j : ℝ)) / L :=
            (le_div_iff₀ hL0).mpr hr.le
          _ = ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) * 40 := by ring
      rw [countRatioK_zero_of_large j L d (N - k) hL hK_le, mul_zero]
    rw [hzero, mul_zero]
    exact_mod_cast hb0

lemma floor_scale_div_eq (j L : ℕ) (hj : 0 < j) (hL : 0 < L) :
    ⌊KScale j L / ((j : ℝ) / L)⌋₊ = (K40 j L * L) / (40 * j) := by
  have heq : KScale j L / ((j : ℝ) / L) = ((K40 j L * L : ℕ) : ℝ) / ((40 * j : ℕ) : ℝ) := by
    unfold KScale
    push_cast
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp
  rw [heq, Nat.floor_div_eq_div]

lemma numeric_midgf_scale_bound (j L : ℕ) (hj : 0 < j) (hL : 0 < L) (x P b : ℚ)
    (hx0 : 0 < x) (hP1 : P < 1) (hlam0 : 0 ≤ lamScale j L)
    (hP_ub : (∑ e ∈ exponentsExec8 j L, x ^ e) ≤ P) (ep : List ℚ)
    (he : ∀ d ∈ Icc 1 j,
      min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L)) ≤ (ep[d - 1]?.getD 0 : ℚ))
    (he0 : ∀ d ∈ Icc 1 j, 0 ≤ (ep[d - 1]?.getD 0 : ℚ))
    (hb : lamScaleQ j L * midGFTermQ j L ((K40 j L * L) / (40 * j)) x P ep ≤ b) :
    ∀ N, lamScale j L *
        scaleSumK8 j L N (fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))) ≤
      (b : ℝ) := by
  intro N
  let eps : ℕ → ℝ := fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))
  have hle_ep : scaleSumK8 j L N eps ≤ scaleSumK8 j L N (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ)) := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro d hd
    have hmul := mul_le_mul_of_nonneg_left (he d hd) (mul_nonneg (Nat.cast_nonneg (N.choose k)) (Nat.cast_nonneg (E8_count j L k d)))
    exact mul_le_mul_of_nonneg_right hmul (countRatioK_nonneg j L d (N - k))
  have hP_ubR : (∑ e ∈ exponents8 j L, (x : ℝ) ^ e) ≤ (P : ℝ) := by
    rw [exponents8_eq_exec]
    exact_mod_cast hP_ub
  have hgf := mid_gf_scale_bound j L N hj hL (x : ℝ) (P : ℝ) (by exact_mod_cast hx0) hP_ubR
    (by exact_mod_cast hP1) (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ))
    (fun d hd => by exact_mod_cast he0 d hd)
  rw [floor_scale_div_eq j L hj hL] at hgf
  have hcast :
      (∑ r ∈ range ((K40 j L * L) / (40 * j) + 1),
        (1 - (P : ℝ))⁻¹ ^ r * ∑ d ∈ Icc 1 j, (x : ℝ)⁻¹ ^ (L + d) * ((ep[d - 1]?.getD 0 : ℚ) : ℝ) * countRatioK j L d r) =
      (midGFTermQ j L ((K40 j L * L) / (40 * j)) x P ep : ℝ) := by
    simp only [midGFTermQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_sub,
      Rat.cast_one, ratioKQ_cast]
  have hbound : lamScale j L * (midGFTermQ j L ((K40 j L * L) / (40 * j)) x P ep : ℝ) ≤ (b : ℝ) := by
    rw [← lamScaleQ_cast]
    exact_mod_cast hb
  calc
    lamScale j L * scaleSumK8 j L N eps ≤
        lamScale j L * scaleSumK8 j L N (fun d => ((ep[d - 1]?.getD 0 : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hle_ep hlam0
    _ ≤ lamScale j L * (midGFTermQ j L ((K40 j L * L) / (40 * j)) x P ep : ℝ) :=
      mul_le_mul_of_nonneg_left (hgf.trans_eq hcast) hlam0
    _ ≤ (b : ℝ) := hbound

lemma countRatioK_le_nat_div (j L d r t R : ℕ) (hL : 0 < L) (hd : 1 ≤ d) (hR : 0 < R)
    (ht : (K40 j L * L - 40 * r * j) * R ≤ t * (K40 j L * (d + r * j))) :
    countRatioK j L d r ≤ (t : ℝ) / (R : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hK0 : 0 < K40 j L := K40_pos j L
  have hKR : (0 : ℝ) < K40 j L := by exact_mod_cast hK0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  by_cases hlarge : K40 j L * L ≤ 40 * r * j
  · have hK_le : KScale j L ≤ (r : ℝ) * ((j : ℝ) / L) := by
      have hcast : (K40 j L : ℝ) * L ≤ 40 * (r : ℝ) * j := by exact_mod_cast hlarge
      unfold KScale
      rw [div_le_iff₀ (by norm_num)]
      have h1 : (K40 j L : ℝ) ≤ (40 * (r : ℝ) * j) / L := (le_div_iff₀ hL0).mpr hcast
      linarith [show (40 * (r : ℝ) * j) / L = (r : ℝ) * ((j : ℝ) / L) * 40 by ring]
    rw [countRatioK_zero_of_large j L d r hL hK_le]
    positivity
  · have hlt : 40 * r * j < K40 j L * L := by omega
    have hnum_pos : (0 : ℝ) ≤ 1 - (r : ℝ) * ((j : ℝ) / L) / KScale j L := by
      have hcast : 40 * (r : ℝ) * j ≤ (K40 j L : ℝ) * L := by exact_mod_cast hlt.le
      have hK_le : (r : ℝ) * ((j : ℝ) / L) ≤ KScale j L := by
        unfold KScale
        rw [le_div_iff₀ (by norm_num)]
        have h1 : 40 * (r : ℝ) * j / L ≤ (K40 j L : ℝ) := (div_le_iff₀ hL0).mpr hcast
        linarith [show (r : ℝ) * ((j : ℝ) / L) * 40 = 40 * (r : ℝ) * j / L by ring]
      have hKs : 0 < KScale j L := KScale_pos j L
      have hdiv : (r : ℝ) * ((j : ℝ) / L) / KScale j L ≤ 1 := (div_le_one hKs).mpr hK_le
      linarith
    have heq : countRatioK j L d r =
        ((K40 j L * L - 40 * r * j : ℕ) : ℝ) / ((K40 j L * (d + r * j) : ℕ) : ℝ) := by
      unfold countRatioK
      rw [max_eq_left hnum_pos, Nat.cast_sub hlt.le]
      unfold KScale
      push_cast
      have hden_ne : (d : ℝ) + (r : ℝ) * j ≠ 0 := by positivity
      field_simp
    rw [heq]
    have hden_pos : (0 : ℝ) < ((K40 j L * (d + r * j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hK0 (by omega)
    rw [div_le_div_iff₀ hden_pos hR0]
    exact_mod_cast ht

lemma epsilon8_nonneg (θ s : ℝ) (hθ : 0 < θ) : 0 ≤ epsilon8 θ s := by
  unfold epsilon8
  split_ifs with h
  · apply le_inf'
    intro r hr
    have hr' := mem_Icc.mp hr
    have ha0 : 0 ≤ (T - s) / θ := by
      by_contra hlt
      have hfl : ⌊(T - s) / θ⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hlt).le
      have h2 := hr'.1
      have h3 := hr'.2
      omega
    have hra : (r : ℝ) - 1 ≤ (T - s) / θ := by
      have hf := Nat.floor_le ha0
      have h3 : (r : ℝ) ≤ (⌊(T - s) / θ⌋₊ : ℝ) + 1 := by exact_mod_cast hr'.2
      linarith
    have hC := sub_nonneg.mpr (Erdos708H97.Proofs.maximizingVertex_bounds ((T - s) / θ) r hr'.1 hra).2.1.le
    unfold momentBound8 Erdos708H97.hingeMajorant
    have hH : 0 ≤ Hstar := by norm_num [Hstar]
    positivity
  · exact le_rfl

def dpTermNat (j L N : ℕ) (epNum : List ℕ) (counts ratTable : List (List ℕ)) : ℕ :=
  ∑ k ∈ Icc 1 (min N ((L + j) / j)), ∑ d ∈ Icc 1 j,
    N.choose k * ((counts[k]?.getD [])[d - 1]?.getD 0) * (epNum[d - 1]?.getD 0) *
      ((ratTable[N - k]?.getD [])[d - 1]?.getD 0)

lemma numeric_dp_scale_bound_nat (j L epDen R bN bD lamN lamD : ℕ)
    (hj : 0 < j) (hL : 0 < L) (hepDen : 0 < epDen) (hR : 0 < R) (hbD : 0 < bD) (hlamD : 0 < lamD)
    (hlam0 : 0 ≤ lamScale j L) (hlam_le : lamScale j L ≤ (lamN : ℝ) / (lamD : ℝ))
    (counts ratTable : List (List ℕ)) (epNum : List ℕ)
    (hc : ∀ k ∈ Icc 1 ((L + j) / j), ∀ d ∈ Icc 1 j,
      (counts[k]?.getD [])[d - 1]?.getD 0 = E8_count j L k d)
    (he : ∀ d : ℕ, d ∈ Icc 1 j →
      min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L)) ≤
        ((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ))
    (hrat : ∀ r ∈ range ((K40 j L * L) / (40 * j) + 1), ∀ d ∈ Icc 1 j,
      (K40 j L * L - 40 * r * j) * R ≤
        ((ratTable[r]?.getD [])[d - 1]?.getD 0) * (K40 j L * (d + r * j)))
    (hb : ∀ N ∈ range (dpNmax8 j L + 1),
      lamN * dpTermNat j L N epNum counts ratTable * bD ≤ bN * lamD * epDen * R) :
    ∀ N : ℕ, lamScale j L *
        scaleSumK8 j L N (fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))) ≤
      (bN : ℝ) / (bD : ℝ) := by
  intro N
  let eps : ℕ → ℝ := fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))
  have hepDen0 : (0 : ℝ) < epDen := by exact_mod_cast hepDen
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hbD0 : (0 : ℝ) < bD := by exact_mod_cast hbD
  have hlamD0 : (0 : ℝ) < lamD := by exact_mod_cast hlamD
  by_cases hN : N ≤ dpNmax8 j L
  · have hsum_le : scaleSumK8 j L N eps ≤
        ((dpTermNat j L N epNum counts ratTable : ℕ) : ℝ) / ((epDen * R : ℕ) : ℝ) := by
      calc
        scaleSumK8 j L N eps ≤ ∑ k ∈ Icc 1 (min N ((L + j) / j)), ∑ d ∈ Icc 1 j,
            ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) *
              (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ)) *
              (((ratTable[N - k]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / (R : ℝ) := by
          unfold scaleSumK8
          apply sum_le_sum
          intro k hk
          apply sum_le_sum
          intro d hd
          have hd' := mem_Icc.mp hd
          have h1 : eps d ≤ ((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ) := he d hd
          have h2 : countRatioK j L d (N - k) ≤
              (((ratTable[N - k]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / (R : ℝ) := by
            by_cases hr : N - k ≤ (K40 j L * L) / (40 * j)
            · exact countRatioK_le_nat_div j L d (N - k) _ R hL hd'.1 hR
                (hrat (N - k) (mem_range.mpr (by omega)) d hd)
            · have hdiv_lt : K40 j L * L < (N - k) * (40 * j) := by
                have h1' := Nat.div_add_mod (K40 j L * L) (40 * j)
                have h2' : (K40 j L * L) % (40 * j) < 40 * j := Nat.mod_lt _ (by positivity)
                nlinarith [show (K40 j L * L) / (40 * j) + 1 ≤ N - k by omega]
              have hK_le : KScale j L ≤ ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) := by
                have hrR : (K40 j L : ℝ) * L < ((N - k : ℕ) : ℝ) * (40 * j) := by exact_mod_cast hdiv_lt
                have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
                unfold KScale
                rw [div_le_iff₀ (by norm_num)]
                have := (le_div_iff₀ hL0).mpr hrR.le
                linarith [show ((N - k : ℕ) : ℝ) * (40 * (j : ℝ)) / L = ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) * 40 by ring]
              rw [countRatioK_zero_of_large j L d (N - k) hL hK_le]
              positivity
          have hmul := mul_le_mul h1 h2 (countRatioK_nonneg j L d (N - k)) (by positivity)
          have hprod := mul_le_mul_of_nonneg_left hmul
            (mul_nonneg (Nat.cast_nonneg (N.choose k)) (Nat.cast_nonneg (E8_count j L k d)))
          linarith [show (N.choose k : ℝ) * (E8_count j L k d : ℝ) * eps d * countRatioK j L d (N - k) =
            (N.choose k : ℝ) * (E8_count j L k d : ℝ) * (eps d * countRatioK j L d (N - k)) by ring,
            show ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) * ((((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) *
              ((((ratTable[N - k]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / R)) =
              ((N.choose k : ℝ) * (E8_count j L k d : ℝ)) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) *
              (((ratTable[N - k]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / R by ring]
        _ = ((dpTermNat j L N epNum counts ratTable : ℕ) : ℝ) / ((epDen * R : ℕ) : ℝ) := by
          unfold dpTermNat
          push_cast
          rw [sum_div]
          apply sum_congr rfl
          intro k hk
          rw [sum_div]
          apply sum_congr rfl
          intro d hd
          have hk_range : k ∈ Icc 1 ((L + j) / j) :=
            mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (min_le_right _ _)⟩
          rw [hc k hk_range d hd]
          ring
    have hnonneg_sum : 0 ≤ scaleSumK8 j L N eps := by
      unfold scaleSumK8
      apply sum_nonneg
      intro k _
      apply sum_nonneg
      intro d _
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (le_min (epsilon8_nonneg _ _ (div_pos (by exact_mod_cast hj) (by exact_mod_cast hL)))
          (tailEpsilon8_nonneg _ (by positivity))))
        (countRatioK_nonneg j L d (N - k))
    have hmul_le : lamScale j L * scaleSumK8 j L N eps ≤
        ((lamN * dpTermNat j L N epNum counts ratTable : ℕ) : ℝ) / ((lamD * epDen * R : ℕ) : ℝ) := by
      calc
        lamScale j L * scaleSumK8 j L N eps ≤
            ((lamN : ℝ) / (lamD : ℝ)) * (((dpTermNat j L N epNum counts ratTable : ℕ) : ℝ) / ((epDen * R : ℕ) : ℝ)) :=
          mul_le_mul hlam_le hsum_le hnonneg_sum (by positivity)
        _ = _ := by push_cast; ring
    have hden_pos : (0 : ℝ) < ((lamD * epDen * R : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hlamD hepDen) hR
    have hbound : ((lamN * dpTermNat j L N epNum counts ratTable : ℕ) : ℝ) / ((lamD * epDen * R : ℕ) : ℝ) ≤
        (bN : ℝ) / (bD : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hbD0]
      exact_mod_cast (show (lamN * dpTermNat j L N epNum counts ratTable) * bD ≤
        bN * (lamD * epDen * R) by linarith [hb N (mem_range.mpr (by omega))])
    exact hmul_le.trans hbound
  · have hzero : scaleSumK8 j L N eps = 0 := by
      apply sum_eq_zero
      intro k hk
      apply sum_eq_zero
      intro d _
      have hkd : k ≤ (L + j) / j := (mem_Icc.mp hk).2.trans (min_le_right _ _)
      have hgt : (K40 j L * L) / (40 * j) < N - k := by
        dsimp only [dpNmax8] at hN; omega
      have hdiv_lt : K40 j L * L < (N - k) * (40 * j) := by
        have h1 := Nat.div_add_mod (K40 j L * L) (40 * j)
        have h2 : (K40 j L * L) % (40 * j) < 40 * j := Nat.mod_lt _ (by positivity)
        nlinarith
      have hK_le : KScale j L ≤ ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) := by
        have hr : (K40 j L : ℝ) * L < ((N - k : ℕ) : ℝ) * (40 * j) := by exact_mod_cast hdiv_lt
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
        unfold KScale
        rw [div_le_iff₀ (by norm_num)]
        have := (le_div_iff₀ hL0).mpr hr.le
        linarith [show ((N - k : ℕ) : ℝ) * (40 * (j : ℝ)) / L = ((N - k : ℕ) : ℝ) * ((j : ℝ) / L) * 40 by ring]
      rw [countRatioK_zero_of_large j L d (N - k) hL hK_le, mul_zero]
    rw [hzero, mul_zero]
    positivity

def midGFTermNat (j L rmax xN xD pN pD : ℕ) (epNum : List ℕ) (ratTable : List (List ℕ)) : ℕ :=
  xD ^ L * ∑ r ∈ range (rmax + 1), pD ^ r * (pD - pN) ^ (rmax - r) *
    ∑ d ∈ Icc 1 j, xD ^ d * xN ^ (j - d) * (epNum[d - 1]?.getD 0) *
      ((ratTable[r]?.getD [])[d - 1]?.getD 0)

lemma numeric_midgf_scale_bound_nat (j L epDen R bN bD lamN lamD xN xD pN pD : ℕ)
    (hj : 0 < j) (hL : 0 < L) (hepDen : 0 < epDen) (hR : 0 < R) (hbD : 0 < bD) (hlamD : 0 < lamD)
    (hxN : 0 < xN) (hxD : 0 < xD) (hpN : pN < pD)
    (hlam0 : 0 ≤ lamScale j L) (hlam_le : lamScale j L ≤ (lamN : ℝ) / (lamD : ℝ))
    (es : List ℕ) (hes_nd : es.Nodup) (hes_eq : es.toFinset = exponentsFast8 j L)
    (hp_nat : pD * (es.map (fun e => xN ^ e * xD ^ (L - e))).sum ≤ pN * xD ^ L)
    (ratTable : List (List ℕ)) (epNum : List ℕ)
    (he : ∀ d : ℕ, d ∈ Icc 1 j →
      min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L)) ≤
        ((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ))
    (hrat : ∀ r ∈ range ((K40 j L * L) / (40 * j) + 1), ∀ d ∈ Icc 1 j,
      (K40 j L * L - 40 * r * j) * R ≤
        ((ratTable[r]?.getD [])[d - 1]?.getD 0) * (K40 j L * (d + r * j)))
    (hgf : lamN * midGFTermNat j L ((K40 j L * L) / (40 * j)) xN xD pN pD epNum ratTable * bD ≤
      bN * lamD * (pD - pN) ^ ((K40 j L * L) / (40 * j)) * xN ^ (L + j) * epDen * R) :
    ∀ N : ℕ, lamScale j L *
        scaleSumK8 j L N (fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))) ≤
      (bN : ℝ) / (bD : ℝ) := by
  intro N
  let eps : ℕ → ℝ := fun d => min (epsilon8 ((j : ℝ) / L) (1 + (d : ℝ) / L)) (tailEpsilon8 ((j : ℝ) / L))
  let rmax := (K40 j L * L) / (40 * j)
  let x : ℝ := (xN : ℝ) / (xD : ℝ)
  let P : ℝ := (pN : ℝ) / (pD : ℝ)
  have hxN0 : (0 : ℝ) < xN := by exact_mod_cast hxN
  have hxD0 : (0 : ℝ) < xD := by exact_mod_cast hxD
  have hpD0 : (0 : ℝ) < pD := by exact_mod_cast (by omega : 0 < pD)
  have hpDiff0 : (0 : ℝ) < ((pD - pN : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < pD - pN)
  have hepDen0 : (0 : ℝ) < epDen := by exact_mod_cast hepDen
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hbD0 : (0 : ℝ) < bD := by exact_mod_cast hbD
  have hlamD0 : (0 : ℝ) < lamD := by exact_mod_cast hlamD
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hP1 : P < 1 := by dsimp [P]; rw [div_lt_one hpD0]; exact_mod_cast hpN
  have hP_ub : (∑ e ∈ exponents8 j L, x ^ e) ≤ P := by
    have hes_exp : es.toFinset = exponents8 j L := hes_eq.trans (exponents8_eq_fast j L).symm
    have he_le : ∀ e ∈ exponents8 j L, e ≤ L := by
      intro e he'
      rw [exponents8_eq_fast] at he'
      exact (mem_filter.mp he').2.2
    have hsum_cast : (∑ e ∈ exponents8 j L, x ^ e) =
        ((es.map (fun e => xN ^ e * xD ^ (L - e))).sum : ℝ) / (xD : ℝ) ^ L := by
      have hmap : (∑ e ∈ es.toFinset, x ^ e) =
          ∑ e ∈ es.toFinset, ((xN ^ e * xD ^ (L - e) : ℕ) : ℝ) / (xD : ℝ) ^ L := by
        apply sum_congr rfl
        intro e he'
        rw [hes_exp] at he'
        have hle := he_le e he'
        dsimp [x]
        rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        have hpow : (xD : ℝ) ^ L = (xD : ℝ) ^ e * (xD : ℝ) ^ (L - e) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        rw [hpow]
        field_simp
      have hnat_sum : ∑ e ∈ es.toFinset, xN ^ e * xD ^ (L - e) =
          (es.map (fun e => xN ^ e * xD ^ (L - e))).sum :=
        List.sum_toFinset (fun e => xN ^ e * xD ^ (L - e)) hes_nd
      rw [← hes_exp, hmap, ← sum_div, ← Nat.cast_sum, hnat_sum]
    rw [hsum_cast]
    dsimp [P]
    rw [div_le_div_iff₀ (pow_pos hxD0 L) hpD0]
    exact_mod_cast (by linarith [hp_nat] :
      (es.map (fun e => xN ^ e * xD ^ (L - e))).sum * pD ≤ pN * xD ^ L)
  have hle_ep : scaleSumK8 j L N eps ≤
      scaleSumK8 j L N (fun d => ((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ)) := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro d hd
    have hmul := mul_le_mul_of_nonneg_left (he d hd)
      (mul_nonneg (Nat.cast_nonneg (N.choose k)) (Nat.cast_nonneg (E8_count j L k d)))
    exact mul_le_mul_of_nonneg_right hmul (countRatioK_nonneg j L d (N - k))
  have hgf_real := mid_gf_scale_bound j L N hj hL x P hx0 hP_ub hP1
    (fun d => ((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ))
    (fun _ _ => by positivity)
  rw [floor_scale_div_eq j L hj hL] at hgf_real
  have hbound_gf :
      (∑ r ∈ range (rmax + 1),
        (1 - P)⁻¹ ^ r * ∑ d ∈ Icc 1 j, x⁻¹ ^ (L + d) *
          (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ)) * countRatioK j L d r) ≤
      ((midGFTermNat j L rmax xN xD pN pD epNum ratTable : ℕ) : ℝ) /
        (((pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ r ∈ range (rmax + 1),
          (1 - P)⁻¹ ^ r * ∑ d ∈ Icc 1 j, x⁻¹ ^ (L + d) *
            (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ)) *
            (((ratTable[r]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / (R : ℝ) := by
        apply sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro d hd
        have hd' := mem_Icc.mp hd
        have hcr := countRatioK_le_nat_div j L d r _ R hL hd'.1 hR (hrat r hr d hd)
        have hmul := mul_le_mul_of_nonneg_left hcr
          (show 0 ≤ x⁻¹ ^ (L + d) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / (epDen : ℝ)) by positivity)
        linarith [show x⁻¹ ^ (L + d) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) * countRatioK j L d r =
          x⁻¹ ^ (L + d) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) * (countRatioK j L d r) by ring,
          show x⁻¹ ^ (L + d) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) *
            ((((ratTable[r]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / R) =
            x⁻¹ ^ (L + d) * (((epNum[d - 1]?.getD 0 : ℕ) : ℝ) / epDen) *
            (((ratTable[r]?.getD [])[d - 1]?.getD 0 : ℕ) : ℝ) / R by ring]
      _ = ((midGFTermNat j L rmax xN xD pN pD epNum ratTable : ℕ) : ℝ) /
            (((pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ) := by
        unfold midGFTermNat
        have hinv1P : (1 - P)⁻¹ = (pD : ℝ) / ((pD : ℝ) - (pN : ℝ)) := by
          dsimp [P]
          field_simp
        have hinvx : x⁻¹ = (xD : ℝ) / (xN : ℝ) := by
          dsimp [x]
          rw [inv_div]
        have hp_ne : (pD : ℝ) - (pN : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (show pD ≠ pN by omega))
        simp only [hinv1P, hinvx]
        push_cast
        rw [Nat.cast_sub hpN.le]
        simp only [mul_sum, sum_div]
        apply sum_congr rfl
        intro r hr
        have hr_le : r ≤ rmax := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hp_pow : ((pD : ℝ) - (pN : ℝ)) ^ rmax =
            ((pD : ℝ) - (pN : ℝ)) ^ r * ((pD : ℝ) - (pN : ℝ)) ^ (rmax - r) := by
          rw [← pow_add, Nat.add_sub_cancel' hr_le]
        apply sum_congr rfl
        intro d hd
        have hd_le : d ≤ j := (mem_Icc.mp hd).2
        have hx_pow : (xN : ℝ) ^ (L + j) = (xN : ℝ) ^ (L + d) * (xN : ℝ) ^ (j - d) := by
          rw [← pow_add, show L + d + (j - d) = L + j by omega]
        rw [div_pow, div_pow, pow_add (xD : ℝ) L d, hp_pow, hx_pow]
        field_simp
  have hnonneg_sum : 0 ≤ scaleSumK8 j L N eps := by
    unfold scaleSumK8
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro d _
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (le_min (epsilon8_nonneg _ _ (div_pos (by exact_mod_cast hj) (by exact_mod_cast hL)))
        (tailEpsilon8_nonneg _ (by positivity))))
      (countRatioK_nonneg j L d (N - k))
  have hmul_le : lamScale j L * scaleSumK8 j L N eps ≤
      ((lamN * midGFTermNat j L rmax xN xD pN pD epNum ratTable : ℕ) : ℝ) /
        ((lamD * (pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ) := by
    calc
      lamScale j L * scaleSumK8 j L N eps ≤
          ((lamN : ℝ) / (lamD : ℝ)) *
            (((midGFTermNat j L rmax xN xD pN pD epNum ratTable : ℕ) : ℝ) /
              (((pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ)) :=
        mul_le_mul hlam_le (hle_ep.trans hgf_real |>.trans hbound_gf) hnonneg_sum (by positivity)
      _ = _ := by push_cast; ring
  have hden_pos : (0 : ℝ) < ((lamD * (pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hlamD (pow_pos (by omega) rmax))
      (pow_pos hxN (L + j))) hepDen) hR
  have hbound :
      ((lamN * midGFTermNat j L rmax xN xD pN pD epNum ratTable : ℕ) : ℝ) /
        ((lamD * (pD - pN) ^ rmax * xN ^ (L + j) * epDen * R : ℕ) : ℝ) ≤ (bN : ℝ) / (bD : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hbD0]
    exact_mod_cast (by linarith [hgf] :
      (lamN * midGFTermNat j L rmax xN xD pN pD epNum ratTable) * bD ≤
        bN * (lamD * (pD - pN) ^ rmax * xN ^ (L + j) * epDen * R))
  exact hmul_le.trans hbound

end Erdos708H883Split
