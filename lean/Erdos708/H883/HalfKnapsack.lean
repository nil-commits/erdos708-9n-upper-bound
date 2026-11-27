import Erdos708.H883.Knapsack

/-!
Half-budget rounding knapsack (`D₁ = 1721/1280 ≤ D₀ - 1 = 2321/1280`) for Large-Prime Split `H883`.
-/

namespace Erdos708H883.HalfKnapsack

open Erdos708H883.Knapsack

set_option maxRecDepth 100000

/-- Half-budget rounding certificate (`w ≤ 359`), prefix of `rndCert`. -/
def rndCertHalf : List ℕ := rndCert.take 360

/-- `rowOKHalf w₀ g`: `1440 g[i] + 243 (360 - (w₀ + i)) ≤ 123912` at every index `i` of `g`. -/
def rowOKHalf : ℕ → List ℕ → Bool
  | w, a :: t => decide (1440 * a + 243 * (360 - w) ≤ 123912) && rowOKHalf (w + 1) t
  | _, [] => true

theorem rowOKHalf_spec : ∀ {g : List ℕ} {w₀ : ℕ}, rowOKHalf w₀ g = true →
    ∀ i, i < g.length → 1440 * g.getD i 0 + 243 * (360 - (w₀ + i)) ≤ 123912
  | [], _, _, i, hi => by simp at hi
  | a :: t, w₀, h, i, hi => by
      simp only [rowOKHalf, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
          have h2 := rowOKHalf_spec h.2 i (by simpa using hi)
          rw [show w₀ + (i + 1) = w₀ + 1 + i by omega]
          simpa using h2

theorem rndCertHalf_ok : certOK levels E succ rndCertHalf = true ∧ rndCertHalf.length = 360 ∧
    rowOKHalf 0 rndCertHalf = true := by
  decide +kernel

/-- Half-budget rounding knapsack (`∑ E ≤ 359`):
`1440 ∑ succ + 243 (360 - w) ≤ 123912`, i.e. rounding loss `D₁ = 123912 / 92160 = 1721 / 1280`. -/
theorem rounding_knapsack_half (l : List ℕ) (hl : ∀ u ∈ l, u ∈ levels) (hs : (l.map E).sum ≤ 359) :
    1440 * (l.map succ).sum + 243 * (360 - (l.map E).sum) ≤ 123912 := by
  obtain ⟨hc, hlen, hrow⟩ := rndCertHalf_ok
  have hR := knapsack_le hc l hl _ (by omega) le_rfl
  have hw := rowOKHalf_spec hrow (l.map E).sum (by omega)
  rw [Nat.zero_add] at hw
  have := Nat.mul_le_mul_left 1440 hR
  omega

theorem rounding_half_eq : ((123912 : ℚ) / 92160) = 1721 / 1280 := by norm_num

theorem half_budget_margin : ((1721 : ℚ) / 1280) ≤ (3601 / 1280) - 1 := by norm_num

end Erdos708H883.HalfKnapsack
