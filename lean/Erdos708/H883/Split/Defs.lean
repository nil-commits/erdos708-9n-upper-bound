import Erdos708.H17.Defs
import Erdos708.H883.Knapsack
import Erdos708.H883.HalfKnapsack
import Erdos708.H97.Defs
import Erdos708.Split.PrimorialClosure

open Finset BigOperators
open scoped NNReal

namespace Erdos708H883Split
noncomputable section
attribute [local instance] Classical.propDecidable

export Erdos708H17 (AtomSystem S mean restrict small S_0 H Hstar hingeSum component esymm)

def Q : ℕ := 2 ^ 16
def rho : ℝ := 9 / 8
def D0 : ℝ := 3601 / 1280
def D1 : ℝ := 1721 / 1280
def T : ℝ := 547 / 100
def c9 : ℝ := 57389 / 6400
def a0 : ℝ := 407 / 10000

/-- Eight-mantissa descending levels: `1`, then `j / 2^h` (`8 ≤ j ≤ 15`, `h ≥ 4`). -/
def level8 (i : ℕ) : ℝ≥0 :=
  if i = 0 then 1 else ((15 - (i - 1) % 8 : ℕ) : ℝ≥0) / 2 ^ ((i - 1) / 8 + 4)

def scaleJ8 (i : ℕ) : ℕ := if i = 0 then 8 else 15 - (i - 1) % 8
def scaleL8 (i : ℕ) : ℕ := if i = 0 then 8 else 2 ^ ((i - 1) / 8 + 4)

/-- Integer numerator in `1/64` units for the 24 large levels `i < 24` (`level8 i > 1/8`). -/
def levelV (i : ℕ) : ℕ :=
  if i = 0 then 64
  else if i ≤ 8 then 4 * (16 - i)
  else if i ≤ 16 then 2 * (24 - i)
  else 32 - i

/-- Exact 8-mantissa retention exponent: `E_v / 720` for `t > 1/8` (`i < 24`), `16 t / 27` for `t ≤ 1/8`. -/
def eta8 (i : ℕ) : ℝ :=
  if i < 24 then (Erdos708H883.Knapsack.E (levelV i) : ℝ) / 720
  else 16 * (level8 i : ℝ) / 27

/-- Exact `40 * K_θ` table for each dyadic scale `(j, L)`. -/
def K40 (j L : ℕ) : ℕ :=
  if L = 8 then 200
  else if L = 16 then
    match j with
    | 8 => 125 | 9 => 113 | 10 => 125 | 11 => 138 | 12 => 150 | 13 => 162 | 14 => 175 | _ => 187
  else if L = 32 then
    match j with
    | 8 => 61 | 9 => 72 | 10 => 78 | 11 => 73 | 12 => 79 | 13 => 87 | 14 => 97 | _ => 91
  else if L = 64 then
    match j with
    | 8 => 50 | 9 => 54 | 10 => 57 | 11 => 58 | 12 => 60 | 13 => 58 | 14 => 57 | _ => 66
  else if L = 128 then
    match j with
    | 8 => 45 | 9 => 46 | 10 => 47 | 11 => 48 | 12 => 47 | 13 => 50 | 14 => 48 | _ => 49
  else if L = 256 then
    match j with
    | 8 => 43 | 9 => 43 | 10 => 43 | 11 => 43 | 12 => 44 | 13 => 44 | 14 => 44 | _ => 45
  else if L = 512 then
    match j with
    | 8 => 41 | 9 => 41 | 10 => 42 | 11 => 42 | 12 => 42 | 13 => 42 | 14 => 42 | _ => 42
  else 41

def KScale (j L : ℕ) : ℝ := (K40 j L : ℝ) / 40

def lamScale (j L : ℕ) : ℝ :=
  rho * KScale j L / (KScale j L - Hstar - (1 / 3 : ℝ) * ((j : ℝ) / L))

namespace Rounded8

def primes (A : AtomSystem) : Finset ℕ := A.atoms.image Prod.fst

def cumulative (A : AtomSystem) (p j : ℕ) : ℝ :=
  ∑ a ∈ A.atoms.filter (fun a => a.1 = p ∧ a.2 ≤ j), A.weight a

def roundIndex (u : ℝ) : ℕ :=
  if h : ∃ i : ℕ, (level8 i : ℝ) ≤ u then Nat.find h else 0

def levelHeight (A : AtomSystem) (a : ℕ × ℕ) : ℕ :=
  roundIndex (cumulative A a.1 a.2)

def levelValue (A : AtomSystem) (a : ℕ × ℕ) : ℝ≥0 :=
  level8 (levelHeight A a)

def modulus (a : ℕ × ℕ) : ℕ := a.1 ^ a.2

def roundedLevels (A : AtomSystem) : Finset (ℕ × ℕ) := by
  classical
  exact A.atoms.filter (fun a => 0 < cumulative A a.1 a.2 ∧
    ∀ b ∈ A.atoms, b.1 = a.1 → 0 < cumulative A b.1 b.2 →
      levelHeight A b = levelHeight A a → a.2 ≤ b.2)

def retained (A : AtomSystem) (m : ℕ) : Finset (ℕ × ℕ) :=
  (roundedLevels A).filter (fun a => (modulus a : ℝ) ≤ (m : ℝ) ^ eta8 (levelHeight A a))

def bpNN (A : AtomSystem) (m p n : ℕ) : ℝ≥0 :=
  ((retained A m).filter (fun a => a.1 = p ∧ modulus a ∣ n)).sup (levelValue A)

def bp (A : AtomSystem) (m p n : ℕ) : ℝ := bpNN A m p n

def B (A : AtomSystem) (m n : ℕ) : ℝ := ∑ p ∈ primes A, bp A m p n

def previousValue (A : AtomSystem) (m : ℕ) (a : ℕ × ℕ) : ℝ≥0 :=
  ((retained A m).filter (fun b => b.1 = a.1 ∧ b.2 < a.2)).sup (levelValue A)

def increment (A : AtomSystem) (m : ℕ) (a : ℕ × ℕ) : ℝ :=
  (levelValue A a : ℝ) - previousValue A m a

def HB (A : AtomSystem) (m : ℕ) : ℝ :=
  ∑ a ∈ retained A m, increment A m a / (modulus a : ℝ)

def orderKey (A : AtomSystem) (a : ℕ × ℕ) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (levelHeight A a, toLex a)

def orderedLevels (A : AtomSystem) (s : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((s.image (orderKey A)).sort).map (fun k => ofLex (ofLex k).2)

def effective (A : AtomSystem) (m n : ℕ) : Finset (ℕ × ℕ) :=
  (retained A m).filter (fun a => modulus a ∣ n ∧
    ∀ b ∈ retained A m, b.1 = a.1 → modulus b ∣ n → b.2 ≤ a.2)

def effectiveList (A : AtomSystem) (m n : ℕ) : List (ℕ × ℕ) :=
  orderedLevels A (effective A m n)

def prefixLevels (A : AtomSystem) (m k i : ℕ) : List (ℕ × ℕ) :=
  (effectiveList A m k).take i

def prefixProd (A : AtomSystem) (m k i : ℕ) : ℕ :=
  ((prefixLevels A m k i).map modulus).prod

def partialMass (A : AtomSystem) (m k i : ℕ) : ℝ :=
  ((prefixLevels A m k i).map (fun a => (levelValue A a : ℝ))).sum

end Rounded8

def bp8 (A : AtomSystem) (m p n : ℕ) : ℝ := Rounded8.bp (small A m) m p n
def B8 (A : AtomSystem) (m n : ℕ) : ℝ := Rounded8.B (small A m) m n
def HB8 (A : AtomSystem) (m : ℕ) : ℝ := Rounded8.HB (small A m) m
def LB8 (A : AtomSystem) (m : ℕ) : ℝ := hingeSum (B8 A m) T 0 m
def RB8 (A : AtomSystem) (m x : ℕ) : ℝ := hingeSum (B8 A m) 1 x m
def carrierLength8 (A : AtomSystem) (m k : ℕ) : ℕ :=
  if h : ∃ i, 1 < Rounded8.partialMass (small A m) m k i then Nat.find h else 0
def carrierAt8 (A : AtomSystem) (m k : ℕ) : ℕ :=
  Rounded8.prefixProd (small A m) m k (carrierLength8 A m k)
def hot8 (A : AtomSystem) (m : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 m).filter (fun k => T < B8 A m k)
def carriers8 (A : AtomSystem) (m : ℕ) : Finset ℕ := (hot8 A m).image (carrierAt8 A m)
def lastLevel8 (A : AtomSystem) (m P : ℕ) : ℕ × ℕ :=
  (Rounded8.effectiveList (small A m) m P).getLast?.getD (0, 0)
def carrierHeight8 (A : AtomSystem) (m P : ℕ) : ℕ :=
  Rounded8.levelHeight (small A m) (lastLevel8 A m P)
def theta8 (A : AtomSystem) (m P : ℕ) : ℝ := Rounded8.levelValue (small A m) (lastLevel8 A m P)
def mu8 (A : AtomSystem) (m P : ℕ) : ℝ := B8 A m P
def nu (m P : ℕ) : ℕ := m / P
def M8 (A : AtomSystem) (m P : ℕ) : ℝ :=
  ∑ k ∈ (hot8 A m).filter (fun k => carrierAt8 A m k = P), (B8 A m k - T)
def coeff8 (A : AtomSystem) (m P : ℕ) : ℝ := M8 A m P / (nu m P : ℝ)
def U8 (A : AtomSystem) (m P n : ℕ) : ℝ :=
  ∑ p ∈ (Rounded8.primes (small A m)).filter (fun p => ¬ p ∣ P), min (bp8 A m p n) (theta8 A m P)
def delta8 (A : AtomSystem) (m : ℕ) (θ : ℝ) (a : ℕ × ℕ) : ℝ :=
  min (Rounded8.levelValue (small A m) a : ℝ) θ -
    min (Rounded8.previousValue (small A m) m a : ℝ) θ
def F8 (A : AtomSystem) (m n : ℕ) : ℝ :=
  ∑ P ∈ carriers8 A m,
    if P ∣ n then
      let h := carrierHeight8 A m P
      let j := scaleJ8 h
      let L := scaleL8 h
      lamScale j L * coeff8 A m P * (1 - U8 A m P n / KScale j L)
    else 0
def R (A : AtomSystem) (x m : ℕ) : ℝ := hingeSum (S A) 1 x m

def momentBound8 (θ s : ℝ) (r : ℕ) : ℝ :=
  θ * Erdos708H97.hingeMajorant ((T - s) / θ) r * (Hstar / θ) ^ r / (Nat.factorial r : ℝ)
def momentRange8 (θ s : ℝ) : Finset ℕ := Icc 2 (⌊(T - s) / θ⌋₊ + 1)
def epsilon8 (θ s : ℝ) : ℝ :=
  if h : (momentRange8 θ s).Nonempty then (momentRange8 θ s).inf' h (momentBound8 θ s) else 0

def scaleIndex8 (j L : ℕ) : ℕ :=
  if L = 8 then 0 else (Nat.log2 L - 4) * 8 + (15 - j) + 1

def exponents8 (j L : ℕ) : Finset ℕ :=
  (Icc j L).filter (fun e =>
    ∃ a ∈ Icc 8 15, ∃ r ∈ range (L + 1), e = a * 2 ^ r)

def tailX8 (j : ℕ) : ℝ := match j with
  | 8 => 377 / 500
  | 9 => 387 / 500
  | 10 => 99 / 125
  | 11 => 101 / 125
  | 12 => 411 / 500
  | 13 => 209 / 250
  | 14 => 106 / 125
  | _ => 429 / 500

def tailP8 (j : ℕ) : ℝ := match j with
  | 8 => 811 / 2000
  | 9 => 4089 / 10000
  | 10 => 2077 / 5000
  | 11 => 4211 / 10000
  | 12 => 2111 / 5000
  | 13 => 1079 / 2500
  | 14 => 4307 / 10000
  | _ => 831 / 2000

def tailSig8 (j : ℕ) : ℝ := match j with
  | 8 => 83 / 125
  | 9 => 7 / 10
  | 10 => 727 / 1000
  | 11 => 93 / 125
  | 12 => 751 / 1000
  | 13 => 373 / 500
  | 14 => 73 / 100
  | _ => 351 / 500

end
end Erdos708H883Split
