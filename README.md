# Erdős Problem #708 — Unconditional Proof & Lean 4 Formalization of $g(n) \le 9n$ for All $n \ge 1$

An unconditional proof, Lean 4 kernel-verified formalization (`leanprover/lean4:v4.34.0-rc1`), and standalone exact-rational certification establishing:

$$g(n) \le 9n \qquad (\forall\, n \ge 1),$$

together with the asymptotic bound

$$g(n) \le \frac{56501}{6400}\, n + O\!\left(\frac{n^{5/8}}{\ln n}\right) = (8.82828125 + o(1))\, n,$$

and, via the simpler 4-mantissa (29-scale) certificate,

$$g(n) \le 10n \qquad (\forall\, n \ge 1).$$

These results improve the prior `12n` (Lean-verified) and `11n` (refereed) upper bounds in [`chy4pro/erdos-708-explicit-upper-bounds`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) and structurally break the `(c + 2)n >= 4n` hinge barrier down to `(2 + o(1))n`.

> **Verification Scope.** Both main theorems (`Erdos708H97.g_le_10` and `Erdos708H883Split.g_le_9`) are **kernel-verified in Lean 4** inside [`lean/`](lean/) with **0 `sorry`**, **0 `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]` frozen via `#guard_msgs`, and `leanchecker` PASS (`Erdos708.FinalCheck9`). The tighter asymptotic Python exact-rational check at `c = 56501/6400` (`scripts/certify_9n_exact.py`) complements the Lean 4 `c9 = 57389/6400` (`T = 547/100`) formalization. Attribution to [`chy4pro/erdos-708-explicit-upper-bounds`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) is documented in [lean/ATTRIBUTION.md](lean/ATTRIBUTION.md).

## Frontier Comparison

| Result | Linear Bound ($\forall n \ge 1$) | Certificate Architecture | Rounding / Window Overhead | Hinge Route Limit | Verification |
| :--- | :---: | :--- | :---: | :---: | :--- |
| [`chy4pro`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) (Sec. 14) | $g(n) \le 12n$ | 4-mantissa, 29 scales (`c = 97/10`) | $+2n$ | $\ge 4n$ | Lean 4 kernel-verified |
| [`chy4pro`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) (Sec. 18) | $g(n) \le 11n$ | 8-mantissa, 57 scales (`c = 56501/6400`) | $+2n$ | $\ge 4n$ | Refereed (paper + Python) |
| **This Repo (29-Scale Split)** | **$g(n) \le 10n$** | **4-mantissa Split (`c = 97/10`)** | **$+\pi(\sqrt{m}) < 0.0076n$** | **$(2 + o(1))n$** | **Lean 4 kernel + `leanchecker`** |
| **This Repo (8-Mantissa Split)** | **$g(n) \le 9n$** | **8-mantissa Split (`c9 = 57389/6400`, 49 scales + tail; `56501/6400` in Python)** | **$+\pi(\sqrt{m}) < 0.0282n$** | **$(2 + o(1))n$** | **Lean 4 kernel + `leanchecker` (`57389/6400`); exact Python (`56501/6400`)** |

## Summary of Ideas ([PROOF.md](PROOF.md))

1. **Large-Prime Split Reduction (Theorem 1):** Partition $A = A_{\text{big}} \sqcup A_{\text{small}}$ at $\sqrt{m}$. Primes $q > \sqrt{m}$ divide at most one prime-power factor of each $a \in A$ and satisfy $R_q \le \lfloor m/q \rfloor$, so covering all $q > \sqrt{m}$ takes $\le n_1 = |A_{\text{big}}|$ slots in $I$. Running the box-constrained covering LP over $\mathcal{P}_{\le \sqrt{m}}$ alone leaves at most $\pi(\sqrt{m})$ fractional entries and replaces the hinge on $A_1 = \{k \le m : P^+(k) > \sqrt{m}\}$ with $(S(k) - (c - 1))^+$.
2. **Half-Budget Rounding Loss $D_1 \le D_0 - 1$ (Theorem 3):** On $A_1$, the small-prime log-budget is $< 1/2$, reducing the rounding loss strictly by more than $1$:
   - 4-mantissa: $D_1 = \frac{47}{32} \le D_0 - 1 = \frac{31}{16}$.
   - 8-mantissa: $D_1 = \frac{1721}{1280} \le D_0 - 1 = \frac{2321}{1280}$.
3. **Unconditional Primorial-Omega + $k$-Split Closure (Theorem 2):** Combining $m < Q_C$ ($\omega(a) \le C - 1$) with $m^{C - 1} \ge (Cn)^{C + 1}$ ($k$-split) leaves only $n \ge n_{\min}$ ($n_{\min} = 530{,}330$ for $C = 9$; $n_{\min} = 10{,}643{,}554$ for $C = 10$), where the trivial bound $\pi(\sqrt{m}) \le \sqrt{m}$ is already $\le 0.0282n$ ($C=9$) and $\le 0.0076n$ ($C=10$).

## Reproduce Exact Rational Verification

Requires Python 3 (standard library only):

```bash
python scripts/certify_9n_exact.py
```

Expected verified output (exact `int` / `Fraction` assertions):

- Check 1 ($C = 9$, $Q_9 = 223{,}092{,}870$, $n_{\min} = 530{,}330$): `max sqrt(m)/n <= 0.028164 < delta = 0.171719` (`c = 56501/6400`), exact pass.
- Check 1 ($C = 10$, $Q_{10} = 6{,}469{,}693{,}230$, $n_{\min} = 10{,}643{,}554$): `max sqrt(m)/n <= 0.007557 < delta = 0.300000` (`c = 97/10`), exact pass.
- Check 2 (8-mantissa split certificate at $T = 401/75$, $c = 56501/6400$):
  - Carrier modulus DP $\max \le 480/720 = 2/3$
  - Knapsacks $D_0 = 3601/1280$, $D_1 = 1721/1280 \le D_0 - 1 = 2321/1280$
  - Dense branch `1.00093629 > 1` at $c - 1 \ge 7$
  - All-sublevel Joint Top-Band $[1/2, 1]$ (`167,950` profiles, $N \le 11$, exact analytic cutoff $N \ge 12$): `0.59823758` (worst `[1, 1, 1, 1]`)
  - Bands $L = 32..1024$: `0.39191993`; Tail $L \ge 2048$: `0.00080170`
  - **`TOTAL = 0.99095923 < 1`** (exact pass)
- Check 3 (4-mantissa 29-scale `g(n) <= 10n`): $D_0 = 47/16$, $D_1 = 47/32 \le 31/16$, dense branch `1.00093629 > 1`, exact pass.

## Reproduce Lean 4 Verification

Requires Lean 4 (`leanprover/lean4:v4.34.0-rc1` in [lean/lean-toolchain](lean/lean-toolchain)) and Lake:

```bash
cd lean
lake build Erdos708.FinalCheck9
lake env lean Erdos708/FinalCheck9.lean
lake env leanchecker Erdos708.FinalCheck9
```

Key Lean 4 modules:
- Reference problem statement: [`lean/Erdos708/Statement.lean`](lean/Erdos708/Statement.lean)
- Large-prime Split Reduction & primorial closure: [`lean/Erdos708/Split/KsplitGeneral.lean`](lean/Erdos708/Split/KsplitGeneral.lean), [`lean/Erdos708/Split/LargePrimeSplit.lean`](lean/Erdos708/Split/LargePrimeSplit.lean), [`lean/Erdos708/Split/PrimorialClosure.lean`](lean/Erdos708/Split/PrimorialClosure.lean)
- 4-mantissa Split-Hinge (`g(n) ≤ 10n`): [`lean/Erdos708/H97/SplitHinge97.lean`](lean/Erdos708/H97/SplitHinge97.lean), [`lean/Erdos708/FinalCheck10.lean`](lean/Erdos708/FinalCheck10.lean)
- 8-mantissa Split-Hinge (`g(n) ≤ 9n` at `c9 = 57389/6400`, `T = 547/100`): [`lean/Erdos708/H883/HalfKnapsack.lean`](lean/Erdos708/H883/HalfKnapsack.lean), `lean/Erdos708/H883/Split/{Defs,Levels,Retention,CarrierBudget,Rounding,Carriers,WindowBound,Pointwise,MidGF,TailSum,NumericDefs,NumericL8,NumericL16,NumericL32,NumericL64,NumericL128,MidGFData,SplitHinge9}.lean`, generated by [scripts/gen_h883_lean.py](scripts/gen_h883_lean.py)
- Permanent axiom checks (`[propext, Classical.choice, Quot.sound]`): [`lean/Erdos708/FinalCheck9.lean`](lean/Erdos708/FinalCheck9.lean)

## Related Repositories

- Exact values $g(1..6) = (1, 2, 4, 5, 6, 8)$ in Lean 4: [`nil-commits/erdos708-g6-lean4`](https://github.com/nil-commits/erdos708-g6-lean4)
- Prior `12n` (Lean 4) and `11n` (refereed) upper bounds: [`chy4pro/erdos-708-explicit-upper-bounds`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds)
- Combinatorial & number-theoretic Lean 4 infrastructure: [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier)
