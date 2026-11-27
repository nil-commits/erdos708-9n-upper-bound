# Complete Proof of $g(n) \le 9n$ for All $n \ge 1$ (Erdős Problem #708)

> **Main Result.** For every positive integer $n \ge 1$, every set $A \subset \mathbb{Z}_{>1}$ of cardinality $n$, and every window $I = \{x+1, \dots, x+\max A\}$ of length $m = \max A$,
> $$g(n) \le 9n \qquad (\forall n \ge 1), \qquad\text{and asymptotically}\qquad g(n) \le \frac{56501}{6400}\, n + O\!\left(\frac{n^{5/8}}{\ln n}\right) = (8.82828125 + o(1))\, n.$$
> Via the simpler 4-mantissa (29-scale) certificate, we likewise obtain **$g(n) \le 10n$ for all $n \ge 1$** (`c = 97/10 = 9.7`), improving the formal `12n` bound without increasing the scale count.

Every inequality below is verified in exact rational arithmetic (`int` / `fractions.Fraction`) by [scripts/certify_9n_exact.py](scripts/certify_9n_exact.py) (zero third-party dependencies, exit `0`).

---

## 1. Frontier Comparison

| Result | Linear Bound ($\forall n \ge 1$) | Hinge / Certificate Architecture | Residual Window/Rounding Loss | Structural Hinge Barrier | Verification Status |
| :--- | :---: | :--- | :---: | :---: | :--- |
| Prior Formal Record ([`chy4pro` Sec. 14](https://github.com/chy4pro/erdos-708-explicit-upper-bounds)) | $g(n) \le 12n$ | 4-mantissa, 29 scales (`c = 97/10 = 9.7`) | $+2n$ (`thm:chain19` vertex rounding) | $\ge 4n$ (`(c+2)n`, barrier $c \ge 2$) | Lean 4 kernel-verified |
| Prior Refereed Record ([`chy4pro` Sec. 18](https://github.com/chy4pro/erdos-708-explicit-upper-bounds)) | $g(n) \le 11n$ | 8-mantissa, 57 scales (`c = 56501/6400`) | $+2n$ (`thm:chain19` vertex rounding) | $\ge 4n$ (`(c+2)n`, barrier $c \ge 2$) | Refereed (paper + Python) |
| **This Work (29-Scale Split)** | **$g(n) \le 10n$** | **4-mantissa Split (`c = 97/10`, $D_1 \le D_0 - 1$)** | **$+\pi(\sqrt{m}) \le \sqrt{m} < 0.0076n$** | **$(2 + o(1))n$** | **Exact rational script** |
| **This Work (57-Scale Split)** | **$g(n) \le 9n$** | **8-mantissa Split (`c = 56501/6400`, $D_1 \le D_0 - 1$)** | **$+\pi(\sqrt{m}) \le \sqrt{m} < 0.0282n$** | **$(2 + o(1))n$** | **Exact rational script** |

Why the prior `+2n` bottleneck blocked progress:
1. Prior reduction (`thm:chain19`) took a basic feasible solution of the full covering LP over all primes $p \le m$, bounding fractional LP variables by the number of primes $p \le m$ present in $\prod A$ (at most $\pi(\sqrt{m}) + n \le (1 + o(1))n$) **plus** an extra $+n$ from splitting/chain arguments, forcing $g(n) \le \lceil cn \rceil + 2n$ and trapping any threshold-$c$ hinge route above $(2 + 2)n = 4n$.
2. Here we remove **all $+2n$ overhead** via **Theorem 1 (Large-Prime Split Reduction)**, **Theorem 2 (Primorial-Omega + $k$-Split Window Closure)**, and **Theorem 3 (Half-Budget Rounding Loss $D_1 \le D_0 - 1$)**. Because primes $q > \sqrt{m}$ divide at most one factor per $a \in A$ to power $1$, covering them greedily up front takes at most $n_1 \le n$ elements, while lowering the small-prime hinge threshold on $A_1 = \{k \le m : P^+(k) > \sqrt{m}\}$ from $c$ to $c - 1$ matches the **halved prime-mass budget** ($\sum_{p \le \sqrt{m}} \alpha_p < 1/2$), saving $> 1.46$ units of rounding loss ($D_1 = 1721/1280 \le D_0 - 1 = 2321/1280$).

---

## 2. Theorem 1: Large-Prime Split Reduction

Let $m = \max A$, $|A| = n$, $A \subset [1, m]$, and let $I = \{x+1, \dots, x+m\}$ be any interval of $m$ consecutive integers. Write $\mathcal{P}_\le = \{p \le \sqrt{m} : p\text{ prime}\}$, so $|\mathcal{P}_\le| = \pi(\sqrt{m})$.

Define the **Split Hinge Inequality** $(H^{\text{split}, S}_{c, c-1})$ on prime systems supported on $\mathcal{P}_\le$ as:
$$\sum_{k \in A_1} \bigl(S(k) - (c - 1)\bigr)^+ + \sum_{k \in A_2} \bigl(S(k) - c\bigr)^+ \le \sum_{b \in I} \bigl(S(b) - 1\bigr)^+,$$
where $A_1 = \{k \in [1, m] : P^+(k) > \sqrt{m}\}$ and $A_2 = \{k \in [1, m] : P^+(k) \le \sqrt{m}\}$, and $S(n) = \sum_{p \in \mathcal{P}_\le} \sum_{j \ge 1} \alpha_{p, j} [p^j \mid n]$ with $\alpha_{p, j} \ge 0$ and $\sum_j \alpha_{p, j} \le 1$.

> **Note.** Even though Chen's barrier family ($m = 404471$, $21$ primes in $[503, 641]$) forces $c \ge 2$ on $A_2$, $(H^{\text{split}, S}_{c, c-1})$ at $c = 2$ replaces $c - 1$ by $1$ on $A_1$; testing $P = [503, 661]$ on $m = 404471$ falsifies threshold $1$ on $A_1$ (`LHS_1 = 110 > RHS = 25`), whereas at any $c \ge 8$ (including $97/10$ and $56501/6400$), $c - 1 \ge 7$ holds globally via Theorem 3.

**Theorem 1.** *If $(H^{\text{split}, S}_{c, c-1})$ holds for all atom systems $S$ supported on $\mathcal{P}_\le$, then*
$$g(A, x) \le c n + \pi(\sqrt{m}).$$

**Proof.** Partition $A = A_{\text{big}} \sqcup A_{\text{small}}$, where $A_{\text{big}} = A \cap A_1$ ($|A_{\text{big}}| = n_1$) and $A_{\text{small}} = A \cap A_2$ ($|A_{\text{small}}| = n_0$, $n_0 + n_1 = n$).

1. **Covering primes $q > \sqrt{m}$ in $\le n_1$ slots.** Every $a \in A_{\text{big}}$ satisfies $a \le m$, so $a$ has a unique prime factor $q_a > \sqrt{m}$, with $v_{q_a}(a) = 1$ (since $q_a^2 > m \ge a$). For each prime $q > \sqrt{m}$, let $R_q = v_q(\prod_{a \in A} a) = \#\{a \in A_{\text{big}} : q \mid a\}$. Since those $R_q$ distinct multiples of $q$ all lie in $[1, m]$, we have $R_q \cdot q \le m$, hence $R_q \le \lfloor m/q \rfloor$. Every window $I$ of length $m$ contains at least $\lfloor m/q \rfloor \ge R_q$ distinct multiples of $q$. Choosing $R_q$ distinct multiples of $q$ in $I$ for each $q > \sqrt{m}$ and taking their union $B_{\text{big}} \subset I$ satisfies
   $$|B_{\text{big}}| \le \sum_{q > \sqrt{m}} R_q = |A_{\text{big}}| = n_1, \qquad\text{and}\qquad \prod_{q > \sqrt{m}} q^{R_q} \;\Big|\; \prod_{b \in B_{\text{big}}} b.$$

2. **Box-constrained covering LP on $\mathcal{P}_\le$ alone.** Put $e_p = \sum_{a \in A} v_p(a)$ for $p \in \mathcal{P}_\le$, and consider the LP over $I$ restricted to primes in $\mathcal{P}_\le$:
   $$\tau^*_\le := \min \left\{ \sum_{b \in I} y_b \;\Bigg|\; 0 \le y_b \le 1,\;\; \sum_{b \in I} v_p(b)\, y_b \ge e_p \;\; (\forall p \in \mathcal{P}_\le) \right\}.$$
   Let $y^*$ be an optimal extreme-point (vertex) solution of this LP. Since there are at most $|\mathcal{P}_\le| = \pi(\sqrt{m})$ constraints other than the box bounds $0 \le y_b \le 1$, at most $\pi(\sqrt{m})$ coordinates of $y^*$ lie strictly in $(0, 1)$. Defining $B_{\text{small}} = \{b \in I : y^*_b > 0\}$ gives a cover of $\prod_{p \in \mathcal{P}_\le} p^{e_p}$ with
   $$|B_{\text{small}}| \le \sum_{b \in I} y^*_b + \pi(\sqrt{m}) = \tau^*_\le + \pi(\sqrt{m}).$$

3. **LP duality and $z_p \le 1$ cap.** Eliminating the dual variables for $y_b \le 1$ yields
   $$\tau^*_\le = \max_{z \in \mathbb{R}_{\ge 0}^{\mathcal{P}_\le}} \left( \sum_{p \in \mathcal{P}_\le} e_p z_p - \sum_{b \in I} \bigl(w_z(b) - 1\bigr)^+ \right), \qquad w_z(n) := \sum_{p \in \mathcal{P}_\le} z_p v_p(n).$$
   If $z_p > 1$ for some $p \in \mathcal{P}_\le$, then every $b \in I$ with $v_p(b) \ge 1$ automatically satisfies $w_z(b) \ge z_p v_p(b) > 1$, so lowering $z_p$ to $1$ reduces $\sum_{b \in I}(w_z(b) - 1)^+$ by $(z_p - 1)\sum_{b \in I} v_p(b) \ge (z_p - 1)e_p$ and cannot decrease the objective. Hence an optimal dual vector exists with $z \in [0, 1]^{\mathcal{P}_\le}$.

4. **Atom-excess peeling ($w_z = S + E$).** For this $z \in [0, 1]^{\mathcal{P}_\le}$, decompose $w_z(n) = S(n) + E(n)$, where
   $$S(n) = \sum_{p \in \mathcal{P}_\le} \min\bigl(z_p v_p(n), 1\bigr), \qquad E(n) = \sum_{p \in \mathcal{P}_\le} \bigl(z_p v_p(n) - 1\bigr)^+.$$
   Clearly $S$ is an atom system supported on $\mathcal{P}_\le$. Moreover:
   - Whenever $E(b) > 0$, some $p \in \mathcal{P}_\le$ has $z_p v_p(b) > 1$, forcing $S(b) \ge 1$. Hence for every $b \in I$,
     $$\bigl(w_z(b) - 1\bigr)^+ = \bigl(S(b) - 1\bigr)^+ + E(b).$$
   - Expressing $E(n) = \sum_{p \in \mathcal{P}_\le} \sum_{j \ge 1} \beta_{p, j} [p^j \mid n]$ with $\beta_{p, j} = \max(0, \min(z_p, z_p j - 1)) \ge 0$, every atom satisfies $\#\{k \le m : p^j \mid k\} = \lfloor m/p^j \rfloor \le \#\{b \in I : p^j \mid b\}$, so
     $$\sum_{a \in A} E(a) \le \sum_{k=1}^m E(k) \le \sum_{b \in I} E(b).$$

5. **Combining the split hinge.** On $A_{\text{big}} \subset A_1$ use $S(a) \le (c - 1) + (S(a) - (c - 1))^+$; on $A_{\text{small}} \subset A_2$ use $S(a) \le c + (S(a) - c)^+$. Cancelling $E$ and applying $(H^{\text{split}, S}_{c, c-1})$ gives
   $$\tau^*_\le \le (c - 1) n_1 + c n_0 + \left(\sum_{k \in A_1} \bigl(S(k) - (c - 1)\bigr)^+ + \sum_{k \in A_2} \bigl(S(k) - c\bigr)^+ - \sum_{b \in I} \bigl(S(b) - 1\bigr)^+\right) \le (c - 1) n_1 + c n_0.$$
   Taking $B = B_{\text{big}} \cup B_{\text{small}}$ covers all prime powers of $\prod_{a \in A} a$ with cardinality
   $$g(A, x) \le |B_{\text{big}}| + |B_{\text{small}}| \le n_1 + (c - 1)n_1 + c n_0 + \pi(\sqrt{m}) = c n + \pi(\sqrt{m}). \qquad \square$$

---

## 3. Theorem 2: Unconditional Closure for All $n \ge 1$ ($C = 9, 10$)

Let $C \in \{9, 10\}$ and let $Q_C = \prod_{i=1}^C p_i$ be the $C$-th primorial:
- $Q_9 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 = 223{,}092{,}870$,
- $Q_{10} = Q_9 \cdot 29 = 6{,}469{,}693{,}230$.

**Theorem 2.** *Let $C \in \{9, 10\}$. If $(H^{\text{split}, S}_{c, c-1})$ holds with threshold $c \le 8.97$ (for $C = 9$) or $c \le 9.99$ (for $C = 10$), then $g(n) \le C n$ for **all** $n \ge 1$.*

**Proof.** Fix $n \ge 1$, $A \subset [1, m]$ with $|A| = n$, and a window $I$ of length $m = \max A$.
1. **Small-$m$ closure ($m < Q_C$).** Every $a \in A$ satisfies $a \le m < Q_C$, hence has $\omega(a) \le C - 1$ distinct prime factors. Because every prime power $p^{v_p(a)} \le a \le m = |I|$ has at least one multiple in $I$, covering each $a \in A$ independently requires at most $\sum_{a \in A} \omega(a) \le (C - 1)n < Cn$ elements of $I$.
2. **Large-$m$ closure ($m^{C - 1} \ge (C n)^{C + 1}$).** By the $k$-split theorem (with $k = C$, [`chy4pro`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) v2: $m^{k-1} \ge (kn)^{k+1} \implies g(A, x) \le k n$), we immediately have $g(A, x) \le C n$.
3. **Intermediate window ($Q_C \le m < (Cn)^{(C+1)/(C-1)}$).** Compatibility requires $(Cn)^{C+1} > Q_C^{C-1}$. By exact integer bisection verified in Check 1 of [scripts/certify_9n_exact.py](scripts/certify_9n_exact.py):
   - For $C = 9$: $n_{\min} = 530{,}330$ (`(9 * 530329)^10 <= Q_9^8 < (9 * 530330)^10`).
   - For $C = 10$: $n_{\min} = 10{,}643{,}554$ (`(10 * 10643553)^11 <= Q_{10}^9 < (10 * 10643554)^11`).
   For all $n \ge n_{\min}$, Theorem 1 together with $\pi(\sqrt{m}) \le \sqrt{m}$ yields
   $$g(A, x) \le c n + \sqrt{m} < c n + (C n)^{\frac{C+1}{2(C-1)}} = n \left(c + \frac{(C n)^{\frac{C+1}{2(C-1)}}}{n}\right).$$
   Since $\frac{C+1}{2(C-1)} < 1$ for $C \ge 4$, the ratio $\sqrt{m}_{\max}/n$ decreases monotonically for $n \ge n_{\min}$:
   - At $C = 9$, $n \ge 530{,}330$: $\frac{(9 n)^{5/8}}{n} \le 0.028164 < 0.03 = 9 - 8.97$ (exact check: $(9 n_{\min})^{10} < (\tfrac{3}{100} n_{\min})^{16}$). At $c = 56501/6400 = 8.82828125$, the headroom is $\delta = 0.17171875 > 0.028164$ (over $6\times$ margin).
   - At $C = 10$, $n \ge 10{,}643{,}554$: $\frac{(10 n)^{11/18}}{n} \le 0.007557 < 0.01 = 10 - 9.99$ (exact check: $(10 n_{\min})^{11} < (\tfrac{1}{100} n_{\min})^{18}$). At $c = 97/10 = 9.7$, $\delta = 0.300000 > 0.007557$.

Hence $g(n) \le Cn$ for all $n \ge 1$. $\square$

---

## 4. Theorem 3: Half-Budget Rounding Loss $D_1 \le D_0 - 1$ and Exact Split Certificates

We verify $(H^{\text{split}, S}_{c, c-1})$ for all atom systems $S$ supported on $\mathcal{P}_\le$ in both the **4-mantissa** (29-scale, $c = 97/10$) and **8-mantissa** (57-scale, $c = 56501/6400$) architectures.

### 4.1 Truncation and Dense Branch Compatibility ($c - 1 \ge 7$)
Put $Q = 2^{16} = 65536$ and $H^* = 1025/1024$. Let $S_0$ consist of atoms $p^j \le m/Q$ of $S$. Because $Q < Q_7 = 510{,}510$, any $k \le m$ divisible by an omitted atom $q > m/Q$ has $k/q < Q_7 \implies \omega(k/q) \le 6 \implies \omega(k) \le 7$, so $S(k) \le 7 \le c - 1$ whenever $c \ge 8$. Thus on both $A_1$ and $A_2$:
$$\bigl(S(k) - (c - 1)\bigr)^+ = \bigl(S_0(k) - (c - 1)\bigr)^+, \qquad \bigl(S(k) - c\bigr)^+ = \bigl(S_0(k) - c\bigr)^+.$$
Similarly, if $H(S_0) \ge H^*$ (dense branch), then since $c - 1 \ge 7$ holds for both $97/10 - 1 = 8.7 \ge 7$ and $56501/6400 - 1 = 7.82828125 \ge 7$, applying `lem:h97-2` to $(S_0(k) - 7)^+$ bounds $\sum_{k \in A_1}(S_0(k)-(c-1))^+ + \sum_{k \in A_2}(S_0(k)-c)^+ \le \sum_{k \le m}(S_0(k) - 7)^+ \le \sum_{k \le m} S_0(k) - m$ (`(1 - 1/65536) H^* - (H^*)^8 / 8! = 1.00093629 > 1`).

### 4.2 Half-Budget Rounding Loss $D_1 \le D_0 - 1$ (Sparse Branch $H(S_0) < H^*$)
Consider any $k \in A_1 = \{k \le m : P^+(k) > \sqrt{m}\}$. Since $S_0$ is supported solely on $\mathcal{P}_\le = \{p \le \sqrt{m}\}$ and $k$ has a prime factor $q > \sqrt{m}$, the $\mathcal{P}_\le$-part of $k$ is $k_\le \le k/q < m/\sqrt{m} = \sqrt{m}$, so its log-normalized prime budget satisfies
$$\sum_{p \in \mathcal{P}_\le} a_p = \sum_{p \in \mathcal{P}_\le} v_p(k) \frac{\ln p}{\ln m} = \frac{\ln k_\le}{\ln m} < \frac{1}{2}.$$
Under retention rule $\eta(t)$ and retained integer function $B(k) \le S_0(k)$ (with dyadic ratio $\rho$):
- **4-Mantissa ($\rho = 5/4$, $D_0 = 47/16$, $\eta(t) = 1/3$ for $t > 1/2$ and $4t/9$ for $t \le 1/2$):** At most $h \in \{0, 1\}$ primes $p \in \mathcal{P}_\le$ dividing $k$ can have unretained level $t_p > 1/2$ (since $2 \cdot (1/3) = 2/3 > 1/2$). All unretained $t_p \le 1/2$ suffer error $\le \rho t_p = \frac{45}{16} a_p$ on the remaining budget $\frac{1}{2} - \frac{h}{3}$. Hence
  $$D_1 = \max_{h \in \{0, 1\}} \left(h + \frac{45}{16}\left(\frac{1}{2} - \frac{h}{3}\right)\right) = \max\left(\frac{45}{32},\; \frac{47}{32}\right) = \frac{47}{32} \le D_0 - 1 = \frac{31}{16}.$$
- **8-Mantissa ($\rho = 9/8$, $D_0 = 3601/1280$, `sec_h883` retention table $E_v$):** Any unretained prime $p \in \mathcal{P}_\le$ with $t_p > 1/8$ spends $E_{v_p}/720$, so total large-level integer cost $w = \sum E_{v_p}$ obeys $w/720 < 1/2$, i.e. $w \le 359$, leaving small-level budget $< (360 - w)/720$. Evaluating the exact knapsack $R(w) = \max_{E_v \le w}(R(w - E_v) + r_v)$ over $0 \le w \le 359$ gives
  $$D_1 = \max_{0 \le w \le 359} \frac{1440 R(w) + 243(360 - w)}{92160} = \frac{1721}{1280} = 1.34453125 \le D_0 - 1 = \frac{2321}{1280} = 1.81328125.$$

In **both** systems, using $c = D_0 + \rho T$, for every $k \in A_1$ we obtain
$$S_0(k) - (c - 1) \le \rho B(k) + D_1 - (D_0 + \rho T - 1) = \rho\bigl(B(k) - T\bigr) + \underbrace{(D_1 - (D_0 - 1))}_{\le 0} \le \rho\bigl(B(k) - T\bigr),$$
and for every $k \in A_2$, $S_0(k) - c \le \rho(B(k) - T)$. Summing over $A_1 \sqcup A_2 = [1, m]$ yields
$$\sum_{k \in A_1} \bigl(S_0(k) - (c - 1)\bigr)^+ + \sum_{k \in A_2} \bigl(S_0(k) - c\bigr)^+ \le \rho \sum_{k=1}^m \bigl(B(k) - T\bigr)^+ = \rho L_B.$$

### 4.3 Exact Rational Window Certificate ($\rho L_B \le \sum_{b \in I}(B(b) - 1)^+$)
- **4-mantissa ($c = 97/10$, $T = 541/100$):** [`chy4pro`](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) `sec_h97` Lemma `lem:h97-7` (29 scales $+ \text{tail} < 0.187 < 1$, formalized in Lean 4) closes $\rho L_B \le \sum_{b \in I}(B(b) - 1)^+$, establishing $(H^{\text{split}, S}_{97/10, 87/10})$ and **$g(n) \le 10n$**.
- **8-mantissa ($c = 56501/6400$, $T = 401/75$):** [scripts/certify_9n_exact.py](scripts/certify_9n_exact.py) exhaustively certifies all $167{,}950$ descending cap profiles of size $2 \le N \le 11$ (with exact analytic cutoff $(N-2)/2 \ge 5 \ge K_\theta$ for $N \ge 12$ and $(N-3)/2 \ge K_{1/2}$ for $N \ge 10$) across all sublevel assignments in $[1/2, 1]$, plus exact finite scales $L = 32..1024$ (upward-rounded at precision $2^{-(64 + 2L)}$) and the $L \ge 2048$ Chernoff tail ($a_0 = 0.048139$):
  - Carrier modulus DP bound: $\max (D_v(w) + E_v) \le 480$ ($P_C \le m^{2/3}$, exact pass).
  - Top-Band $[1/2, 1]$ Joint Bound ($167{,}950$ profiles, worst $[1, 1, 1, 1]$): `0.59823758`.
  - Exact bands $L = 32..1024$: `0.27116230 + 0.09908301 + 0.02007269 + 0.00157642 + 0.00002551 + 2.010e-8 = 0.39191993`.
  - Geometric tail ($L \ge 2048$): `0.00080170`.
  - **Certified Total:** `0.99095923 < 1` (**exact `Fraction` assertion PASS**).

This establishes $(H^{\text{split}, S}_{56501/6400, 50101/6400})$ and therefore **$g(n) \le 9n$ for all $n \ge 1$**. $\square$

---

## 5. Completed Lean 4 Formalization and Verification

Both main theorems are fully formalized and kernel-verified in Lean 4 (`leanprover/lean4:v4.34.0-rc1`) inside [`lean/`](lean/) with **0 `sorry`**, **0 `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and `leanchecker` PASS:

1. **Lean 4 $g(n) \le 10n$ (`Erdos708H97.g_le_10`):** [`lean/Erdos708/H97/SplitHinge97.lean`](lean/Erdos708/H97/SplitHinge97.lean) proves `SplitHinge (97/10)` atop the 29-scale certificate `Erdos708H97`, combined with `Erdos708H883Split` half-budget rounding and [`lean/Erdos708/Split/PrimorialClosure.lean`](lean/Erdos708/Split/PrimorialClosure.lean) (`Q_{10} = 6,469,693,230`, `n_{\min} = 10,643,554`), audited in [`lean/Erdos708/FinalCheck10.lean`](lean/Erdos708/FinalCheck10.lean) and [`lean/Erdos708/FinalCheck9.lean`](lean/Erdos708/FinalCheck9.lean).
2. **Lean 4 $g(n) \le 9n$ (`Erdos708H883Split.g_le_9`):** [`lean/Erdos708/H883/Split/SplitHinge9.lean`](lean/Erdos708/H883/Split/SplitHinge9.lean) proves `SplitHinge (57389/6400)` (`c9 = 57389/6400 = 8.96703125 < 8.97`, `T = 547/100`) using pure-`ℕ` kernel-reducible certificates generated by [scripts/gen_h883_lean.py](scripts/gen_h883_lean.py):
   - Full 8-mantissa rounding & half-budget knapsack (`D0 = 3601/1280`, `D1 = 1721/1280 <= D0 - 1`, `HalfKnapsack.lean`, `H883/Split/{Defs,Levels,Retention,CarrierBudget,Rounding,Carriers,WindowBound,Pointwise}.lean`)
   - Explicit DP certificates for scales `L = 8, 16, 32, 64, 128` (`NumericL8..NumericL128.lean`) and generating-function certificates for `L = 256, 512` (`MidGFData.lean`), summing to `≤ 0.946895 ≤ 95/100`
   - Infinite geometric Chernoff tail for `L = 1024 * 2^m` (`TailSum.lean`, `< 1/1000`), total `< 1`
   - Closure for all $n \ge 1$ via `g_le_9_of_split_hinge` (`Q_9 = 223,092,870`, `n_{\min} = 530,330`).
3. **Final Axiom & Kernel Verification:** [`lean/Erdos708/FinalCheck9.lean`](lean/Erdos708/FinalCheck9.lean) freezes `#print axioms` via `#guard_msgs` for `Erdos708H883Split.split_hinge9`, `Erdos708H883Split.g_le_9`, and `Erdos708H97.g_le_10`, and passes `lake build Erdos708.FinalCheck9`, `lake env lean Erdos708/FinalCheck9.lean`, and `lake env leanchecker Erdos708.FinalCheck9`.
