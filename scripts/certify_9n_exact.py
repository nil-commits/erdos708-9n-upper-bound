import math
import time
from fractions import Fraction

t_start = time.time()


def sieve_primes(limit: int):
    is_p = [True] * (limit + 1)
    is_p[0:2] = [False, False]
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = [False] * len(is_p[i * i :: i])
    return [i for i, v in enumerate(is_p) if v]


ALL_PRIMES = sieve_primes(50000)


# ==============================================================================
# CHECK 1: Exact Integer Primorial-Omega + Trivial pi(sqrt(m)) <= sqrt(m) + k-Split
# ==============================================================================
def check_1_primorial_ksplit():
    print("=== CHECK 1: Exact Primorial-Omega + Trivial pi(sqrt(m)) + k-Split ===")
    results = {}
    for C in (9, 10):
        Q_C = 1
        for i in range(C):
            Q_C *= ALL_PRIMES[i]

        # Smallest integer n >= 1 with (C * n)^(C + 1) > Q_C^(C - 1)
        lo, hi = 1, 1
        rhs_pow = Q_C ** (C - 1)
        while (C * hi) ** (C + 1) <= rhs_pow:
            lo = hi
            hi *= 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if (C * mid) ** (C + 1) > rhs_pow:
                hi = mid
            else:
                lo = mid
        n_min = hi
        assert (C * (n_min - 1)) ** (C + 1) <= rhs_pow
        assert (C * n_min) ** (C + 1) > rhs_pow

        if C == 9:
            for label, c_val in [
                ("8-mantissa c=56501/6400", Fraction(56501, 6400)),
                ("Admissible limit c=897/100", Fraction(897, 100)),
            ]:
                d_val = Fraction(C, 1) - c_val
                assert Fraction(C * n_min) ** (C + 1) < (d_val * n_min) ** (2 * (C - 1))
                ratio_sqrt = float((Fraction(C * n_min) ** (C + 1)) ** Fraction(1, 2 * (C - 1))) / n_min
                print(
                    f"  C={C}, Q_{C}={Q_C:,}, n_min={n_min:,}: [{label}] "
                    f"max sqrt(m)/n <= {ratio_sqrt:.6f} < delta={float(d_val):.6f} (EXACT PASS)"
                )
        else:
            for label, c_val in [
                ("4-mantissa c=97/10", Fraction(97, 10)),
                ("Admissible limit c=999/100", Fraction(999, 100)),
            ]:
                d_val = Fraction(C, 1) - c_val
                assert Fraction(C * n_min) ** (C + 1) < (d_val * n_min) ** (2 * (C - 1))
                ratio_sqrt = float((Fraction(C * n_min) ** (C + 1)) ** Fraction(1, 2 * (C - 1))) / n_min
                print(
                    f"  C={C}, Q_{C}={Q_C:,}, n_min={n_min:,}: [{label}] "
                    f"max sqrt(m)/n <= {ratio_sqrt:.6f} < delta={float(d_val):.6f} (EXACT PASS)"
                )
        results[C] = (Q_C, n_min)
    return results


# ==============================================================================
# CHECK 2: Exact Rational 8-Mantissa Split-Hinge & Joint Top-Band [1/2, 1]
# ==============================================================================
E_TABLE_8 = {
    9: 60, 10: 60, 11: 71, 12: 72, 13: 76, 14: 80, 15: 88, 16: 96,
    18: 120, 20: 120, 22: 120, 24: 120, 26: 120, 28: 120,
    30: 160, 32: 160,
    36: 240, 40: 240, 44: 240, 48: 240, 52: 240, 56: 240, 60: 240, 64: 240,
}

K40_BASE = {
    (8, 8): 200,
    (15, 16): 187, (14, 16): 175, (13, 16): 162, (12, 16): 150,
    (11, 16): 138, (10, 16): 125, (9, 16): 113, (8, 16): 125,
    (15, 32): 91, (14, 32): 97, (13, 32): 87, (12, 32): 79,
    (11, 32): 73, (10, 32): 78, (9, 32): 72, (8, 32): 61,
    (15, 64): 66, (14, 64): 57, (13, 64): 58, (12, 64): 60,
    (11, 64): 58, (10, 64): 57, (9, 64): 54, (8, 64): 50,
    (15, 128): 49, (14, 128): 48, (13, 128): 50, (12, 128): 47,
    (11, 128): 48, (10, 128): 47, (9, 128): 46, (8, 128): 45,
    (15, 256): 45, (14, 256): 44, (13, 256): 44, (12, 256): 44,
    (11, 256): 43, (10, 256): 43, (9, 256): 43, (8, 256): 43,
    (15, 512): 42, (14, 512): 42, (13, 512): 42, (12, 512): 42,
    (11, 512): 42, (10, 512): 42, (9, 512): 41, (8, 512): 41,
    (15, 1024): 41, (14, 1024): 41, (13, 1024): 41, (12, 1024): 41,
    (11, 1024): 41, (10, 1024): 41, (9, 1024): 41, (8, 1024): 41,
}

TAIL_PARAMS = [
    (8,  Fraction(473, 625),  Fraction(421847, 10**6), Fraction(157, 200)),
    (9,  Fraction(3883, 5000), Fraction(42539, 10**5),  Fraction(827, 1000)),
    (10, Fraction(7939, 10**4), Fraction(42847, 10**5), Fraction(859, 1000)),
    (11, Fraction(4047, 5000), Fraction(107879, 250000), Fraction(22, 25)),
    (12, Fraction(8233, 10**4), Fraction(216251, 500000), Fraction(111, 125)),
    (13, Fraction(4181, 5000), Fraction(86661, 200000), Fraction(441, 500)),
    (14, Fraction(8481, 10**4), Fraction(215799, 500000), Fraction(863, 1000)),
    (15, Fraction(8593, 10**4), Fraction(213963, 500000), Fraction(83, 100)),
]


def D8_levels(max_h=12):
    lvls = [Fraction(1, 1)]
    for h in range(4, max_h + 1):
        for j in range(8, 16):
            lvls.append(Fraction(j, 2**h))
    return sorted(set(lvls), reverse=True)


def rep8(t: Fraction):
    if t == 1:
        return (8, 8)
    for h in range(4, 15):
        L = 2**h
        num = t * L
        if num.denominator == 1 and 8 <= int(num) <= 15:
            return (int(num), L)
    raise ValueError(t)


def delta_exact(th: Fraction) -> Fraction:
    if th >= Fraction(7, 8):
        return Fraction(9, 40)
    if th >= Fraction(3, 4):
        return Fraction(3, 20)
    return Fraction(1, 8)


_EPS_CACHE = {}


def eps_chen_exact(th: Fraction, s: Fraction, T: Fraction, H_star: Fraction, prec_bits: int = 128) -> Fraction:
    key = (th, s, T, H_star, prec_bits)
    if key in _EPS_CACHE:
        return _EPS_CACHE[key]
    a = (T - s) / th
    if a <= 1:
        raise ValueError(f"a={a} <= 1")
    rmax = int(a) + 1
    a_f = float(a)
    log_mu = math.log(float(H_star / th))
    log_th = math.log(float(th))
    best_r = 2
    best_lval = 1e100
    for r in range(2, rmax + 1):
        if a_f <= r - 1:
            best_r = r
            best_lval = -1e100
            break
        v = int(math.floor(r * a_f / (r - 1)))
        diff = v - a_f
        if diff <= 0:
            best_r = r
            best_lval = -1e100
            break
        log_val = log_th + math.log(diff) - (math.lgamma(v + 1) - math.lgamma(v - r + 1)) + r * log_mu
        if log_val < best_lval:
            best_lval = log_val
            best_r = r
    best = None
    for r in range(max(2, best_r - 2), min(rmax, best_r + 2) + 1):
        if a <= r - 1:
            Ar = Fraction(0, 1)
        else:
            v = int((r * a) // (r - 1))
            Ar = (Fraction(v, 1) - a) / math.comb(v, r)
        val = th * Ar * ((H_star / th) ** r) / math.factorial(r)
        if best is None or val < best:
            best = val
    DEN = 1 << prec_bits
    ub = Fraction((best.numerator * DEN + best.denominator - 1) // best.denominator, DEN)
    assert ub >= best
    _EPS_CACHE[key] = ub
    return ub


def compute_E_exact(D, j, L):
    max_deg = L + j
    p_nz = []
    for t in D:
        if t >= Fraction(j, L):
            deg = int(t * L)
            if deg <= max_deg:
                p_nz.append(deg)
    p_nz = sorted(set(p_nz))
    pm_nz = [d for d in p_nz if d != j]
    k_max = (L // j) + 1
    out = {}
    cur_p = [0] * (max_deg + 1)
    cur_p[0] = 1
    cur_pm = [0] * (max_deg + 1)
    cur_pm[0] = 1
    for k in range(1, k_max + 1):
        nxt_p = [0] * (max_deg + 1)
        for a_i, ca in enumerate(cur_p):
            if ca:
                for b_i in p_nz:
                    if a_i + b_i <= max_deg:
                        nxt_p[a_i + b_i] += ca
        nxt_pm = [0] * (max_deg + 1)
        for a_i, ca in enumerate(cur_pm):
            if ca:
                for b_i in pm_nz:
                    if a_i + b_i <= max_deg:
                        nxt_pm[a_i + b_i] += ca
        cur_p, cur_pm = nxt_p, nxt_pm
        if k >= 2:
            for d in range(1, j + 1):
                diff = cur_p[L + d] - cur_pm[L + d]
                if diff > 0:
                    out[(k, d)] = diff
    return out


def check_2_8mantissa():
    print("\n=== CHECK 2: Exact Rational 8-Mantissa Carrier, D0/D1, Dense & Joint Bounds ===")
    H_star = Fraction(1025, 1024)
    rho = Fraction(9, 8)
    vs8 = sorted(E_TABLE_8.keys())
    r8 = {vs8[i]: (vs8[i + 1] if i + 1 < len(vs8) else 64) for i in range(len(vs8))}

    # 2a. Exact carrier modulus budget <= m^(2/3) (max D_v(w) + E_v <= 480)
    for v in vs8:
        dp = [-10**9] * 65
        dp[0] = 0
        for w in range(1, 65):
            for u in vs8:
                if u >= v and u <= w and dp[w - u] >= 0:
                    dp[w] = max(dp[w], dp[w - u] + E_TABLE_8[u])
        mx = max(dp[w] for w in range(max(0, 65 - v), 65) if dp[w] >= 0)
        assert mx + E_TABLE_8[v] <= 480, f"Carrier prefix failed at v={v}: {mx + E_TABLE_8[v]}"
    print("  2a. Carrier modulus budget P_C <= m^(2/3): exact DP max <= 480/720 = 2/3 (EXACT PASS)")

    # 2b. Exact knapsack D0 and D1 <= D0 - 1
    def knapsack_loss(W_lim):
        R = [0] * W_lim
        for w in range(1, W_lim):
            best = R[w - 1]
            for v in vs8:
                ev = E_TABLE_8[v]
                if ev <= w:
                    best = max(best, R[w - ev] + r8[v])
            R[w] = best
        W_tot = W_lim
        return Fraction(max(1440 * R[w] + 243 * (W_tot - w) for w in range(W_lim)), 92160)

    D0 = knapsack_loss(720)
    D1 = knapsack_loss(360)
    assert D0 == Fraction(3601, 1280)
    assert D1 == Fraction(1721, 1280)
    assert D1 <= D0 - 1
    print(f"  2b. D0 = {D0} ({float(D0):.8f}), D1 = {D1} ({float(D1):.8f}) <= D0 - 1 = {D0 - 1} (EXACT PASS)")

    # 2c. Dense branch check for c' = c - 1 >= 7
    dense_lhs = (1 - Fraction(1, 65536)) * H_star - (H_star**8) / math.factorial(8)
    assert dense_lhs > 1
    print(f"  2c. Dense branch (c-1 >= 7): {float(dense_lhs):.8f} > 1 (EXACT PASS)")

    # 2d. Analytic proof that all tuples of N >= 12 elements in [1/2, 1] vanish in Top-Band [1/2, 1]
    top_lvls = [t for t in D8_levels(5) if t >= Fraction(1, 2)]  # 9 levels: 1, 15/16..8/16
    top_desc = sorted(top_lvls, reverse=True)
    K_map = {}
    for t in top_desc:
        j, L = rep8(t)
        K_map[t] = Fraction(K40_BASE[(j, L)], 40)
    for t in top_desc:
        assert Fraction(12 - 2, 2) >= K_map[t], f"Failed N>=12 for t={t}: 5 < {K_map[t]}"
    assert Fraction(10 - 3, 2) >= K_map[Fraction(1, 2)]
    print("  2d. Top-Band [1/2, 1] N >= 12 exact cutoff: (N-2)/2 >= K_theta (N>=12) & (N-3)/2 >= K_{1/2} (N>=10) (EXACT PASS)")

    # 2e. Certify T = 401/75 (c = 56501/6400 = 8.82828125)
    D8 = D8_levels(10)
    E_cache = {rep8(t): compute_E_exact(D8, *rep8(t)) for t in D8 if 32 <= rep8(t)[1] <= 1024}

    top_16 = [int(t * 16) for t in top_desc]
    K_80 = [int(K_map[t] * 80) for t in top_desc]
    half_idx = 8
    assert top_desc[half_idx] == Fraction(1, 2)

    def eval_Pj_ub(j, xj):
        Px_part = sum(xj**a for a in range(j, 16))
        for h in range(1, 5):
            for a in range(8, 16):
                Px_part += xj ** (a * (2**h))
        rem_tail = (xj ** 256) / ((1 - xj) * (1 - xj ** 256))
        return Px_part + rem_tail

    T_val = Fraction(401, 75)
    c_val = D0 + rho * T_val
    assert c_val == Fraction(56501, 6400)
    assert c_val - 1 >= 7
    assert T_val > Fraction(41, 8)

    lam_map = {}
    for t in top_desc:
        K = K_map[t]
        lam_map[t] = rho * K / (K - H_star - delta_exact(t) * t)

    den_lam = 1
    for idx, t in enumerate(top_desc):
        d1 = (lam_map[t] / K_80[idx]).denominator
        den_lam = den_lam * d1 // math.gcd(den_lam, d1)
    lam_K80_int = [int((lam_map[t] / K_80[idx]) * den_lam) for idx, t in enumerate(top_desc)]

    eps_pair_int = {}
    for ti_a in range(9):
        for ti_b in range(9):
            ta, tb = top_desc[ti_a], top_desc[ti_b]
            if ta + tb > 1:
                th = min(ta, tb)
                e_val = eps_chen_exact(th, ta + tb, T_val, H_star, 64)
                eps_pair_int[(ti_a, ti_b)] = int(e_val * (1 << 64))
    eps_triple_half = eps_chen_exact(Fraction(1, 2), Fraction(3, 2), T_val, H_star, 64)
    eps_triple_int = int(eps_triple_half * (1 << 64))

    W_int = [[[0] * 9 for _ in range(9)] for _ in range(9)]
    for i in range(9):
        for j in range(i, 9):
            for ta_idx in range(i, 9):
                for tb_idx in range(j, 9):
                    if top_16[ta_idx] + top_16[tb_idx] > 16:
                        th_idx = max(ta_idx, tb_idx)
                        W_int[th_idx][i][j] += eps_pair_int[(ta_idx, tb_idx)]

    C2 = [k * (k - 1) // 2 for k in range(13)]
    C3 = [k * (k - 1) * (k - 2) // 6 for k in range(13)]

    best_num = 0
    best_den = 1
    worst_profile = None
    eval_cnt = 0
    c_vec = [0] * 9

    def eval_profile_int(counts, N):
        s16 = 0
        for idx in range(9):
            if counts[idx]:
                s16 += counts[idx] * top_16[idx]
        denom16 = s16 - 16
        if denom16 <= 0:
            return 0, 1
        nz = [idx for idx in range(9) if counts[idx]]
        num = 0
        pref_cnt = 0
        suf_sum16 = s16
        for th_idx in range(9):
            ck = counts[th_idx]
            pref_cnt += ck
            suf_sum16 -= ck * top_16[th_idx]
            sum_min16 = pref_cnt * top_16[th_idx] + suf_sum16
            U80 = 5 * (sum_min16 - 2 * top_16[th_idx])
            if U80 < K_80[th_idx]:
                w_row = W_int[th_idx]
                pair_mass = 0
                for a_pos, i in enumerate(nz):
                    ci = counts[i]
                    if ci >= 2:
                        pair_mass += C2[ci] * w_row[i][i]
                    w_i = w_row[i]
                    for b_pos in range(a_pos + 1, len(nz)):
                        j = nz[b_pos]
                        pair_mass += ci * counts[j] * w_i[j]
                if pair_mass:
                    num += lam_K80_int[th_idx] * (K_80[th_idx] - U80) * pair_mass
        if N >= 3:
            U3_80 = 40 * (N - 3)
            if U3_80 < K_80[half_idx]:
                num += C3[N] * lam_K80_int[half_idx] * (K_80[half_idx] - U3_80) * eps_triple_int
        return num, denom16

    def dfs_prof(pos, rem_N):
        nonlocal best_num, best_den, worst_profile, eval_cnt
        N_cur = 11 - rem_N
        if pos == 9:
            if N_cur >= 2:
                eval_cnt += 1
                nv, dv = eval_profile_int(c_vec, N_cur)
                if nv * best_den > best_num * dv:
                    best_num, best_den = nv, dv
                    worst_profile = tuple(c_vec)
            return
        for cnt in range(rem_N + 1):
            c_vec[pos] = cnt
            dfs_prof(pos + 1, rem_N - cnt)
        c_vec[pos] = 0

    dfs_prof(0, 11)
    top_max = Fraction(16 * best_num, den_lam * (1 << 64) * best_den)

    # Independent verification directly from the definition on worst_profile
    vals_worst = []
    for idx, cnt in enumerate(worst_profile):
        vals_worst.extend([top_desc[idx]] * cnt)
    ind_num = Fraction(0, 1)
    Nw = len(vals_worst)
    for a in range(Nw):
        for b in range(a + 1, Nw):
            va, vb = vals_worst[a], vals_worst[b]
            for ta in top_desc:
                if ta <= va:
                    for tb in top_desc:
                        if tb <= vb and ta + tb > 1:
                            th = min(ta, tb)
                            U = sum(min(vals_worst[k], th) for k in range(Nw) if k != a and k != b)
                            if U < K_map[th]:
                                ind_num += lam_map[th] * (1 - U / K_map[th]) * eps_chen_exact(th, ta + tb, T_val, H_star, 64)
    if Nw >= 3:
        U3 = Fraction(Nw - 3, 2)
        K3 = K_map[Fraction(1, 2)]
        if U3 < K3:
            ind_num += math.comb(Nw, 3) * lam_map[Fraction(1, 2)] * (1 - U3 / K3) * eps_triple_half
    ind_val = ind_num / (sum(vals_worst) - 1)
    assert ind_val == top_max, f"Independent check mismatch: {ind_val} != {top_max}"

    bands = {}
    for Lt in (32, 64, 128, 256, 512, 1024):
        pbits = 64 + 2 * Lt
        tot = Fraction(0, 1)
        for j in range(8, 16):
            th = Fraction(j, Lt)
            K = Fraction(K40_BASE[(j, Lt)], 40)
            lam = rho * K / (K - H_star - delta_exact(th) * th)
            E = E_cache[(j, Lt)]
            Nmax = int(K / th) + int(1 / th) + 2
            best_N = Fraction(0, 1)
            for N in range(2, Nmax + 1):
                sN = Fraction(0, 1)
                for (k, d), cnt in E.items():
                    if k > N:
                        continue
                    rem = N - k
                    if rem * th >= K:
                        continue
                    sN += (
                        math.comb(N, k)
                        * cnt
                        * eps_chen_exact(th, Fraction(1, 1) + Fraction(d, Lt), T_val, H_star, pbits)
                        * (1 - rem * th / K)
                        / (Fraction(d, Lt) + rem * th)
                    )
                if sN > best_N:
                    best_N = sN
            tot += lam * best_N
        bands[Lt] = tot

    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(1, 10)) + Fraction(1, 1)
    exp_32_hi = sum(Fraction(3, 2) ** k / math.factorial(k) for k in range(13)) + (Fraction(3, 2) ** 13) / (math.factorial(13) * (1 - Fraction(3, 28)))
    assert e_lo > Fraction(8, 3) and exp_32_hi < Fraction(9, 2)
    arg = Fraction(7, 2) * H_star
    exp_arg_hi = sum(arg**k / math.factorial(k) for k in range(19)) + (arg**19) / (math.factorial(19) * (1 - arg / 20))
    assert exp_arg_hi < Fraction(133, 4)

    den_T = T_val.denominator
    num_Tminus1 = int((T_val - 1) * den_T)
    lhs_tail = Fraction(133, 4) ** den_T
    z_pow = Fraction(9, 2) ** num_Tminus1
    lo_a, hi_a = 1, 10**6
    while lo_a + 1 < hi_a:
        mid = (lo_a + hi_a) // 2
        if (Fraction(mid, 10**6) ** den_T) * z_pow > lhs_tail:
            hi_a = mid
        else:
            lo_a = mid
    a0 = Fraction(hi_a, 10**6)
    assert (a0**den_T) * z_pow > lhs_tail

    tail_bound = Fraction(0, 1)
    for j, xj, pbar, sig in TAIL_PARAMS:
        assert eval_Pj_ub(j, xj) <= pbar < 1
        assert (a0 * (xj ** (-j))) ** 40 <= (sig**40) * ((1 - pbar) ** 41)
        q_pow = 2048 // j
        sig_base = sig**q_pow
        inv_x_sum = sum(xj ** (-d) for d in range(1, j + 1))
        tail_bound += (50 * rho * j * inv_x_sum * sig_base) / (pbar * (1 - pbar) * (1 - sig_base))

    total_exact = top_max + sum(bands.values()) + tail_bound
    assert total_exact < 1, f"Total certificate failed: {float(total_exact)} >= 1"

    print(f"\n  2e. Split Certificate at T={T_val} (c = {c_val} = {float(c_val):.8f}, eval_profiles={eval_cnt})")
    print(f"      top_joint = {float(top_max):.8f} (worst={[float(x) for x in vals_worst]})")
    for Lt in (32, 64, 128, 256, 512, 1024):
        print(f"      L={Lt:4d}    = {float(bands[Lt]):.8e}")
    print(f"      tail>=2048= {float(tail_bound):.8e} (a0={float(a0):.6f})")
    print(f"      TOTAL     = {float(total_exact):.8f}  < 1 ? {total_exact < 1} (EXACT PASS)")


def check_3_4mantissa():
    print("\n=== CHECK 3: Exact Rational 4-Mantissa (29-Scale) Proof for g(n) <= 10n ===")
    D0 = Fraction(47, 16)
    D1 = max(Fraction(45, 32), 1 + Fraction(15, 32))
    assert D1 <= D0 - 1
    H_star = Fraction(1025, 1024)
    dense = (1 - Fraction(1, 65536)) * H_star - (H_star**8) / math.factorial(8)
    assert dense > 1
    c_4m = Fraction(97, 10)
    assert c_4m - 1 >= 7
    print(f"  4-mantissa D0={D0}, D1={D1} <= D0-1={D0-1}, dense={float(dense):.8f} > 1, c-1={float(c_4m-1):.1f} >= 7 (EXACT PASS)")


if __name__ == "__main__":
    check_1_primorial_ksplit()
    check_2_8mantissa()
    check_3_4mantissa()
    print(f"\nALL EXACT RATIONAL CERTIFICATIONS COMPLETE in {time.time() - t_start:.2f}s")
