from fractions import Fraction
import math
import os

ROOT = r"d:\erdos708-9n-upper-bound\lean\Erdos708\H883\Split"

Hstar = Fraction(1025, 1024)
T = Fraction(547, 100)
rho = Fraction(9, 8)
a0 = Fraction(407, 10000)

K40 = {
    8: {8: 200},
    16: {8: 125, 9: 113, 10: 125, 11: 138, 12: 150, 13: 162, 14: 175, 15: 187},
    32: {8: 61, 9: 72, 10: 78, 11: 73, 12: 79, 13: 87, 14: 97, 15: 91},
    64: {8: 50, 9: 54, 10: 57, 11: 58, 12: 60, 13: 58, 14: 57, 15: 66},
    128: {8: 45, 9: 46, 10: 47, 11: 48, 12: 47, 13: 50, 14: 48, 15: 49},
    256: {8: 43, 9: 43, 10: 43, 11: 43, 12: 44, 13: 44, 14: 44, 15: 45},
    512: {8: 41, 9: 41, 10: 42, 11: 42, 12: 42, 13: 42, 14: 42, 15: 42},
}

R_SCALE = 10**9


def exponents8(j, L):
    ex = set()
    r = 0
    while 8 * (1 << r) <= L:
        for a in range(8, 16):
            e = a * (1 << r)
            if j <= e <= L:
                ex.add(e)
        r += 1
    return sorted(ex)


def lam_Q(j, L):
    K = Fraction(K40[L][j], 40)
    th = Fraction(j, L)
    return rho * K / (K - Hstar - th / 3)


def make_rat_table(j, L, R=R_SCALE):
    rmax = (K40[L][j] * L) // (40 * j)
    k40 = K40[L][j]
    table = []
    for r in range(rmax + 1):
        row = []
        num = (k40 * L - 40 * r * j) * R
        for d in range(1, j + 1):
            den = k40 * (d + r * j)
            t = (num + den - 1) // den if num > 0 else 0
            row.append(t)
        table.append(row)
    return table


def best_moment_witness(j, L, d):
    th = Fraction(j, L)
    s = Fraction(L + d, L)
    a = (T - s) / th
    a_fl = int(a)
    rmax = a_fl + 1
    best_r = 2
    best_log = 1e300
    a_f = float(a)
    for r in range(2, rmax + 1):
        if a_f <= r - 1:
            best_r = r
            break
        v = int((r * a_f) // (r - 1))
        if v <= a_f:
            best_r = r
            break
        lv = (
            math.log(float(th))
            + math.log(v - a_f)
            - (math.lgamma(v + 1) - math.lgamma(v - r + 1))
            + r * math.log(float(Hstar / th))
        )
        if lv < best_log:
            best_log = lv
            best_r = r
    best_tuple = None
    for r in range(max(2, best_r - 2), min(rmax, best_r + 2) + 1):
        v = int((r * a) // (r - 1))
        desc = 1
        for i in range(r):
            desc *= (v - i)
        val = th * (Fraction(v, 1) - a) * ((Hstar / th) ** r) / desc
        if best_tuple is None or val < best_tuple[0]:
            best_tuple = (val, r, v, desc)
    val, r, v, desc = best_tuple
    if val == 0:
        ub = Fraction(0, 1)
    else:
        log10_val = (val.numerator.bit_length() - val.denominator.bit_length()) * math.log10(2)
        exp10 = max(12, -int(math.floor(log10_val)) + 10)
        prec = 10**exp10
        num = (val.numerator * prec + val.denominator - 1) // val.denominator
        ub = Fraction(num, prec)
    assert ub >= val
    return a_fl, r, v, desc, ub


def common_ep_nat(eps_list):
    epDen = 1
    for e in eps_list:
        epDen = math.lcm(epDen, e.denominator)
    epNum = [(e.numerator * epDen) // e.denominator for e in eps_list]
    for e, n in zip(eps_list, epNum):
        assert Fraction(n, epDen) >= e
    return epDen, epNum


def ceil_div(a, b):
    return (a + b - 1) // b


def emit_dp_file(L):
    js = [8] if L == 8 else list(range(8, 16))
    mod_name = f"NumericL{L}"
    lines = [
        "import Erdos708.H883.Split.NumericDefs",
        "",
        "open Finset BigOperators",
        "",
        f"namespace Erdos708H883Split.{mod_name}",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
    ]
    scale_bounds = {}
    for j in js:
        ex = exponents8(j, L)
        exo = [e for e in ex if e != j]
        kmax = (L + j) // j
        nmax = (K40[L][j] * L) // (40 * j) + kmax
        cap = L + j

        frows = [[1 if s == 0 else 0 for s in range(cap + 1)]]
        orows = [[1 if s == 0 else 0 for s in range(cap + 1)]]
        for _ in range(kmax):
            prev_f = frows[-1]
            nxt_f = [sum(prev_f[s - e] for e in ex if e <= s) for s in range(cap + 1)]
            frows.append(nxt_f)
            prev_o = orows[-1]
            nxt_o = [sum(prev_o[s - e] for e in exo if e <= s) for s in range(cap + 1)]
            orows.append(nxt_o)

        counts = [
            [frows[k][L + d] - orows[k][L + d] for d in range(1, j + 1)]
            for k in range(kmax + 1)
        ]

        wits = [best_moment_witness(j, L, d) for d in range(1, j + 1)]
        eps_list = [w[4] for w in wits]
        epDen, epNum = common_ep_nat(eps_list)
        ratTable = make_rat_table(j, L, R_SCALE)

        lam = lam_Q(j, L)
        lamN, lamD = lam.numerator, lam.denominator

        max_nat = 0
        for N in range(nmax + 1):
            sN = 0
            for k in range(1, min(N, kmax) + 1):
                r = N - k
                if r >= len(ratTable):
                    continue
                row = ratTable[r]
                c_Nk = math.comb(N, k)
                for d in range(1, j + 1):
                    sN += c_Nk * counts[k][d - 1] * epNum[d - 1] * row[d - 1]
            if sN > max_nat:
                max_nat = sN

        bD = 10**9
        bN = ceil_div(lamN * max_nat * bD, lamD * epDen * R_SCALE)
        scale_bounds[(j, L)] = Fraction(bN, bD)

        lines.append(f"private def es_{j} : List ℕ := {ex}")
        lines.append(f"private def eso_{j} : List ℕ := {exo}")
        lines.append(f"private def frows_{j} : List (List ℕ) := {frows}")
        lines.append(f"private def orows_{j} : List (List ℕ) := {orows}")
        lines.append(f"private def counts_{j} : List (List ℕ) := {counts}")
        lines.append(f"private def epNum_{j} : List ℕ := {epNum}")
        lines.append(f"private def ratTable_{j} : List (List ℕ) := {ratTable}")
        lines.append("")
        lines.append(f"private lemma es_nd_{j} : es_{j}.Nodup := by decide")
        lines.append(f"private lemma eso_nd_{j} : eso_{j}.Nodup := by decide")
        lines.append(f"private lemma es_eq_{j} : es_{j}.toFinset = exponentsFast8 {j} {L} := by decide")
        lines.append(f"private lemma eso_eq_{j} : eso_{j}.toFinset = (exponentsFast8 {j} {L}).erase {j} := by decide")
        lines.append(f"private lemma f0_{j} : frows_{j}[0]?.getD [] = mulRowBase ({L} + {j}) := by decide")
        lines.append(
            f"private lemma fs_{j} : ∀ n ∈ range {kmax}, "
            f"frows_{j}[n + 1]?.getD [] = mulRowStepFast es_{j} (frows_{j}[n]?.getD []) := by decide"
        )
        lines.append(f"private lemma o0_{j} : orows_{j}[0]?.getD [] = mulRowBase ({L} + {j}) := by decide")
        lines.append(
            f"private lemma os_{j} : ∀ n ∈ range {kmax}, "
            f"orows_{j}[n + 1]?.getD [] = mulRowStepFast eso_{j} (orows_{j}[n]?.getD []) := by decide"
        )
        lines.append(f"private lemma flen_{j} : ∀ n ∈ range {kmax}, (frows_{j}[n]?.getD []).length = {L} + {j} + 1 := by decide")
        lines.append(f"private lemma olen_{j} : ∀ n ∈ range {kmax}, (orows_{j}[n]?.getD []).length = {L} + {j} + 1 := by decide")
        lines.append(
            f"private lemma ceq_{j} : counts_{j} = (List.range ({kmax} + 1)).map (fun k => countsFromMulRows {j} {L} k frows_{j} orows_{j}) := by decide"
        )
        lines.append("")
        lines.append(
            f"private lemma eps_bound_{j} : ∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"min (epsilon8 (({j} : ℝ) / {L}) (1 + (d : ℝ) / {L})) (tailEpsilon8 (({j} : ℝ) / {L})) ≤ "
            f"((epNum_{j}[d - 1]?.getD 0 : ℕ) : ℝ) / ({epDen} : ℝ) := by"
        )
        lines.append("  intro d hd")
        lines.append("  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd")
        lines.append("  interval_cases d")
        for idx, (a_fl, r, v, desc, ub) in enumerate(wits, start=1):
            lines.extend([
                f"  · apply min_le_of_left_le",
                f"    simp only [Nat.cast_ofNat, Nat.cast_one]",
                f"    have ha : ⌊(T - (1 + ({idx} : ℝ) / {L})) / (({j} : ℝ) / {L})⌋₊ = {a_fl} :=",
                f"      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])",
                f"    have hv : Erdos708H97.maximizingVertex ((T - (1 + ({idx} : ℝ) / {L})) / (({j} : ℝ) / {L})) {r} = {v} := by",
                f"      unfold Erdos708H97.maximizingVertex",
                f"      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])",
                f"    apply (epsilon8_le_moment (({j} : ℝ) / {L}) (1 + ({idx} : ℝ) / {L}) {r} (by rw [momentRange8, ha]; norm_num)).trans",
                f"    rw [momentBound8_eq_desc _ _ {r} {v} hv, show Nat.descFactorial {v} {r} = {desc} by decide,",
                f"      show epNum_{j}[{idx} - 1]?.getD 0 = {epNum[idx - 1]} by decide]",
                f"    norm_num [T, Hstar]",
            ])
        lines.append("")
        lines.append(
            f"private lemma rat_bound_{j} : ∀ r : ℕ, r ∈ range ((K40 {j} {L} * {L}) / (40 * {j}) + 1) → "
            f"∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"(K40 {j} {L} * {L} - 40 * r * {j}) * {R_SCALE} ≤ "
            f"((ratTable_{j}[r]?.getD [])[d - 1]?.getD 0) * (K40 {j} {L} * (d + r * {j})) := by decide"
        )
        lines.append(
            f"private lemma val_bound_{j} : ∀ N : ℕ, N ∈ range (dpNmax8 {j} {L} + 1) → "
            f"{lamN} * dpTermNat {j} {L} N epNum_{j} counts_{j} ratTable_{j} * {bD} ≤ "
            f"{bN} * {lamD} * {epDen} * {R_SCALE} := by decide"
        )
        lines.append(f"lemma bound_{j} (N : ℕ) :")
        lines.append(
            f"    lamScale {j} {L} * scaleSumK8 {j} {L} N "
            f"(fun d => min (epsilon8 (({j} : ℝ) / {L}) (1 + (d : ℝ) / {L})) (tailEpsilon8 (({j} : ℝ) / {L}))) ≤ "
            f"({bN} : ℝ) / ({bD} : ℝ) := by"
        )
        lines.append(f"  have hlam0 : 0 ≤ lamScale {j} {L} := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(f"  have hlam_le : lamScale {j} {L} ≤ ({lamN} : ℝ) / ({lamD} : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(f"  have hc : ∀ k ∈ Icc 1 (({L} + {j}) / {j}), ∀ d ∈ Icc 1 {j},")
        lines.append(f"      (counts_{j}[k]?.getD [])[d - 1]?.getD 0 = E8_count {j} {L} k d := by")
        lines.append(
            f"    have hc' := countsFromMulRows_correct {j} {L} {kmax} es_{j} eso_{j} es_nd_{j} es_eq_{j} "
            f"eso_nd_{j} eso_eq_{j} frows_{j} orows_{j} f0_{j} fs_{j} o0_{j} os_{j} flen_{j} olen_{j}"
        )
        lines.append(f"    rw [ceq_{j}]")
        lines.append(f"    intro k hk d hd")
        lines.append(f"    exact hc' k (by simpa using hk) d hd")
        lines.append(
            f"  exact numeric_dp_scale_bound_nat {j} {L} {epDen} {R_SCALE} {bN} {bD} {lamN} {lamD} "
            f"(by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) "
            f"hlam0 hlam_le counts_{j} ratTable_{j} epNum_{j} hc eps_bound_{j} rat_bound_{j} val_bound_{j} N"
        )
        lines.append("")

    group_ub = sum(scale_bounds.values())
    lines.append(f"end Erdos708H883Split.{mod_name}")

    out_path = os.path.join(ROOT, f"{mod_name}.lean")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return scale_bounds, group_ub


def emit_midgf_file():
    lines = [
        "import Erdos708.H883.Split.NumericDefs",
        "",
        "open Finset BigOperators",
        "",
        "namespace Erdos708H883Split.MidGFData",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        "private lemma a0_64_le : (a0 : ℝ) ^ 64 ≤ (42 / 10 ^ 90 : ℝ) := by",
        "  norm_num [a0]",
        "",
        "private lemma a0_512_le : (a0 : ℝ) ^ 512 ≤ ((42 / 10 ^ 90 : ℝ) ^ 8) := by",
        "  calc (a0 : ℝ) ^ 512 = ((a0 : ℝ) ^ 64) ^ 8 := by ring",
        "    _ ≤ (42 / 10 ^ 90 : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num [a0]) a0_64_le 8",
        "",
    ]

    bounds_256 = {}
    for j in range(8, 16):
        ex = exponents8(j, 256)
        wits = [best_moment_witness(j, 256, d) for d in range(1, j + 1)]
        eps_list = [w[4] for w in wits]
        epDen, epNum = common_ep_nat(eps_list)
        ratTable = make_rat_table(j, 256, R_SCALE)
        rmax = (K40[256][j] * 256) // (40 * j)
        lam = lam_Q(j, 256)
        lamN, lamD = lam.numerator, lam.denominator

        best = None
        for xi in range(720, 920, 4):
            x = Fraction(xi, 1000)
            P_exact = sum(x**e for e in ex)
            pD = 10**6
            pN = (P_exact.numerator * pD + P_exact.denominator - 1) // P_exact.denominator
            if pN >= pD:
                continue
            xN, xD = x.numerator, x.denominator
            P = Fraction(pN, pD)
            val = lam * sum(
                ((1 - P) ** (-r))
                * sum((x ** (-(256 + d))) * eps_list[d - 1] * Fraction(ratTable[r][d - 1], R_SCALE) for d in range(1, j + 1))
                for r in range(rmax + 1)
            )
            if best is None or val < best[0]:
                best = (val, xN, xD, pN, pD)
        _, xN, xD, pN, pD = best

        mid_nat = (xD**256) * sum(
            (pD**r) * ((pD - pN) ** (rmax - r))
            * sum((xD**d) * (xN ** (j - d)) * epNum[d - 1] * ratTable[r][d - 1] for d in range(1, j + 1))
            for r in range(rmax + 1)
        )
        bD = 10**9
        den_nat = lamD * ((pD - pN) ** rmax) * (xN ** (256 + j)) * epDen * R_SCALE
        bN = ceil_div(lamN * mid_nat * bD, den_nat)
        bounds_256[j] = Fraction(bN, bD)

        lines.append(f"private def es_256_{j} : List ℕ := {ex}")
        lines.append(f"private def epNum_256_{j} : List ℕ := {epNum}")
        lines.append(f"private def ratTable_256_{j} : List (List ℕ) := {ratTable}")
        lines.append(f"private lemma es_nd_256_{j} : es_256_{j}.Nodup := by decide")
        lines.append(f"private lemma es_eq_256_{j} : es_256_{j}.toFinset = exponentsFast8 {j} 256 := by decide")
        lines.append(
            f"private lemma p_ub_256_{j} : {pD} * (es_256_{j}.map (fun e => {xN} ^ e * {xD} ^ (256 - e))).sum ≤ {pN} * {xD} ^ 256 := by decide"
        )
        lines.append(
            f"private lemma eps_bound_256_{j} : ∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"min (epsilon8 (({j} : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 (({j} : ℝ) / 256)) ≤ "
            f"((epNum_256_{j}[d - 1]?.getD 0 : ℕ) : ℝ) / ({epDen} : ℝ) := by"
        )
        lines.append("  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd; interval_cases d")
        for idx, (a_fl, r, v, desc, ub) in enumerate(wits, start=1):
            lines.extend([
                f"  · apply min_le_of_left_le",
                f"    simp only [Nat.cast_ofNat, Nat.cast_one]",
                f"    have ha : ⌊(T - (1 + ({idx} : ℝ) / 256)) / (({j} : ℝ) / 256)⌋₊ = {a_fl} :=",
                f"      (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])",
                f"    have hv : Erdos708H97.maximizingVertex ((T - (1 + ({idx} : ℝ) / 256)) / (({j} : ℝ) / 256)) {r} = {v} := by",
                f"      unfold Erdos708H97.maximizingVertex",
                f"      exact (Nat.floor_eq_iff (by norm_num [T])).mpr (by norm_num [T])",
                f"    apply (epsilon8_le_moment (({j} : ℝ) / 256) (1 + ({idx} : ℝ) / 256) {r} (by rw [momentRange8, ha]; norm_num)).trans",
                f"    rw [momentBound8_eq_desc _ _ {r} {v} hv, show Nat.descFactorial {v} {r} = {desc} by decide,",
                f"      show epNum_256_{j}[{idx} - 1]?.getD 0 = {epNum[idx - 1]} by decide]",
                f"    norm_num [T, Hstar]",
            ])
        lines.append(
            f"private lemma rat_bound_256_{j} : ∀ r : ℕ, r ∈ range ((K40 {j} 256 * 256) / (40 * {j}) + 1) → "
            f"∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"(K40 {j} 256 * 256 - 40 * r * {j}) * {R_SCALE} ≤ "
            f"((ratTable_256_{j}[r]?.getD [])[d - 1]?.getD 0) * (K40 {j} 256 * (d + r * {j})) := by decide"
        )
        lines.append(
            f"private lemma gf_val_256_{j} : {lamN} * midGFTermNat {j} 256 ((K40 {j} 256 * 256) / (40 * {j})) "
            f"{xN} {xD} {pN} {pD} epNum_256_{j} ratTable_256_{j} * {bD} ≤ "
            f"{bN} * {lamD} * ({pD} - {pN}) ^ ((K40 {j} 256 * 256) / (40 * {j})) * {xN} ^ (256 + {j}) * {epDen} * {R_SCALE} := by decide"
        )
        lines.append(
            f"lemma bound_256_{j} (N : ℕ) : lamScale {j} 256 * scaleSumK8 {j} 256 N "
            f"(fun d => min (epsilon8 (({j} : ℝ) / 256) (1 + (d : ℝ) / 256)) (tailEpsilon8 (({j} : ℝ) / 256))) ≤ ({bN} : ℝ) / ({bD} : ℝ) := by"
        )
        lines.append(f"  have hlam0 : 0 ≤ lamScale {j} 256 := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(f"  have hlam_le : lamScale {j} 256 ≤ ({lamN} : ℝ) / ({lamD} : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(
            f"  exact numeric_midgf_scale_bound_nat {j} 256 {epDen} {R_SCALE} {bN} {bD} {lamN} {lamD} {xN} {xD} {pN} {pD} "
            f"(by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) "
            f"hlam0 hlam_le es_256_{j} es_nd_256_{j} es_eq_256_{j} p_ub_256_{j} ratTable_256_{j} epNum_256_{j} "
            f"eps_bound_256_{j} rat_bound_256_{j} gf_val_256_{j} N"
        )
        lines.append("")

    bounds_512 = {}
    a64_ub = Fraction(42, 10**90)
    lhs512 = a64_ub**8
    for j in range(8, 16):
        ex = exponents8(j, 512)
        val_log = (512.0 / j) * math.log10(float(a0))
        k_exp = int(math.ceil(-val_log)) + 4
        m_int = int(math.ceil(10 ** (val_log + k_exp)))
        qj = Fraction(m_int, 10**k_exp)
        while (qj**j) < lhs512:
            m_int += 1
            qj = Fraction(m_int, 10**k_exp)
        ej = Fraction(9 * j, 4096) * qj
        eps_list = [ej] * j
        epDen = 4096 * (10**k_exp)
        epNum = [9 * j * m_int] * j
        for n in epNum:
            assert Fraction(n, epDen) == ej

        ratTable = make_rat_table(j, 512, R_SCALE)
        rmax = (K40[512][j] * 512) // (40 * j)
        lam = lam_Q(j, 512)
        lamN, lamD = lam.numerator, lam.denominator

        best = None
        for xi in range(740, 920, 4):
            x = Fraction(xi, 1000)
            P_exact = sum(x**e for e in ex)
            pD = 10**6
            pN = (P_exact.numerator * pD + P_exact.denominator - 1) // P_exact.denominator
            if pN >= pD:
                continue
            xN, xD = x.numerator, x.denominator
            P = Fraction(pN, pD)
            val = lam * sum(
                ((1 - P) ** (-r))
                * sum((x ** (-(512 + d))) * ej * Fraction(ratTable[r][d - 1], R_SCALE) for d in range(1, j + 1))
                for r in range(rmax + 1)
            )
            if best is None or val < best[0]:
                best = (val, xN, xD, pN, pD)
        _, xN, xD, pN, pD = best

        mid_nat = (xD**512) * sum(
            (pD**r) * ((pD - pN) ** (rmax - r))
            * sum((xD**d) * (xN ** (j - d)) * epNum[d - 1] * ratTable[r][d - 1] for d in range(1, j + 1))
            for r in range(rmax + 1)
        )
        bD = 10**9
        den_nat = lamD * ((pD - pN) ** rmax) * (xN ** (512 + j)) * epDen * R_SCALE
        bN = ceil_div(lamN * mid_nat * bD, den_nat)
        bounds_512[j] = Fraction(bN, bD)

        lines.append(f"private def es_512_{j} : List ℕ := {ex}")
        lines.append(f"private def epNum_512_{j} : List ℕ := List.replicate {j} {9 * j * m_int}")
        lines.append(f"private def ratTable_512_{j} : List (List ℕ) := {ratTable}")
        lines.append(f"private lemma es_nd_512_{j} : es_512_{j}.Nodup := by decide")
        lines.append(f"private lemma es_eq_512_{j} : es_512_{j}.toFinset = exponentsFast8 {j} 512 := by decide")
        lines.append(
            f"private lemma p_ub_512_{j} : {pD} * (es_512_{j}.map (fun e => {xN} ^ e * {xD} ^ (512 - e))).sum ≤ {pN} * {xD} ^ 512 := by decide"
        )
        lines.append(f"private lemma te_512_{j} : tailEpsilon8 (({j} : ℝ) / 512) ≤ (({9 * j * m_int} : ℕ) : ℝ) / ({epDen} : ℝ) := by")
        lines.append(f"  have hpow : (a0 : ℝ) ^ ((512 : ℝ) / {j}) ≤ (({m_int} : ℝ) / ({10**k_exp} : ℝ)) := by")
        lines.append(f"    have hq0 : (0 : ℝ) ≤ (({m_int} : ℝ) / ({10**k_exp} : ℝ)) := by norm_num")
        lines.append(f"    have hle : ((a0 : ℝ) ^ ((512 : ℝ) / {j})) ^ {j} ≤ (({m_int} : ℝ) / ({10**k_exp} : ℝ)) ^ {j} := by")
        lines.append(f"      rw [← Real.rpow_natCast ((a0 : ℝ) ^ ((512 : ℝ) / {j})) {j}, ← Real.rpow_mul (by norm_num [a0])]")
        lines.append(f"      have hexp : ((512 : ℝ) / {j}) * (({j} : ℕ) : ℝ) = ((512 : ℕ) : ℝ) := by norm_num")
        lines.append(f"      rw [hexp, Real.rpow_natCast]")
        lines.append(f"      exact a0_512_le.trans (by norm_num)")
        lines.append(f"    exact le_of_pow_le_pow_left₀ (by decide) hq0 hle")
        lines.append(f"  unfold tailEpsilon8")
        lines.append(f"  have h1 : 1 / (({j} : ℝ) / 512) = (512 : ℝ) / {j} := by ring")
        lines.append(f"  rw [h1]")
        lines.append(f"  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 9 * (({j} : ℝ) / 512) / 8)")
        lines.append(f"  push_cast")
        lines.append(f"  linarith")
        lines.append(
            f"private lemma eps_bound_512_{j} : ∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"min (epsilon8 (({j} : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 (({j} : ℝ) / 512)) ≤ "
            f"((epNum_512_{j}[d - 1]?.getD 0 : ℕ) : ℝ) / ({epDen} : ℝ) := by"
        )
        lines.append("  intro d hd; obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd")
        lines.append(f"  have hget : epNum_512_{j}[d - 1]?.getD 0 = {9 * j * m_int} := by")
        lines.append(f"    interval_cases d <;> decide")
        lines.append("  rw [hget]")
        lines.append(f"  exact min_le_of_right_le te_512_{j}")
        lines.append(
            f"private lemma rat_bound_512_{j} : ∀ r : ℕ, r ∈ range ((K40 {j} 512 * 512) / (40 * {j}) + 1) → "
            f"∀ d : ℕ, d ∈ Icc 1 {j} → "
            f"(K40 {j} 512 * 512 - 40 * r * {j}) * {R_SCALE} ≤ "
            f"((ratTable_512_{j}[r]?.getD [])[d - 1]?.getD 0) * (K40 {j} 512 * (d + r * {j})) := by decide"
        )
        lines.append(
            f"private lemma gf_val_512_{j} : {lamN} * midGFTermNat {j} 512 ((K40 {j} 512 * 512) / (40 * {j})) "
            f"{xN} {xD} {pN} {pD} epNum_512_{j} ratTable_512_{j} * {bD} ≤ "
            f"{bN} * {lamD} * ({pD} - {pN}) ^ ((K40 {j} 512 * 512) / (40 * {j})) * {xN} ^ (512 + {j}) * {epDen} * {R_SCALE} := by decide"
        )
        lines.append(
            f"lemma bound_512_{j} (N : ℕ) : lamScale {j} 512 * scaleSumK8 {j} 512 N "
            f"(fun d => min (epsilon8 (({j} : ℝ) / 512) (1 + (d : ℝ) / 512)) (tailEpsilon8 (({j} : ℝ) / 512))) ≤ ({bN} : ℝ) / ({bD} : ℝ) := by"
        )
        lines.append(f"  have hlam0 : 0 ≤ lamScale {j} 512 := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(f"  have hlam_le : lamScale {j} 512 ≤ ({lamN} : ℝ) / ({lamD} : ℝ) := by norm_num [lamScale, KScale, K40, rho, Hstar]")
        lines.append(
            f"  simpa using numeric_midgf_scale_bound_nat {j} 512 {epDen} {R_SCALE} {bN} {bD} {lamN} {lamD} {xN} {xD} {pN} {pD} "
            f"(by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) "
            f"hlam0 hlam_le es_512_{j} es_nd_512_{j} es_eq_512_{j} p_ub_512_{j} ratTable_512_{j} epNum_512_{j} "
            f"eps_bound_512_{j} rat_bound_512_{j} gf_val_512_{j} N"
        )
        lines.append("")

    lines.append("end Erdos708H883Split.MidGFData")
    out_path = os.path.join(ROOT, "MidGFData.lean")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return bounds_256, bounds_512


if __name__ == "__main__":
    dp_totals = {}
    for L in [8, 16, 32, 64, 128]:
        sb, tot = emit_dp_file(L)
        dp_totals[L] = (sb, tot)
        print(f"Generated NumericL{L}.lean: sum={float(tot):.6f} ({tot})")
    b256, b512 = emit_midgf_file()
    s256 = sum(b256.values())
    s512 = sum(b512.values())
    grand_dp = sum(v[1] for v in dp_totals.values())
    print(f"Generated MidGFData.lean: L=256 sum={float(s256):.6f}, L=512 sum={float(s512):.6f}")
    print(f"TOTAL DP+MidGF = {float(grand_dp + s256 + s512):.6f} (+ tail < 0.001 => < {float(grand_dp + s256 + s512) + 0.001:.6f} < 1)")
