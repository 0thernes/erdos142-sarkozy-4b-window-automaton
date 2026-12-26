#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Standalone zero-float, zero-division (ast.Div-free) exact 2^160 verifier for
the Odd Composite Residue-Window Automaton Furstenberg-Sarkozy 4b World Record
(alpha = 758077208511 / 10^12 = 0.758077208511).

Uses ONLY Python standard library exact integer & Fraction arithmetic.
Run without -O (assertions are part of verification).
"""
import ast
import hashlib
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without Python -O; assertions are part of verification.")

S160 = 1 << 160


def ceil_div(a, b):
    assert isinstance(a, int) and isinstance(b, int) and b > 0
    return -(-a // b)


def unitlog(a, b):
    """For integers 0 < b <= a <= 2*b, return (lo, hi) with lo <= S160*log(a/b) <= hi."""
    assert b > 0 and b <= a <= 2 * b
    n, d = a - b, a + b
    lo = (S160 * n) // d
    hi = ceil_div(S160 * n, d)
    l = 0
    h = 0
    nn = n * n
    dd = d * d
    for j in range(60):
        k = 2 * j + 1
        l += lo // k
        h += ceil_div(hi, k)
        lo = (lo * nn) // dd
        hi = ceil_div(hi * nn, dd)
    return 2 * l, 2 * h + ceil_div(9 * hi, 4 * 121)


LOG2 = unitlog(2, 1)
_LOG_CACHE = {}


def logq(a, b):
    key = (a, b)
    if key in _LOG_CACHE:
        return _LOG_CACHE[key]
    assert isinstance(a, int) and isinstance(b, int) and a > 0 and b > 0
    aa, bb = a, b
    k = aa.bit_length() - bb.bit_length()
    if k >= 0:
        bb <<= k
    else:
        aa <<= -k
    if aa < bb:
        aa *= 2
        k -= 1
    l, h = unitlog(aa, bb)
    res = (l + k * LOG2[0], h + k * LOG2[1]) if k >= 0 else (l + k * LOG2[1], h + k * LOG2[0])
    _LOG_CACHE[key] = res
    return res


def exp_neg_lower(z):
    """Return integer <= S160 * exp(-z / S160) for integer z >= 0."""
    assert isinstance(z, int) and z >= 0
    k = 0
    while 2 * z > S160:
        z = ceil_div(z, 2)
        k += 1
    term = S160
    upper = S160
    for i in range(1, 50):
        term = ceil_div(term * z, S160 * i)
        upper += term
    term = ceil_div(term * z, S160 * 50)
    upper += ceil_div(102 * term, 101)
    for _ in range(k):
        upper = ceil_div(upper * upper, S160)
    return (S160 * S160) // upper


def power_lo(a, b, fnum, fden):
    """For integers 0 < a <= b and fnum >= 0, fden > 0, return integer <= S160*(a/b)^(fnum/fden)."""
    assert 0 < a <= b and fnum >= 0 and fden > 0
    l, _ = logq(a, b)
    z = ceil_div(-l * fnum, fden)
    return exp_neg_lower(z)


def ast_zero_float_audit(self_path):
    """Verify this script contains zero ast.Div nodes, zero float literals, and zero float() calls."""
    tree = ast.parse(self_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "ast.Div found in zero-float verifier!"
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal found: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call found!")
    return True


def verify_paley_chains(alpha_num, alpha_den, bud_num, bud_den):
    chains = {
        3: [0, 1],
        7: [0, 1, 2],
        11: [0, 1, 4, 5],
        31: [0, 1, 8, 5, 2, 9, 10],
        59: [0, 1, 28, 17, 22, 4, 26, 20, 29],
        103: [0, 1, 29, 92, 2, 61, 17, 30, 93, 18, 19],
    }
    supports = [2, 3, 5, 7, 11, 19, 23, 31, 43, 59, 103]
    assert len(set(supports)) == 11
    for p in supports:
        assert p >= 2 and all(p % d != 0 for d in range(2, p))
    c_num = 2 * alpha_num - alpha_den
    c_den = alpha_den
    assert c_num > 0
    margins = {}
    for p, ch in chains.items():
        qr = {(x * x) % p for x in range(1, p)}
        for i, x in enumerate(ch):
            for y in ch[i + 1 :]:
                assert (y - x) % p in qr and (x - y) % p not in qr
        # (1 - f_p) * log(t) > (2*alpha - 1) * log(p)
        lhs = (bud_den - bud_num[str(p)]) * c_den * logq(len(ch), 1)[0]
        rhs = bud_den * c_num * logq(p, 1)[1]
        assert lhs > rhs, f"Chain {p} failed"
        margins[str(p)] = (lhs - rhs) // (bud_den * c_den)
    return margins


def verify_215_automaton(c215, alpha_num, alpha_den, f215_num, bud_den, run_smoke=True):
    qr5 = {1, 4}
    qr43 = {(i * i) % 43 for i in range(1, 43)}
    S17 = [tuple(x) for x in c215["kernel_S17"]]
    assert len(S17) == 17 and len(set(S17)) == 17
    diff5 = []
    same5 = []
    for i in range(17):
        for j in range(17):
            if i == j:
                continue
            a5i, b43i = S17[i]
            a5j, b43j = S17[j]
            r5 = (a5i == a5j) or ((a5j - a5i) % 5 in qr5)
            r43 = (b43i == b43j) or ((b43j - b43i) % 43 in qr43)
            if r5 and r43:
                assert i < j, "S17 not strictly acyclic!"
                assert b43i != b43j, "S17 has same-mod-43 edge!"
                if a5i == a5j:
                    same5.append((i, j))
                else:
                    diff5.append((i, j))
    assert len(diff5) == 57 and len(same5) == 21
    K = c215["num_states"]
    Q = c215["denom"]
    W = c215["windows_num"]
    U = c215["scales_num"]
    TH = c215["shifts_num"]
    CM = c215["child_map"]
    assert K == 3 and Q > 0
    checks = 0
    for s in range(K):
        for r in range(5):
            lo, hi = W[s][r]
            assert 0 <= lo < hi <= Q
            checks += 1
        for ix in range(17):
            u, th, c = U[s][ix], TH[s][ix], CM[s][ix]
            a5 = S17[ix][0]
            assert 0 < u < Q and 0 <= th <= Q and 0 <= c < K
            for rc in range(5):
                assert th * Q + u * W[c][rc][0] >= W[s][a5][0] * Q
                assert th * Q + u * W[c][rc][1] <= W[s][a5][1] * Q
                checks += 2
        for i, j in diff5:
            ci, cj = CM[s][i], CM[s][j]
            for r1 in range(5):
                for r2 in range(5):
                    assert TH[s][i] * Q + U[s][i] * W[ci][r1][1] <= TH[s][j] * Q + U[s][j] * W[cj][r2][0]
                    checks += 1
        for i, j in same5:
            ci, cj = CM[s][i], CM[s][j]
            for r1 in range(5):
                for dr in (0, 1, 4):
                    r2 = (r1 + dr) % 5
                    assert TH[s][i] * Q + U[s][i] * W[ci][r1][1] <= TH[s][j] * Q + U[s][j] * W[cj][r2][0]
                    checks += 1
    assert checks == 5745

    # Exact 2^160 Perron growth rows & finite depth margin
    v_num = c215["perron_v_num"]
    v_den = c215["perron_v_den"]
    a_num = c215["growth_a_num"]
    a_den = c215["growth_a_den"]
    m215 = c215["explicit_depth_m"]
    assert len(v_num) == 3 and v_num[0] == v_den and min(v_num) > 0
    row_margins = []
    for s in range(3):
        lhs = 0
        for ix in range(17):
            lhs += power_lo(U[s][ix], Q, f215_num, bud_den) * v_num[CM[s][ix]]
        rhs = ceil_div(S160 * a_num * v_num[s], a_den)
        assert lhs > rhs, f"215 growth row {s} failed"
        row_margins.append(lhs - rhs)
    c_num = 2 * alpha_num - alpha_den
    c_den = alpha_den
    la = logq(a_num, a_den)[0]
    u215 = logq(215, 1)[1]
    assert la * c_den > c_num * u215
    gap = (la * c_den - c_num * u215) // c_den
    # Exact c_init = min_s (width(W[s][0])/Q) / (v_num[s]/v_den)
    c_init = min(F(W[s][0][1] - W[s][0][0], Q) * F(v_den, v_num[s]) for s in range(3))
    lc = logq(c_init.numerator, c_init.denominator)[0]
    dm = (lc * c_den + (m215 - 1) * la * c_den - c_num * m215 * u215) // c_den
    assert dm > 0

    smoke_stats = None
    if run_smoke:
        def build(s, depth):
            if depth == 1:
                a5, b43 = S17[0]
                return [((a5,), (b43,), F(W[s][a5][0], Q), F(W[s][a5][1], Q))]
            res = []
            for ix, (a5, b43) in enumerate(S17):
                c = CM[s][ix]
                u = F(U[s][ix], Q)
                th = F(TH[s][ix], Q)
                for w5, w43, lo, hi in build(c, depth - 1):
                    res.append(((a5,) + w5, (b43,) + w43, th + u * lo, th + u * hi))
            return res

        def rel_w(a, b, p, qr):
            for x, y in zip(a, b):
                if x != y:
                    return ((y - x) % p) in qr
            return True

        pairs = 0
        edges = 0
        for s in range(3):
            alph = build(s, 3)
            assert len(alph) == 289
            seen = set()
            for w5, w43, lo, hi in alph:
                assert (w5, w43) not in seen
                seen.add((w5, w43))
                assert F(W[s][w5[0]][0], Q) <= lo < hi <= F(W[s][w5[0]][1], Q)
            for i in range(len(alph)):
                w5i, w43i, _, hii = alph[i]
                for j in range(len(alph)):
                    if i == j:
                        continue
                    w5j, w43j, loj, _ = alph[j]
                    pairs += 1
                    if rel_w(w5i, w5j, 5, qr5) and rel_w(w43i, w43j, 43, qr43):
                        assert hii <= loj
                        edges += 1
        smoke_stats = {"depth": 3, "ordered_pairs": pairs, "directed_edges": edges}

    return {"geometry_checks": checks, "min_row_margin": min(row_margins), "log_gap": gap, "depth_m": m215, "depth_margin": dm, "smoke": smoke_stats}


def verify_437_automaton(c437, alpha_num, alpha_den, f437_num, bud_den, run_smoke=True):
    pts = c437["points"]
    N = len(pts)
    assert N == 3645
    w19 = [tuple(p[0]) for p in pts]
    w23 = [tuple(p[1]) for p in pts]
    assert len(set(zip(w19, w23))) == N
    qr19 = {(i * i) % 19 for i in range(1, 19)}
    qr23 = {(i * i) % 23 for i in range(1, 23)}
    Qw = c437["window_denom"]
    Qb = c437["branch_denom"]
    W19 = {int(k): v for k, v in c437["windows_19_num"].items()}
    P19 = c437["pareto_19_num"]
    U = c437["scales_num"]
    TH = c437["shifts_num"]
    assert len(U) == N and len(TH) == N
    d19_vals = sorted(set(w[0] for w in w19))
    assert sorted(W19.keys()) == d19_vals
    for d in d19_vals:
        assert 0 <= W19[d][0] < W19[d][1] <= Qw
    # Verify Pareto dominance across all 36 QR-or-equal pairs
    for d1 in d19_vals:
        for d2 in d19_vals:
            if d1 == d2 or ((d2 - d1) % 19) in qr19:
                assert any(ph >= W19[d1][1] and pl <= W19[d2][0] for ph, pl in P19)

    def prefix_bitsets(words, p, qr):
        depth = len(words[0])
        G = {}
        for idx, w in enumerate(words):
            bit = 1 << idx
            for k in range(depth + 1):
                pref = w[:k]
                G[pref] = G.get(pref, 0) | bit
        strict_in = [0] * N
        eq_in = [0] * N
        for idx, w in enumerate(words):
            eq_in[idx] = G[w] & ~(1 << idx)
            m = 0
            for k in range(depth):
                pref = w[:k]
                bk = w[k]
                for q in qr:
                    cand = pref + ((bk - q) % p,)
                    if cand in G:
                        m |= G[cand]
            strict_in[idx] = m
        return strict_in, eq_in

    s19_in, e19_in = prefix_bitsets(w19, 19, qr19)
    s23_in, e23_in = prefix_bitsets(w23, 23, qr23)
    hard_edges = 0
    s19_edges = 0
    s19_lists = [[] for _ in range(N)]
    for j in range(N):
        d = w19[j][0]
        assert 0 < U[j] < Qb and 0 <= TH[j] <= Qb
        assert TH[j] * Qw >= W19[d][0] * Qb
        assert (TH[j] + U[j]) * Qw <= W19[d][1] * Qb
        h_mask = (s19_in[j] & s23_in[j]) | (s19_in[j] & e23_in[j])
        s19_mask = e19_in[j] & s23_in[j]
        assert (h_mask | s19_mask) < (1 << j), f"Backwards edge at {j}!"
        m = h_mask
        while m:
            b = m & -m
            m ^= b
            i = b.bit_length() - 1
            assert TH[i] + U[i] <= TH[j]
            hard_edges += 1
        m = s19_mask
        while m:
            b = m & -m
            m ^= b
            i = b.bit_length() - 1
            s19_lists[j].append(i)
            for ph, pl in P19:
                assert TH[i] * Qw + ph * U[i] <= TH[j] * Qw + pl * U[j]
            s19_edges += 1
    assert hard_edges + s19_edges == 2702580

    # Exact 2^160 moment & finite depth check
    Z_lo = sum(power_lo(U[i], Qb, f437_num, bud_den) for i in range(N))
    lz = logq(Z_lo, S160)[0]
    u437 = logq(19 ** 3 * 23 ** 2, 1)[1]
    c_num = 2 * alpha_num - alpha_den
    c_den = alpha_den
    assert lz * c_den > c_num * u437
    gap = (lz * c_den - c_num * u437) // c_den
    d0 = w19[0][0]
    c_init = F(W19[d0][1] - W19[d0][0], Qw)
    lc = logq(c_init.numerator, c_init.denominator)[0]
    m437 = c437["explicit_depth_m"]
    dm = (lc * c_den + (m437 - 1) * lz * c_den - c_num * m437 * u437) // c_den
    assert dm > 0

    smoke_stats = None
    if run_smoke:
        by_d = defaultdict(list)
        for idx in range(N):
            by_d[w19[idx][0]].append(idx)
        sub1 = [by_d[d][0] for d in d19_vals]
        A1 = [(w19[i], w23[i], F(TH[i], Qb), F(TH[i] + U[i], Qb)) for i in sub1]
        outer_set = set()
        for j in range(N):
            if s19_lists[j] and len(outer_set) < 60:
                outer_set.add(j)
                outer_set.add(s19_lists[j][0])
        outer = sorted(outer_set)[:60]
        A2 = []
        for ox in outer:
            u = F(U[ox], Qb)
            th = F(TH[ox], Qb)
            for w1, w2, lo, hi in A1:
                A2.append((w19[ox] + w1, w23[ox] + w2, th + u * lo, th + u * hi))

        def rel_w(a, b, p, qr):
            for x, y in zip(a, b):
                if x != y:
                    return ((y - x) % p) in qr
            return True

        pairs = 0
        edges = 0
        s19_cross = 0
        for i in range(len(A2)):
            a1, a2, _, hii = A2[i]
            for j in range(len(A2)):
                if i == j:
                    continue
                b1, b2, loj, _ = A2[j]
                pairs += 1
                if rel_w(a1, b1, 19, qr19) and rel_w(a2, b2, 23, qr23):
                    assert hii <= loj
                    edges += 1
                    if a1[:3] == b1[:3] and a2[:2] != b2[:2]:
                        s19_cross += 1
        smoke_stats = {"words": len(A2), "ordered_pairs": pairs, "directed_edges": edges, "cross_block_same19_edges": s19_cross}

    return {"hard_edges": hard_edges, "same19_edges": s19_edges, "Z_lo": Z_lo, "log_gap": gap, "depth_m": m437, "depth_margin": dm, "smoke": smoke_stats}


def verify_binary(leaves, alpha_num, alpha_den, fbin_num, bud_den, n_bin, expected_buckets=None):
    assert len(leaves) == 392
    edges = 0
    for i, (k, r, a, b, w, z) in enumerate(leaves):
        ai, wi = F(a, b), F(w, z)
        assert 1 <= k <= 28 and 0 <= r < 2 * (4 ** k) and 0 <= ai < ai + wi <= 1 and wi < 1
        for j, (l, s, c, e, _, _) in enumerate(leaves):
            if i == j:
                continue
            m = min(k, l)
            h = (s - r) % (2 * (4 ** m))
            if h % (4 ** m) == 0:
                raise ValueError("binary prefix collision")
            val = 0
            while h % 2 == 0:
                h //= 2
                val += 1
            if val % 2 == 0 and h % 8 == 1:
                if ai + wi > F(c, e):
                    raise ValueError("binary precedence violation")
                edges += 1
    assert edges == 49061
    bsum = 0
    buckets = defaultdict(int)
    for k, _, _, _, w, z in leaves:
        lw = logq(w, z)[0]
        exponent = ceil_div(-lw * fbin_num, bud_den) + ceil_div(2 * (k + 1) * LOG2[1] * alpha_num, alpha_den)
        v = 2 * exp_neg_lower(exponent)
        buckets[k + 1] += v
        bsum += v
    if bsum <= S160:
        raise ValueError("binary mass <= 2^160")
    if expected_buckets is not None:
        assert [[k, buckets[k]] for k in sorted(buckets)] == expected_buckets
    surplus = bsum - S160
    Lmax = max(buckets)
    assert (n_bin - 29) ** 30 * (surplus ** 30) > (Lmax * n_bin + 1) * factorial(30) * (S160 ** 30)
    return {"edges": edges, "surplus_scaled": surplus, "n_bin": n_bin, "Lmax": Lmax}


def run_negative_controls(c215, c437, bin_leaves, mc):
    from copy import deepcopy
    a_num, a_den = mc["alpha"]
    b_den = mc["budget_den"]
    bud = mc["budgets_num"]
    n_bin = mc["binary_n"]
    passed = 0

    # Control 1: Raised alpha fails budget surplus
    bad_a = a_num + 1000
    assert not (sum(bud.values()) * a_den > bad_a * b_den)
    passed += 1

    # Control 2: Corrupted (5,43) window fails geometry
    bad215 = deepcopy(c215)
    bad215["windows_num"][1][4][1] = c215["denom"]
    try:
        verify_215_automaton(bad215, a_num, a_den, bud["5,43"], b_den, run_smoke=False)
    except AssertionError:
        passed += 1
    else:
        raise AssertionError("Tampered (5,43) window was accepted!")

    # Control 3: Corrupted (19,23) scale fails geometry
    bad437 = deepcopy(c437)
    bad437["scales_num"][0] += 10 ** 9
    try:
        verify_437_automaton(bad437, a_num, a_den, bud["19,23"], b_den, run_smoke=False)
    except AssertionError:
        passed += 1
    else:
        raise AssertionError("Tampered (19,23) scale was accepted!")

    # Control 4: Duplicate binary leaf fails prefix-freeness
    badbin = deepcopy(bin_leaves)
    badbin[1] = badbin[0]
    try:
        verify_binary(badbin, a_num, a_den, bud["binary"], b_den, n_bin)
    except ValueError:
        passed += 1
    else:
        raise AssertionError("Duplicate binary leaf was accepted!")

    # Control 5: Inflated (5,43) budget fails 2^160 Perron growth row
    try:
        verify_215_automaton(c215, a_num, a_den, bud["5,43"] + 10 ** 12, b_den, run_smoke=False)
    except AssertionError:
        passed += 1
    else:
        raise AssertionError("Inflated (5,43) budget was accepted!")

    assert passed == 5
    return passed


def main():
    self_path = Path(__file__).resolve()
    root = self_path.parents[1]
    assert ast_zero_float_audit(self_path)
    mc = json.loads(root.joinpath("data", "world_record_cert.json").read_text(encoding="utf-8"))
    for key, (rel, sha) in mc["files"].items():
        raw = root.joinpath(rel).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == sha, f"SHA-256 mismatch for {rel}"
    c215 = json.loads(root.joinpath(mc["files"]["cert_215"][0]).read_text(encoding="utf-8"))
    c437 = json.loads(root.joinpath(mc["files"]["cert_437"][0]).read_text(encoding="utf-8"))
    bin_leaves = json.loads(root.joinpath(mc["files"]["binary"][0]).read_text(encoding="utf-8"))

    a_num, a_den = mc["alpha"]
    b_den = mc["budget_den"]
    bud = mc["budgets_num"]
    assert set(bud.keys()) == {"3", "7", "11", "31", "59", "103", "5,43", "19,23", "binary"}
    assert sum(bud.values()) * a_den > a_num * b_den
    assert a_num * 1000000000000 > 758076596813 * a_den

    m_chains = verify_paley_chains(a_num, a_den, bud, b_den)
    r215 = verify_215_automaton(c215, a_num, a_den, bud["5,43"], b_den, run_smoke=True)
    r437 = verify_437_automaton(c437, a_num, a_den, bud["19,23"], b_den, run_smoke=True)
    rbin = verify_binary(bin_leaves, a_num, a_den, bud["binary"], b_den, mc["binary_n"], mc["binary_buckets_2pow160"])
    neg = run_negative_controls(c215, c437, bin_leaves, mc)

    report = {
        "status": "PASS",
        "ast_zero_float_zero_div": True,
        "alpha_num": a_num,
        "alpha_den": a_den,
        "alpha_decimal": mc["alpha_decimal"],
        "budget_surplus_over_1e15": sum(bud.values()) - a_num * (b_den // a_den),
        "paley_chain_margins_2pow160": m_chains,
        "automaton_215": r215,
        "automaton_437": r437,
        "binary_return_d28": rbin,
        "negative_controls_passed": neg,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
