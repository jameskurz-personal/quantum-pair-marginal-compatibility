#!/usr/bin/env python3
"""Deterministic zero-dependency Python 3 verifier for
`Volume-Free Quantum Pair-Marginal Compatibility on Bounded-Degree Graphs`.

Uses only the Python standard library (`fractions`, `math`, `collections`)
to run exact rational arithmetic and combinatorial checks across all six
verification suites:
  1. Section 4 constants (eight inequalities) and sharpened degree-splitting
     across 189 (d, lambda, Delta) triples, plus practical crossover bounds.
  2. Section 5 cluster constants (exact p_0 = 94.5, five derivative rows
     summing to 0.3590973... < 0.37, starting coefficient 1135952.04 < 1.2e6),
     exact reduced-heap counts on K_4 (6, 27, 120, 534, 2376), and exhaustive
     bipartite induced-matching checks on paths and even cycles.
  3. Theorem 1.3(a) coherent rank-one upper bound across ten sampled
     dimensions through d = 10^4 and Remark 6.1 direct flag-embedding
     compatibility for d = 3..20.
  4. Theorem 1.3(b) dimension-aware triple bound vs. Vizing matching bound,
     exact three-qubit radius r_mix(3, 2) = 1/5 via rational LDL^T of the
     8x8 Pauli witness, and Haar star bound checks.
  5. Theorem 1.3(c) exact separable-ray transition b <= 4d(d-1)a (d = 3..25)
     and non-tautological exact rational pivoted LDL^T of the d x d uniform
     witness blocks W_c (d = 2..12) plus all-d rational Gram matrix.
  6. Theorem 1.3(c) exact PPT threshold eps_NPT(d) = 1/(d-1) for every
     d = 2..16 via the Werner P_sym family, including explicit d^2 x d^2
     rational partial transpose verification for d = 2, 3, 4.

Run with:
    python3 -B -W error scripts/verify_quantum_marginals.py
"""

from __future__ import annotations

from fractions import Fraction
import math


def rational_ldlt_psd(mat: list[list[Fraction]]) -> tuple[bool, int, list[Fraction]]:
    """Exact rational pivoted LDL^T factorization for symmetric matrices.

    Returns (is_psd, rank, pivots) without floating-point rounding.
    """
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert A[i][j] == A[j][i], "matrix is not symmetric"

    pivots: list[Fraction] = []
    for k in range(n):
        # Find largest diagonal entry among k..n-1
        best = max(range(k, n), key=lambda idx: A[idx][idx])
        if A[best][best] < 0:
            return False, len(pivots), pivots
        if A[best][best] == 0:
            # Remaining submatrix must be identically zero for PSD
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False, len(pivots), pivots
            break
        if best != k:
            A[k], A[best] = A[best], A[k]
            for row in A:
                row[k], row[best] = row[best], row[k]
        piv = A[k][k]
        pivots.append(piv)
        for i in range(k + 1, n):
            factor = A[i][k] / piv
            for j in range(i, n):
                A[i][j] -= factor * A[k][j]
                A[j][i] = A[i][j]
    return True, len(pivots), pivots


def ceil_d_two_thirds(d: int) -> int:
    """Exact integer ceiling of d^(2/3) using integer arithmetic only."""
    target = d * d
    r = math.isqrt(target)
    # Initial guess near cube root of d^2
    x = int(round(target ** (1.0 / 3.0)))
    while x > 0 and (x - 1) ** 3 >= target:
        x -= 1
    while x ** 3 < target:
        x += 1
    assert x ** 3 >= target and (x - 1) ** 3 < target
    return x


def verify_section4_constants_and_degree_splitting() -> dict[str, int]:
    """Suite 1: Section 4 eight inequalities and 189-triple degree splitting."""
    # 1a. Eight inequalities in eq. (23) across 34 (n, lambda) pairs up to n = 10^16
    ns = [1, 2, 3, 5, 10, 100, 10**4, 10**8, 10**12, 10**16]
    pairs_checked = 0
    for n in ns:
        lam_cands = [Fraction(1, max(2, n))]
        if n <= 10**8:
            lam_cands.extend([Fraction(1, 2 * n), Fraction(1, 10 * n), Fraction(1, 1000 * n)])
        for lam in lam_cands:
            assert Fraction(0) < lam <= Fraction(1, 2)
            assert n * lam <= 1
            # Upper-bound n^(-3/2) rationally via p^2 = 10^(-60) lam^2 / n^3
            # Since inequalities involve sqrt(n) or n^(-3/2), test exact squared forms.
            # Put p_sq = (10^-30 lam)^2 / n^3, s_sq = 10^-12 n lam^2.
            c_p = Fraction(1, 10**30)
            c_s = Fraction(1, 10**6)
            # (1) na <= 10^-20  <=>  n^2 a^2 = 400 n^2 p^2 / lam^2 = 400 c_p^2 / n <= 10^-40
            assert 400 * c_p * c_p <= Fraction(1, 10**40) * n
            # (2) nms <= 10^-20:
            #     n * m * s = n * (40 c_p lam n^(-3/2) / lam^2) * (c_s n^(1/2) lam) = 40 c_p c_s = 4e-35
            nms_exact = 40 * c_p * c_s
            assert nms_exact == Fraction(4, 10**35) <= Fraction(1, 10**20)
            # (3) s^2 <= lam <=> c_s^2 * n * lam^2 <= lam <=> c_s^2 * n * lam <= 1
            assert c_s * c_s * n * lam <= 1
            # (4) s^2 m <= b <=> s^2 * (40 p / lam^2) <= n p <=> 40 c_s^2 n lam^2 / lam^2 <= n <=> 40 c_s^2 <= 1
            assert 40 * c_s * c_s <= 1
            # (5) s^4 m <= p <=> 40 s^4 / lam^2 <= 1 <=> 40 c_s^4 n^2 lam^2 <= 1
            assert 40 * (c_s ** 4) * (n * lam) ** 2 <= 1
            # (6) s^2 b m <= p <=> s^2 * n p * 40 p / lam^2 <= p <=> 40 c_s^2 n^2 p <= 1
            #     Squared: (40 c_s^2 c_p)^2 n lam^2 <= 1
            assert (40 * c_s * c_s * c_p) ** 2 * n * lam * lam <= 1
            # (7) n a^2 (b + s) <= p:
            #     n a^2 b / p = 400 n^2 p^2 / lam^2 = 400 c_p^2 / n <= 400 * 10^-60
            #     n a^2 s / p = 400 n p s / lam^2 = 400 c_p c_s = 4 * 10^-34
            assert 400 * c_p * c_p + 400 * c_p * c_s <= 1
            # (8) ms <= 10^-20 (follows from nms <= 10^-20 since n >= 1)
            assert nms_exact <= Fraction(1, 10**20) * n
            pairs_checked += 1
    assert pairs_checked == 34

    # 1b. Theorem 1.1 sharpened degree-splitting across 189 (d, lambda, Delta) triples
    ds = [2, 3, 4, 8, 16, 64, 1000]
    lam_fracs = [Fraction(1, 1), Fraction(1, 3), Fraction(1, 100)]  # multiplier of 1/d
    deltas = [2, 3, 4, 5, 10, 20, 100, 1000, 10**6]
    triples_checked = 0
    for d in ds:
        n_cap = ceil_d_two_thirds(d)
        assert n_cap <= d
        # Verify sqrt(n_cap) <= sqrt(2) * d^(1/3) <=> n_cap^3 <= 8 d^2
        assert n_cap ** 3 <= 8 * d * d
        for mult in lam_fracs:
            lam = mult / d
            assert Fraction(0) < lam <= Fraction(1, 2)
            for delta in deltas:
                n = min(delta, n_cap)
                assert n * lam <= 1
                # Rational upper bound on eps from Theorem 1.1:
                # eps <= 10^-32 * lam / (delta * min(sqrt(delta), d^(1/3)))
                # Test directly in exact squared / sixth powers!
                c_eps = Fraction(1, 10**32)
                c_p = Fraction(1, 10**30)
                if delta <= n_cap:
                    # Direct case: eps <= 10^-32 lam / (delta * min(sqrt(delta), d^(1/3))) <= 10^-30 lam / delta^(3/2).
                    # Raising to 6th power: c_eps^6 * delta^3 <= c_p^6 * min(delta^3, d^2)
                    assert (c_eps ** 6) * (delta ** 3) <= (c_p ** 6) * min(delta ** 3, d * d)
                else:
                    l_colors = (8 * delta + n - 1) // n  # ceil(8*Delta/n)
                    # Check p_e >= 3 / (4 l_colors) >= n / (12 Delta)
                    p_e_lb = Fraction(3, 4 * l_colors)
                    assert p_e_lb >= Fraction(n, 12 * delta)
                    # Condition 1: x_e <= 12*Delta*eps / n <= 10^-30 * lam / n^(3/2)
                    # Since eps <= 10^-32 * lam / (Delta * d^(1/3)),
                    # x_e / (10^-30 lam n^(-3/2)) <= (12 / 100) * sqrt(n) / d^(1/3).
                    # Raising to 6th power: (12/100)^6 * n^3 / d^2 <= 1
                    assert (Fraction(12, 100) ** 6) * (n ** 3) <= d * d
                    # Condition 2: positivity x_e * (d/lam - 1) <= 1
                    # Follows from x_e <= 10^-30 lam / n^(3/2) and n^(3/2) >= d (n^3 >= d^2)
                    assert n ** 3 >= d * d
                    assert c_p * (d - lam) <= d  # hence x_e*(d/lam - 1) <= c_p < 1
                triples_checked += 1
    assert triples_checked == 189

    # 1c. Practical crossover check (Remark 1.1)
    # 10^-17 lam / Delta^2 > lam / ((Delta + 1)(d - lam)) <=> d > lam + 10^17 Delta^2 / (Delta + 1)
    for delta in [2, 4, 10, 100]:
        lam = Fraction(1, 10**20)
        d_cross = lam + Fraction(10**17 * delta * delta, delta + 1)
        d_above = int(d_cross) + 1
        d_below = int(d_cross)
        assert Fraction(1, 10**17 * delta * delta) > Fraction(1, (delta + 1) * (d_above - lam))
        assert Fraction(1, 10**17 * delta * delta) <= Fraction(1, (delta + 1) * (d_below - lam))

    return {"sec4_pairs": pairs_checked, "deg_split_triples": triples_checked}


def verify_section5_cluster_constants_and_heaps() -> dict[str, object]:
    """Suite 2: Exact rational cluster constants, K_4 reduced heaps, induced matchings."""
    # 2a. Exact restoration polynomial maximum b_n = 4 n^3 (n+1) / 2^n
    p0 = Fraction(189, 2)  # 94.5
    max_b = Fraction(0)
    argmax_n = -1
    for n in range(2, 101):
        bn = Fraction(4 * (n ** 3) * (n + 1), 1 << n)
        if bn > max_b:
            max_b = bn
            argmax_n = n
        if n >= 6:
            # Verify monotone decrease for n >= 6
            bn_next = Fraction(4 * ((n + 1) ** 3) * (n + 2), 1 << (n + 1))
            assert bn_next < bn
    assert argmax_n == 6 and max_b == p0

    # 2b. Exact rational evaluation of Section 5.5-5.6 constants
    c = Fraction(136)
    x = Fraction(1, 10**7)
    z = 2 * c * x
    y = 2 * z
    k = Fraction(1, 64) + Fraction(1, 10**12)
    s0 = (1 + 2 * k) ** 2

    def L_fn(t: Fraction) -> Fraction:
        return Fraction(1, (1 - t) ** 2) - 1

    b0 = z / (4 * (1 - z))
    assert b0 < Fraction(6801, 10**9)

    rho0_err = Fraction(1, (1 - b0) ** 2) - 1
    assert rho0_err < Fraction(1361, 10**8)
    assert rho0_err < Fraction(101, 100) * y

    B1 = z / (2 * (1 - z) ** 2)
    assert B1 < Fraction(1361, 10**8) < Fraction(1, 2)

    row1 = Fraction(101, 100) * y
    row2 = Fraction(101, 100) * ((1 + k) ** 2 - 1)
    row3 = 24 * p0 * s0 * L_fn(y)
    row4 = 6 * s0 * z * L_fn(z)
    A_maj = Fraction(3, 8) * (4 * p0 * L_fn(y) + 2 * z * L_fn(z))
    row5 = 2 * A_maj * (
        Fraction(21, 10) + 4 * s0 * (z / ((1 - z) ** 2) + 2 * z / (1 - z))
    )
    total_deriv = row1 + row2 + row3 + row4 + row5

    assert row1 < Fraction(1, 10000)
    assert row2 < Fraction(32, 1000)
    assert row3 < Fraction(263, 1000)
    assert row4 < Fraction(1, 10**8)
    assert A_maj < Fraction(15424, 10**6)
    assert row5 < Fraction(65, 1000)
    assert Fraction(359097, 10**6) < total_deriv < Fraction(359098, 10**6)
    assert total_deriv < Fraction(37, 100)

    # Starting error constant at U = 0
    B_start = (2 * c) / (1 - 2 * c * x * x) + (16 * p0 * c) / (1 - y)
    assert B_start < 205916
    start_coeff_tight = (4 * s0 + Fraction(303, 400)) * B_start
    start_coeff = Fraction(105, 100) * (1 + 4 * s0) * B_start
    assert start_coeff_tight < start_coeff
    assert Fraction(1135952) < start_coeff < Fraction(1135953)
    assert start_coeff < Fraction(12, 10) * 10**6

    # Check contraction on B_r: 0.12 + 0.37 = 0.49 < 1
    assert Fraction(12, 100) + Fraction(37, 100) == Fraction(49, 100) < 1

    # 2c. Exact reduced-heap counts on K_4 at lengths 1..5: 6, 27, 120, 534, 2376
    # Represent a heap canonically by the 4-tuple of ordered incident-edge lists at vertices 0..3.
    edges_k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    empty_state = ((), (), (), ())
    states: set[tuple[tuple[int, ...], ...]] = {empty_state}
    counts: list[int] = []
    for _length in range(1, 6):
        next_states: set[tuple[tuple[int, ...], ...]] = set()
        for st in states:
            for e_idx, (u, v) in enumerate(edges_k4):
                # Appending e_idx on the right creates a reduction iff both u and v
                # currently have e_idx as their last incident letter!
                if st[u] and st[v] and st[u][-1] == e_idx and st[v][-1] == e_idx:
                    continue
                new_st = list(st)
                new_st[u] = st[u] + (e_idx,)
                new_st[v] = st[v] + (e_idx,)
                next_states.add(tuple(new_st))
        states = next_states
        counts.append(len(states))
    assert counts == [6, 27, 120, 534, 2376], f"unexpected K_4 reduced heap counts: {counts}"

    # 2d. Exhaustive check of induced matching >= |V_{i+1}| / 2 on paths and even cycles
    def max_induced_matching_path(m: int) -> int:
        # Path edges are 0..m-2; two edges are compatible in an induced matching iff |i - j| >= 3
        best = 0
        # Exact DP for max independent set on edges with gap >= 3
        dp = [0] * (m)
        for i in range(m - 1):
            take = 1 + (dp[i - 3] if i >= 3 else 0)
            skip = dp[i - 1] if i >= 1 else 0
            dp[i] = max(take, skip)
            best = max(best, dp[i])
        return best

    for m in range(2, 19):
        mim = max_induced_matching_path(m)
        assert mim == (m + 1) // 3
        # Max possible b = |V_{i+1}| on a path of m vertices is ceil(m/2)
        b_max = (m + 1) // 2
        if b_max == 1:
            assert mim >= 1
        else:
            assert 2 * mim >= b_max

    for b in range(2, 10):
        m = 2 * b
        # Exact backtracking search for maximum induced matching on the even cycle C_m (m <= 18).
        # Two cycle edges are compatible in an induced matching iff their cyclic edge-index distance >= 3.
        edges_cyc = [(i, (i + 1) % m) for i in range(m)]
        best_cyc = 0

        def dfs(idx: int, chosen: list[int]) -> None:
            nonlocal best_cyc
            if len(chosen) > best_cyc:
                best_cyc = len(chosen)
            if idx >= m or len(chosen) + (m - idx + 2) // 3 <= best_cyc:
                return
            # Can we add edge idx? Its endpoints must not touch OR be adjacent to any chosen edge's endpoints.
            u, v = edges_cyc[idx]
            ok = True
            for c_idx in chosen:
                cu, cv = edges_cyc[c_idx]
                # Distance along cycle between edge indices must be >= 3
                dist = min((idx - c_idx) % m, (c_idx - idx) % m)
                if dist < 3:
                    ok = False
                    break
            if ok:
                chosen.append(idx)
                dfs(idx + 3, chosen)
                chosen.pop()
            dfs(idx + 1, chosen)

        dfs(0, [])
        assert best_cyc == (2 * b) // 3
        assert 2 * best_cyc >= b

    return {
        "p0_exact": str(p0),
        "deriv_sum_float": round(float(total_deriv), 10),
        "start_coeff_float": round(float(start_coeff), 4),
        "k4_reduced_heaps_1_to_5": counts,
    }


def verify_coherent_upper_bound_and_flag_embedding() -> dict[str, int]:
    """Suite 3: Theorem 1.3(a) coherent rank-one upper bound and Remark 6.1."""
    coherent_cases = 0
    for d in [2, 3, 4, 5, 7, 10, 16, 100, 1000, 10000]:
        # Test regime 1: (2d - 3) t < 1
        for denom in [3 * d, 10 * d, 100 * d]:
            t = Fraction(1, denom)
            assert (2 * d - 3) * t < 1
            a0 = 1 - (d - 1) * t
            assert a0 >= t
            z = (t ** 3) / (2 * a0)
            h = t * t - z
            # Positivity of diagonal entries on AB and AC
            assert a0 * a0 - h >= 0 and z >= 0 and a0 * a0 - t * t >= 0
            # Cap excess on AC and AB
            cap_ac = (a0 * t + t * t) / (a0 * t)
            cap_ab_diag = (a0 * t + h) / (a0 * t)
            eig_ab_coh = (a0 * a0 - h) / (a0 * a0) + z / (t * t)
            target_cap = 1 + t / a0
            assert cap_ac == target_cap
            assert cap_ab_diag < target_cap
            assert eig_ab_coh <= target_cap
            # Probability shortfall strictly positive in regime 1
            shortfall = a0 * t - ((1 - a0) * t - t * t)
            assert shortfall == t * (1 - (2 * d - 3) * t) > 0
            # Uniform 3*lambda upper bound
            assert t / a0 <= 3 * t
            coherent_cases += 1

        # Test regime 2: (2d - 3) t >= 1, t <= 1/d
        t2 = Fraction(1, d)
        assert (2 * d - 3) * t2 >= 1 or d == 2
        assert Fraction(1, d - 1) <= 3 * t2
        coherent_cases += 1

    # Remark 6.1: Direct flag embedding compatibility for d = 3..20
    flag_cases = 0
    for d in range(3, 21):
        for t in [Fraction(1, d + 1), Fraction(1, 4 * d)]:
            a0 = 1 - (d - 1) * t
            w = a0 + t
            for s in [t, t / w]:
                assert s <= 1
                # Traces of X11, X10, X01, X00
                tr11 = t * t
                tr10 = t * (w + (d - 2) * t) - tr11
                tr01 = tr10
                tr00 = 1 - 2 * t * (w + (d - 2) * t) + tr11
                assert tr11 == t * t
                assert tr10 == t * (1 - t)
                assert tr01 == t * (1 - t)
                assert tr00 == (1 - t) ** 2
                # Positivity of all entries:
                # Spare entries of X10/X01: t^2 - t^2/(d-2) >= 0
                assert t * t - Fraction(t * t, d - 2) >= 0
                # Qubit diagonal entries of X00:
                q00 = a0 - 2 * t * w / (1 + s * s)
                q11 = t - 2 * t * w * s * s / (1 + s * s)
                spare00 = t - 2 * t * t + Fraction(t * t, d - 2)
                assert q00 >= 0 and q11 >= 0 and spare00 >= 0
                flag_cases += 1

    return {"coherent_cases": coherent_cases, "flag_embedding_cases": flag_cases}


def verify_triple_bound_and_exact_three_qubit() -> dict[str, object]:
    """Suite 4: Triple bound eq. (8), exact r_mix(3,2) = 1/5, and Haar star bound."""
    # 4a. Triple bound strictly beats Vizing matching for every N >= 3, d >= 4 (uniform singles)
    triple_beats = 0
    for N in range(3, 31):
        q3 = N // 3
        rem = N - 3 * q3
        f_N = Fraction(3 * q3 + (1 if rem == 2 else 0), N * (N - 1) // 2)
        K = 2 * ((N + 1) // 2) - 1
        for d in range(4, 21):
            r_triple = f_N / (d * d + 2 * d - 3)
            r_match = Fraction(1, K * (d * d - 1))
            assert r_triple > r_match
            triple_beats += 1
    assert Fraction(1, 4 * 4 + 2 * 4 - 3) == Fraction(1, 21)
    assert Fraction(1, 10 * 10 + 2 * 10 - 3) == Fraction(1, 117)

    # 4b. Exact three-qubit radius r_mix(3, 2) = 1/5
    # Lower bound from Theorem 1.3(b) eq. (8) at N=3, d=2, lam=1/2:
    lb_32 = Fraction(1, 2) / (2 + 2 - Fraction(3, 2))
    assert lb_32 == Fraction(1, 5)

    # Build exact 8x8 rational matrix of H = sum_{i<j}(X_i X_j + Z_i Z_j - (1/2) Y_i Y_j)
    # in the single-qubit Y-eigenbasis {|+>, |->} (0 = +, 1 = -):
    # Y_i Y_j |a b> = (-1)^(a+b) |a b>;
    # (X_i X_j + Z_i Z_j)|a b> = 2 |b a> if a != b else 0.
    H = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    pairs = [(0, 1), (0, 2), (1, 2)]
    for basis in range(8):
        bits = [(basis >> 2) & 1, (basis >> 1) & 1, basis & 1]
        for i, j in pairs:
            sign = 1 if bits[i] == bits[j] else -1
            H[basis][basis] -= Fraction(1, 2) * sign
            if bits[i] != bits[j]:
                flipped = list(bits)
                flipped[i], flipped[j] = flipped[j], flipped[i]
                target = (flipped[0] << 2) | (flipped[1] << 1) | flipped[2]
                H[basis][target] += Fraction(2)

    # Verify H + (3/2) I is PSD with exact rank 2 (nullity 6: 2 all-equal + 2+2 in mixed sectors!)
    H_shifted = [
        [H[r][c] + (Fraction(3, 2) if r == c else Fraction(0)) for c in range(8)]
        for r in range(8)
    ]
    is_psd, rank, _pivots = rational_ldlt_psd(H_shifted)
    assert is_psd and rank == 2

    # Prescribed expectation on Bell-deleted pairs: -15 x / 2 >= -3/2 <=> x <= 1/5
    for x in [Fraction(1, 5), Fraction(1, 5) + Fraction(1, 1000)]:
        exp_val = -Fraction(15, 2) * x
        if x == Fraction(1, 5):
            assert exp_val == Fraction(-3, 2)
        else:
            assert exp_val < Fraction(-3, 2)

    # 4c. Haar star bound: 1 + x - x d0 / lam >= 0 <=> x <= lam / (d0 - lam)
    for d0 in range(2, 12):
        for mult in [Fraction(1, 1), Fraction(1, 2), Fraction(1, 5)]:
            lam = mult / d0
            x_star = lam / (d0 - lam)
            assert 1 + x_star - x_star * d0 / lam == 0
            assert x_star >= (lam * lam) / (1 - lam * lam)

    return {"triple_beats": triple_beats, "r_mix_3_2": str(lb_32), "H_shifted_rank": rank}


def verify_separable_transition_and_uniform_witness_ldlt() -> dict[str, object]:
    """Suite 5: Exact separable-ray transition (d=3..25) and uniform witness W_c rational LDL^T."""
    expected_ray = {
        3: Fraction(28, 59),
        4: Fraction(13, 40),
        5: Fraction(84, 341),
        6: Fraction(62, 313),
        8: Fraction(57, 401),
    }
    ray_checked = 0
    for d in range(3, 26):
        s_star = Fraction(4 * d * (d - 1) * (d * d - d + 1), d * d + 4 * d * (d - 1) * (d * d - d + 1))
        a = (1 - s_star) / (d * d)
        b = s_star / (d * d - d + 1)
        assert b == 4 * d * (d - 1) * a
        u = Fraction(1, d * d)
        v = (Fraction(1, d) - a) / (d - 1)
        # Nonnegativity of off-equality weights
        w_j = (u - a) / (d - 1)
        w_other = (u - 4 * a) / (d - 2)
        assert w_j >= 0 and w_other >= 0
        # Equality block sums over c: diagonal (4d-3)a = a + b/d, off-diag (4d-4)a = b/d
        assert (4 * d - 3) * a == a + b / d
        assert (4 * d - 4) * a == b / d
        # Column sums (tracing A) in block c equal u for both j=c and j!=c:
        col_jc = a + (d - 1) * w_j
        col_j_ne_c = 4 * a + 0 + (d - 2) * w_other
        assert col_jc == u and col_j_ne_c == u
        # Row sums (tracing B) in block c equal a at i=c and v at i!=c:
        row_ic = a + (d - 1) * 0
        row_i_ne_c = 4 * a + w_j + (d - 2) * w_other
        assert row_ic == a and row_i_ne_c == v
        # Total trace = 1
        assert d * (a + (d - 1) * v) == 1
        if d in expected_ray:
            assert s_star / (d - 1) == expected_ray[d]
        ray_checked += 1

    # Direct d x d rational LDL^T on uniform witness blocks W_c (Section 6.1)
    # W_c = 2(d-1)(I_d - J_d/d) + 2d e_c e_c^T - J_d/d on span{|xxc>}
    witness_checked = 0
    for d in range(2, 13):
        c_idx = 0
        W_c = [[Fraction(0) for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                val = Fraction(0)
                if i == j:
                    val += 2 * (d - 1)
                val -= Fraction(2 * (d - 1) + 1, d)
                if i == c_idx and j == c_idx:
                    val += 2 * d
                W_c[i][j] = val
        is_psd, rank, _pivots = rational_ldlt_psd(W_c)
        assert is_psd and rank == d - 1
        # Check exact all-d rational Gram matrix on u0 = 1, u1 = d*e_c - 1
        u0 = [Fraction(1) for _ in range(d)]
        u1 = [Fraction(d - 1) if i == c_idx else Fraction(-1) for i in range(d)]

        def quad(vec_a: list[Fraction], vec_b: list[Fraction]) -> Fraction:
            return sum(
                vec_a[i] * W_c[i][j] * vec_b[j] for i in range(d) for j in range(d)
            )

        g00 = quad(u0, u0)
        g01 = quad(u0, u1)
        g11 = quad(u1, u1)
        assert g00 == d and g01 == 2 * d * (d - 1) and g11 == 4 * d * (d - 1) ** 2
        assert g00 * g11 - g01 * g01 == 0
        witness_checked += 1

    return {"ray_dims_checked": ray_checked, "uniform_witness_ldlt_dims": witness_checked}


def verify_exact_ppt_threshold() -> dict[str, int]:
    """Suite 6: Exact PPT threshold eps_NPT(d) = 1/(d-1) for every d = 2..16."""
    dims_checked = 0
    for d in range(2, 17):
        eps_crit = Fraction(1, d - 1)
        eps_max = Fraction(d + 1, d - 1)
        assert eps_max > eps_crit
        # Verify Werner family Y = (1 + eps)I - (2d*eps/(d+1)) P_sym
        # Eigenvalues of Y on Sym (mult d(d+1)/2): 1 + eps - 2d*eps/(d+1) = 1 - eps*(d-1)/(d+1)
        # Eigenvalues of Y on Antisym (mult d(d-1)/2): 1 + eps
        for eps in [eps_crit, eps_crit + Fraction(1, 100), eps_max]:
            eig_sym = 1 + eps - Fraction(2 * d, d + 1) * eps
            eig_anti = 1 + eps
            assert eig_sym >= 0 and eig_anti >= 0
            assert eig_sym <= 1 + eps and eig_anti <= 1 + eps
            # Partial trace: Tr_B(Y) = d*(1+eps)I - (2d*eps/(d+1))*((d+1)/2)I = d*I
            tr_b_coeff = d * (1 + eps) - Fraction(2 * d, d + 1) * eps * Fraction(d + 1, 2)
            assert tr_b_coeff == d
            # Partial transpose expectation on maximally entangled |phi>:
            pt_phi = (1 + eps) - Fraction(2 * d, d + 1) * eps * Fraction(d + 1, 2)
            assert pt_phi == 1 - (d - 1) * eps
            if eps == eps_crit:
                assert pt_phi == 0
            else:
                assert pt_phi < 0

        # Explicit d^2 x d^2 rational matrix check of Y and Y^Gamma for d = 2, 3, 4
        if d <= 4:
            N2 = d * d
            eps = eps_crit + Fraction(1, 10)
            Y_mat = [[Fraction(0) for _ in range(N2)] for _ in range(N2)]
            coeff = Fraction(2 * d, d + 1) * eps
            for a in range(d):
                for b in range(d):
                    row = a * d + b
                    Y_mat[row][row] += 1 + eps - coeff / 2
                    col_swap = b * d + a
                    Y_mat[row][col_swap] -= coeff / 2
            # Verify Y >= 0 via exact rational LDL^T
            ok_y, _, _ = rational_ldlt_psd(Y_mat)
            assert ok_y
            # Verify Tr_B(Y) == d I
            for a1 in range(d):
                for a2 in range(d):
                    tr_val = sum(Y_mat[a1 * d + b][a2 * d + b] for b in range(d))
                    assert tr_val == (d if a1 == a2 else 0)
            # Compute partial transpose Y^Gamma: (a,b; a',b') -> (a,b'; a',b)
            Y_pt = [[Fraction(0) for _ in range(N2)] for _ in range(N2)]
            for a1 in range(d):
                for b1 in range(d):
                    for a2 in range(d):
                        for b2 in range(d):
                            Y_pt[a1 * d + b1][a2 * d + b2] = Y_mat[a1 * d + b2][a2 * d + b1]
            # Evaluate <phi | Y^Gamma | phi>
            phi_val = sum(Y_pt[x * d + x][y * d + y] for x in range(d) for y in range(d)) / d
            assert phi_val == 1 - (d - 1) * eps < 0
            # And verify Y^Gamma is NOT PSD
            ok_pt, _, _ = rational_ldlt_psd(Y_pt)
            assert not ok_pt
        dims_checked += 1

    return {"ppt_dims_checked": dims_checked}


def main() -> None:
    r1 = verify_section4_constants_and_degree_splitting()
    print(f"[PASS] Suite 1 (Section 4 constants & 189-triple degree splitting): {r1}")

    r2 = verify_section5_cluster_constants_and_heaps()
    print(f"[PASS] Suite 2 (Section 5 cluster constants, K_4 heaps, induced matchings): {r2}")

    r3 = verify_coherent_upper_bound_and_flag_embedding()
    print(f"[PASS] Suite 3 (Theorem 1.3(a) coherent upper bound & flag embedding): {r3}")

    r4 = verify_triple_bound_and_exact_three_qubit()
    print(f"[PASS] Suite 4 (Triple bound eq. (8), exact r_mix(3,2)=1/5, Haar star): {r4}")

    r5 = verify_separable_transition_and_uniform_witness_ldlt()
    print(f"[PASS] Suite 5 (Exact separable-ray transition & uniform witness W_c rational LDL^T): {r5}")

    r6 = verify_exact_ppt_threshold()
    print(f"[PASS] Suite 6 (Exact PPT threshold eps_NPT(d) = 1/(d-1), d = 2..16): {r6}")

    print("All 6 verification suites passed.")


if __name__ == "__main__":
    main()
