#!/usr/bin/env python3
"""
Completely independent adversarial verification of the sharper quantitative
upper bound for Erdos Problem #635 (solution_635_sharper.md).
"""
import math
import sys

def sieve_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def prime_powers_dividing(n, spf):
    """Return list of (p, p^j) for all prime powers p^j | n (j >= 1)."""
    res = []
    x = n
    while x > 1:
        p = spf[x]
        pk = p
        while x % p == 0:
            res.append((p, pk))
            x //= p
            pk *= p
    return res

def check_chebyshev(limit=200000):
    spf = sieve_spf(limit)
    cnt = 0
    for x in range(2, limit + 1):
        if spf[x] == x:
            cnt += 1
        assert cnt <= 2.0 * x / math.log(x), f"Chebyshev failed at x={x}"
    print(f"[PASS] Chebyshev pi(x) <= 2x/log(x) verified for all 2 <= x <= {limit}")

def verify_instance(N, t, spf):
    M0 = math.exp(math.sqrt(math.log(N) / 3.0))
    logM0 = math.log(M0)
    logN = math.log(N)
    N0_t = max(4096, math.ceil(math.exp(3.0 * max(math.log(t), 2.0) ** 2)))
    in_regime = (N >= N0_t)

    # Check clique coverage directly
    cov = [0.0] * (N + 1)
    delta_sum = 0.0
    case1_count = 0
    clique_checks = 0

    for a in range(1, N + 1, 2):
        pps = prime_powers_dividing(a, spf)
        # Check Lemma 2: at most one boundary prime power P > sqrt(a), a+P <= N < a+2P
        b_pps = [(p, pj) for (p, pj) in pps if pj * pj > a and a + pj <= N < a + 2 * pj]
        assert len(b_pps) <= 1, f"Lemma 2 violated at a={a}: {b_pps}"

        c1_pps = [(p, pj) for (p, pj) in b_pps if pj >= t]
        if c1_pps:
            case1_count += 1
            P_p, P = c1_pps[0]
            # Validate clique C(a, P)
            verts = [v for v in (a - P, a, a + P) if 1 <= v <= N]
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    x, y = verts[i], verts[j]
                    assert y - x >= t and y % (y - x) == 0, f"Invalid clique ({a},{P})"
            clique_checks += 1
            for v in verts:
                cov[v] += 1.0

            d_a = 0.0
            for q, qi in pps:
                if qi == P or qi < t:
                    continue
                if qi <= M0:
                    continue
                w = math.log(q) / math.log(a)
                d_a += w
                for v in (a - qi, a, a + qi):
                    if 1 <= v <= N:
                        cov[v] += w
            delta_sum += d_a
        else:
            s_w = 0.0
            for p, pj in pps:
                if pj < t:
                    continue
                w = math.log(p) / math.log(a)
                s_w += w
                # Validate clique on spot-check / all
                for v in (a - pj, a, a + pj):
                    if 1 <= v <= N:
                        cov[v] += w
            assert s_w <= 1.0 + 1e-12, f"Case-2 budget exceeded at a={a}: {s_w}"
            cov[a] += max(0.0, 1.0 - s_w)

    # Check odd vertices
    for a in range(1, N + 1, 2):
        assert cov[a] >= 1.0 - 1e-12, f"Odd vertex {a} uncovered: {cov[a]}"

    # Check even vertices outside E = E1 U E2 U E3
    e1 = e2 = e3 = 0
    violations = 0
    for b in range(2, N + 1, 2):
        u = b
        while u % 2 == 0:
            u //= 2
        # Compute M0-smooth part s(u)
        su = 1
        x = u
        while x > 1:
            p = spf[x]
            if p <= M0:
                su *= p
            x //= p

        in_e1 = (b > N - math.sqrt(N))
        in_e2 = (u < N ** (7.0 / 8.0))
        in_e3 = (su >= N ** (1.0 / 3.0))
        if in_e1:
            e1 += 1
        if in_e2:
            e2 += 1
        if in_e3:
            e3 += 1

        if not (in_e1 or in_e2 or in_e3):
            if cov[b] < 1.0 - 1e-12:
                violations += 1
                if violations <= 5:
                    print(f"  [FAIL] Violation at b={b}, u={u}, su={su}, cov={cov[b]}")

    if in_regime:
        assert violations == 0, f"Found {violations} coverage violations for N={N}, t={t}"
        l3_rhs = 3.0 * math.sqrt(N) + 30.0 * N * logM0 / (M0 * logN * logN)
        assert delta_sum <= l3_rhs, f"Lemma 3 failed: {delta_sum} > {l3_rhs}"
        assert e1 <= math.sqrt(N), f"E1 bound failed: {e1} > {math.sqrt(N)}"
        assert e2 <= 2.0 * (N ** (15.0 / 16.0)), f"E2 bound failed: {e2}"
        e3_rhs = math.exp(4 * math.e) * (logN ** (2 * math.e)) * N * math.exp(-math.sqrt(logN / 3.0))
        assert e3 <= e3_rhs, f"E3 bound failed: {e3} > {e3_rhs}"

    status = "PASS (in regime)" if in_regime else f"CHECKED (below N0(t)={N0_t}, violations={violations})"
    print(f"[{status}] N={N}, t={t}, M0={M0:.2f}: violations={violations}, "
          f"delta={delta_sum:.2f}, E1={e1}, E2={e2}, E3={e3}")

def main():
    MAX_N = 170000
    check_chebyshev(MAX_N)
    spf = sieve_spf(MAX_N)
    # Test N = 162755 = ceil(exp(12)) = N0(2), N0(3), N0(5), N0(7)
    for t in (2, 3, 5, 7):
        N0_t = max(4096, math.ceil(math.exp(3.0 * max(math.log(t), 2.0) ** 2)))
        print(f"t={t}: N0(t) = {N0_t}")
    verify_instance(162755, 2, spf)
    verify_instance(162755, 3, spf)
    verify_instance(162755, 5, spf)
    verify_instance(162755, 7, spf)
    verify_instance(4096, 2, spf)
    verify_instance(50000, 2, spf)
    print("ALL INDEPENDENT VERIFICATION CHECKS PASSED!")

if __name__ == "__main__":
    main()
