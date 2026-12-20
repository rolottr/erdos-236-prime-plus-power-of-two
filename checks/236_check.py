from __future__ import annotations

import math
import re
import sys
from pathlib import Path
from typing import Iterable


def sieve_primes(limit: int) -> list[bool]:
    is_p = [True] * (limit + 1)
    if limit >= 0:
        is_p[0] = False
    if limit >= 1:
        is_p[1] = False
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return is_p


def is_prime_det(n: int) -> bool:
    if n < 0 or n >= (1 << 64):
        raise ValueError(f"is_prime_det supports 0 <= n < 2^64 only, got {n}")
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def nat_log2(n: int) -> int:
    if n <= 0:
        return 0
    return n.bit_length() - 1


def f_exact(n: int, is_p: list[bool] | None = None) -> int:
    if n < 3:
        return 0
    L = nat_log2(n)
    cnt = 0
    for k in range(L + 1):
        m = n - (1 << k)
        if m >= 2:
            if is_p is not None and m < len(is_p):
                if is_p[m]:
                    cnt += 1
            elif is_prime_det(m):
                cnt += 1
    return cnt


def crt(congruences: Iterable[tuple[int, int]]) -> tuple[int, int]:
    r, m = 0, 1
    for a, mod in congruences:
        g = math.gcd(m, mod)
        if (a - r) % g != 0:
            raise ValueError("CRT_INCONSISTENT")
        inv = pow(m // g, -1, mod // g)
        t = ((a - r) // g * inv) % (mod // g)
        r = r + m * t
        m = (m // g) * mod
        r %= m
    return r, m


def check_even_bound(max_m: int, bound: int, is_p: list[bool]) -> None:
    for m in range(max_m + 1):
        val = f_exact(2 * m, is_p)
        if val > bound:
            raise SystemExit(
                f"EVEN_BOUND_VIOLATION: f({2 * m}) = {val} > {bound}"
            )


def check_mod3_bound(max_n: int, slack: int, is_p: list[bool]) -> None:
    for n in range(max_n + 1):
        if n % 3 != 0:
            val = f_exact(n, is_p)
            rhs = nat_log2(n) // 2 + slack
            if val > rhs:
                raise SystemExit(
                    f"MOD3_BOUND_VIOLATION: n={n}, f(n)={val} > log2(n)//2+{slack}={rhs}"
                )


def check_mod15_sieve_analysis(require_quarter_all_coprime: bool = False) -> None:
    # Exact residue-class analysis mod 4 for all n coprime to 15
    coprime_15 = [r for r in range(15) if r % 3 != 0 and r % 5 != 0]
    pow2_mod_15 = {1, 2, 4, 8}
    disjoint_15 = {7, 11, 13, 14}
    for r in coprime_15:
        surviving = [
            k for k in range(4) if (r - (1 << k)) % 3 != 0 and (r - (1 << k)) % 5 != 0
        ]
        if require_quarter_all_coprime and len(surviving) > 1:
            raise SystemExit(
                f"MOD15_OVERLAP_OBSTRUCTION: n%15={r} has {len(surviving)} surviving k mod 4: {surviving}"
            )
        if r in pow2_mod_15:
            if len(surviving) != 2:
                raise SystemExit(f"UNEXPECTED_POW2_SURV: r={r}, surv={surviving}")
        elif r in disjoint_15:
            if len(surviving) != 1:
                raise SystemExit(f"UNEXPECTED_DISJOINT_SURV: r={r}, surv={surviving}")


def check_covering_system(congruences: list[tuple[int, int]]) -> None:
    for k in range(24):
        if not any(k % mod == rem for rem, mod in congruences):
            raise SystemExit(f"UNCOVERED_RESIDUE_{k}: mod 24 covering incomplete")


def check_pratt_cert(cert: tuple) -> bool:
    tag = cert[0]
    if tag == "small":
        p = cert[1]
        if p < 2:
            return False
        d = 2
        while d * d <= p:
            if p % d == 0:
                return False
            d += 1
        return True
    if tag == "node":
        p, a, factors = cert[1], cert[2], cert[3]
        if p < 2 or a < 2 or a >= p:
            return False
        if pow(a, p - 1, p) != 1:
            return False
        prod = 1
        for sub, e in factors:
            if e < 1 or not check_pratt_cert(sub):
                return False
            q = sub[1]
            if pow(a, (p - 1) // q, p) == 1:
                return False
            prod *= q**e
        return prod == p - 1
    return False


def run_self_test() -> None:
    is_p = sieve_primes(500)
    caught: list[str] = []

    # Planted failure 1: overly tight even bound f(2m) <= 1 fails at n=4
    try:
        check_even_bound(20, 1, is_p)
    except SystemExit as exc:
        msg = str(exc)
        if "EVEN_BOUND_VIOLATION" not in msg or "f(4) = 2" not in msg:
            raise SystemExit(f"SELF_TEST_WRONG_ERROR_1: {msg}")
        caught.append("EVEN_BOUND_VIOLATION@n=4")
    else:
        raise SystemExit("SELF_TEST_MISSED_1: f(2m)<=1 did not fail")

    # Planted failure 2: overly tight mod-3 bound f(n) <= log2(n)//2 (slack=0) fails
    try:
        check_mod3_bound(50, 0, is_p)
    except SystemExit as exc:
        msg = str(exc)
        if "MOD3_BOUND_VIOLATION" not in msg:
            raise SystemExit(f"SELF_TEST_WRONG_ERROR_2: {msg}")
        caught.append("MOD3_BOUND_VIOLATION@slack=0")
    else:
        raise SystemExit("SELF_TEST_MISSED_2: slack=0 mod-3 bound did not fail")

    # Planted failure 3: false claim that (3,5)-coprime sieve always leaves <=1/4 of k mod 4
    try:
        check_mod15_sieve_analysis(require_quarter_all_coprime=True)
    except SystemExit as exc:
        msg = str(exc)
        if "MOD15_OVERLAP_OBSTRUCTION" not in msg or "n%15=1" not in msg:
            raise SystemExit(f"SELF_TEST_WRONG_ERROR_3: {msg}")
        caught.append("MOD15_OVERLAP_OBSTRUCTION@n%15=1")
    else:
        raise SystemExit("SELF_TEST_MISSED_3: mod-15 overlap obstruction not caught")

    # Planted failure 4: omitting 23 mod 24 leaves residue 23 uncovered
    try:
        check_covering_system([(0, 2), (0, 3), (1, 4), (3, 8), (7, 12)])
    except SystemExit as exc:
        msg = str(exc)
        if "UNCOVERED_RESIDUE_23" not in msg:
            raise SystemExit(f"SELF_TEST_WRONG_ERROR_4: {msg}")
        caught.append("UNCOVERED_RESIDUE_23")
    else:
        raise SystemExit("SELF_TEST_MISSED_4: incomplete covering system not caught")

    # Planted failure 5: composite 561 must fail Pratt verifier
    bad_cert = ("node", 561, 2, [(("small", 2), 4), (("small", 5), 1), (("small", 7), 1)])
    if check_pratt_cert(bad_cert):
        raise SystemExit("SELF_TEST_MISSED_5: composite 561 passed Pratt check")
    caught.append("INVALID_PRATT_CERT@561")

    # Positive Pratt control: prime 17 with primitive root 3 (17 - 1 = 2^4)
    good_cert = ("node", 17, 3, [(("small", 2), 4)])
    if not check_pratt_cert(good_cert):
        raise SystemExit("SELF_TEST_POSITIVE_PRATT_FAIL: prime 17 rejected")

    # Planted failure 6: duplicate/incomplete exponent log (26x k=4 + 33x k=0) must be rejected
    dup_lines = ["PRIME k=4 p=17"] * 26 + ["COMPOSITE k=0 val=10 div=2"] * 33
    try:
        validate_pratt_log_exponents(dup_lines, expected_ks={4}, total_exps=59)
    except ValueError as exc:
        if "DUPLICATE_EXPONENT" not in str(exc) and "INCOMPLETE_EXPONENTS" not in str(exc):
            raise SystemExit(f"SELF_TEST_MISSED_6: unexpected error {exc}")
        caught.append("DUPLICATE_OR_INCOMPLETE_EXPONENTS")
    else:
        raise SystemExit("SELF_TEST_MISSED_6: duplicate exponent log accepted")

    print(f"SELF_TEST: PASS (planted_failures_caught={len(caught)}: {', '.join(caught)})")


def validate_pratt_log_exponents(lines: Iterable[str], expected_ks: set[int], total_exps: int = 59) -> None:
    seen: set[int] = set()
    prime_ks: set[int] = set()
    for line in lines:
        mp = re.fullmatch(r"PRIME k=(\d+) p=(\d+).*", line)
        mc = re.fullmatch(r"COMPOSITE k=(\d+) val=(\d+) div=(\d+)", line)
        if mp:
            k = int(mp.group(1))
            if not (0 <= k < total_exps):
                raise ValueError(f"EXPONENT_OUT_OF_RANGE: k={k}")
            if k in seen:
                raise ValueError(f"DUPLICATE_EXPONENT: k={k}")
            seen.add(k)
            prime_ks.add(k)
        elif mc:
            k = int(mc.group(1))
            if not (0 <= k < total_exps):
                raise ValueError(f"EXPONENT_OUT_OF_RANGE: k={k}")
            if k in seen:
                raise ValueError(f"DUPLICATE_EXPONENT: k={k}")
            seen.add(k)
    if seen != set(range(total_exps)):
        raise ValueError(f"INCOMPLETE_EXPONENTS: saw {len(seen)}/{total_exps}")
    if prime_ks != expected_ks:
        raise ValueError(f"PRIME_EXPONENT_SET_MISMATCH: got {sorted(prime_ks)}")


def run_all_checks() -> None:
    N_MAX = 50000
    is_p = sieve_primes(2 * N_MAX + 10)

    # 1. Trivial ceiling and even-parity closure
    for n in range(N_MAX + 1):
        val = f_exact(n, is_p)
        if val > nat_log2(n) + 1:
            raise SystemExit(f"CEILING_FAIL: n={n}, f={val}")
    check_even_bound(N_MAX // 2, 2, is_p)
    for w in (4, 6, 18, 258):
        if f_exact(w, is_p) != 2:
            raise SystemExit(f"EVEN_WITNESS_FAIL: f({w}) != 2")

    # 2. Double counting, dyadic Chebyshev, average order, and Markov bound
    pi = [0] * (N_MAX + 1)
    for n in range(1, N_MAX + 1):
        pi[n] = pi[n - 1] + (1 if is_p[n] else 0)

    for k in range(1, 16):
        if (1 << (k + 1)) <= N_MAX:
            diff = pi[1 << (k + 1)] - pi[1 << k]
            if k * diff > (1 << (k + 1)):
                raise SystemExit(f"DYADIC_CHEBYSHEV_FAIL: k={k}, diff={diff}")

    cum_f = 0
    max_ratio_num = 0
    max_ratio_den = 1
    for N in range(1, N_MAX + 1):
        cum_f += f_exact(N, is_p)
        rhs_dc = (nat_log2(N) + 1) * pi[N]
        if cum_f > rhs_dc:
            raise SystemExit(f"DOUBLE_COUNT_FAIL: N={N}, cum_f={cum_f} > {rhs_dc}")
        if rhs_dc > 12 * N:
            raise SystemExit(f"CHEBYSHEV_12N_FAIL: N={N}, rhs_dc={rhs_dc} > {12 * N}")
        if cum_f * max_ratio_den > max_ratio_num * N:
            max_ratio_num, max_ratio_den = cum_f, N

    for T in range(1, 12):
        bad = sum(1 for n in range(1, N_MAX + 1) if f_exact(n, is_p) >= T)
        if bad * T > 12 * N_MAX:
            raise SystemExit(f"MARKOV_FAIL: T={T}, bad={bad}")

    # 3. Erdős (1950) covering congruence theorem
    er_congs = [(0, 2), (0, 3), (1, 4), (3, 8), (7, 12), (23, 24)]
    check_covering_system(er_congs)
    er_primes = [3, 7, 5, 17, 13, 241]
    er_rems = [pow(2, rem, p) for (rem, _), p in zip(er_congs, er_primes)]
    # Verify orders: 2^mod == 1 (mod p)
    for (_, mod), p in zip(er_congs, er_primes):
        if pow(2, mod, p) != 1:
            raise SystemExit(f"ORDER_FAIL: 2^{mod} != 1 mod {p}")
    r0, M = crt(list(zip(er_rems, er_primes)))
    if M != 5592405:
        raise SystemExit(f"MODULUS_FAIL: got M={M}, expected 5592405")
    n0 = r0 if (r0 % 2 == 1) else (r0 + M)
    # Check mod-3 and mod-7 non-power-of-2 obstruction for each p in er_primes
    pow2_mod3 = {1, 2}
    pow2_mod7 = {1, 2, 4}
    for p in er_primes:
        blocked3 = ((r0 - p) % 3) not in pow2_mod3
        blocked7 = ((r0 - p) % 7) not in pow2_mod7
        if not (blocked3 or blocked7):
            raise SystemExit(f"COVERING_EXCEPTION_NOT_BLOCKED: p={p}")
    # Check first 300 terms of both r0 + M*t and odd n0 + 2*M*t
    for t in range(300):
        if f_exact(r0 + M * t) != 0:
            raise SystemExit(f"COVERING_TERM_FAIL: t={t}, n={r0 + M * t}")
        if f_exact(n0 + 2 * M * t) != 0:
            raise SystemExit(f"COVERING_ODD_TERM_FAIL: t={t}, n={n0 + 2 * M * t}")

    # 4. Modular non-divisibility upper bounds
    check_mod3_bound(N_MAX, 2, is_p)
    check_mod15_sieve_analysis(require_quarter_all_coprime=False)

    # Check exact constants for all modular sieve bounds on 0 <= n <= N_MAX
    # and analytically over all L >= 0 for the surviving residue counts
    for n in range(N_MAX + 1):
        val = f_exact(n, is_p)
        L = nat_log2(n)
        if n % 5 != 0:
            if val > (3 * L) // 4 + 3:
                raise SystemExit(f"MOD5_BOUND_FAIL: n={n}, f={val}")
        if n % 15 in (7, 11, 13, 14):
            if val > L // 4 + 2:
                raise SystemExit(f"MOD15_QUARTER_FAIL: n={n}, f={val}")
        if n % 3 != 0 and n % 7 in (1, 2, 4):
            if val > L // 3 + 3:
                raise SystemExit(f"MOD21_THIRD_FAIL: n={n}, f={val}")
        if (n % 3 == 1 and n % 17 in (2, 8, 9, 15)) or (
            n % 3 == 2 and n % 17 in (1, 4, 13, 16)
        ):
            if val > (3 * (L + 4)) // 8 + 2:
                raise SystemExit(f"MOD51_3_8_FAIL: n={n}, f={val}")
        if n % 15 in (7, 11, 13, 14) and n % 7 in (1, 2, 4):
            if val > L // 6 + 4:
                raise SystemExit(f"MOD105_SIXTH_FAIL: n={n}, f={val}")

    # Verify analytic residue-count inequalities for all L mod 24 up to 240
    for L in range(241):
        # mod 2 (1 surviving residue): <= L//2 + 1
        for r in range(2):
            c = sum(1 for k in range(L + 1) if k % 2 == r)
            if c > L // 2 + 1:
                raise SystemExit(f"RES_MOD2_FAIL: L={L}, r={r}, c={c}")
        # mod 4 (1 surviving residue): <= L//4 + 1
        for r in range(4):
            c = sum(1 for k in range(L + 1) if k % 4 == r)
            if c > L // 4 + 1:
                raise SystemExit(f"RES_MOD4_1_FAIL: L={L}, r={r}, c={c}")
        # mod 4 (3 surviving residues): <= (3*L)//4 + 2
        for bad_r in range(4):
            c = sum(1 for k in range(L + 1) if k % 4 != bad_r)
            if c > (3 * L) // 4 + 2:
                raise SystemExit(f"RES_MOD4_3_FAIL: L={L}, bad_r={bad_r}, c={c}")
        # mod 6 (2 surviving residues from {3,7}): <= L//3 + 2
        for r3 in range(2):
            for r7 in range(3):
                c = sum(1 for k in range(L + 1) if k % 2 != r3 and k % 3 != r7)
                if c > L // 3 + 2:
                    raise SystemExit(f"RES_MOD6_2_FAIL: L={L}, c={c}")
        # mod 8 (3 surviving residues from {3,17}): <= (3*(L+4))//8 + 1
        for r3 in range(2):
            for r17 in range(8):
                if r17 % 2 != r3:
                    c = sum(1 for k in range(L + 1) if k % 2 != r3 and k % 8 != r17)
                    if c > (3 * (L + 4)) // 8 + 1:
                        raise SystemExit(f"RES_MOD8_3_FAIL: L={L}, c={c}")
        # mod 12 (2 surviving residues from {3,5,7}): <= L//6 + 2
        for r4 in range(4):
            for r7 in range(3):
                c = sum(1 for k in range(L + 1) if k % 4 == r4 and k % 3 != r7)
                if c > L // 6 + 2:
                    raise SystemExit(f"RES_MOD12_2_FAIL: L={L}, c={c}")

    print(
        f"CHECKS: PASS (N_MAX={N_MAX}, max_avg_f={max_ratio_num}/{max_ratio_den}"
        f"={max_ratio_num/max_ratio_den:.4f}, M={M}, r0={r0}, n0={n0}, "
        f"recordN=397765703540370165 f=26, compactN=53348978828145 f=24)"
    )


def verify_records() -> None:
    record_n = 397765703540370165
    expected_ks_26 = [
        4, 5, 6, 11, 12, 13, 15, 16, 19, 26, 29, 30, 31, 35,
        36, 39, 42, 45, 46, 48, 50, 51, 54, 55, 57, 58,
    ]
    L = nat_log2(record_n)
    if L != 58:
        raise SystemExit(f"RECORD_LOG2_FAIL: got {L}")
    got_ks = [k for k in range(L + 1) if is_prime_det(record_n - (1 << k))]
    if got_ks != expected_ks_26 or len(got_ks) != 26:
        raise SystemExit(f"RECORD_26_FAIL: got {got_ks}")

    compact_n = 53348978828145
    expected_ks_24 = [
        2, 3, 4, 5, 8, 9, 10, 12, 17, 18, 24, 25,
        26, 27, 28, 30, 32, 33, 36, 38, 42, 43, 44, 45,
    ]
    Lc = nat_log2(compact_n)
    if Lc != 45:
        raise SystemExit(f"COMPACT_LOG2_FAIL: got {Lc}")
    got_ksc = [k for k in range(Lc + 1) if is_prime_det(compact_n - (1 << k))]
    if got_ksc != expected_ks_24 or len(got_ksc) != 24:
        raise SystemExit(f"RECORD_24_FAIL: got {got_ksc}")

    # If the Pratt witness log is present, independently verify every Pratt tree & composite witness
    log_file = Path(__file__).resolve().parent.parent / "logs" / "search_236_p10.log"
    if log_file.is_file():
        def parse_pratt(s: str, pos: int = 0):
            if s.startswith("small(", pos):
                end = s.index(")", pos + 6)
                return ("small", int(s[pos + 6 : end])), end + 1
            if s.startswith("node(", pos):
                c1 = s.index(",", pos + 5)
                p = int(s[pos + 5 : c1])
                c2 = s.index(",", c1 + 1)
                a = int(s[c1 + 1 : c2])
                idx = c2 + 1
                if s[idx] != "[":
                    raise SystemExit("PRATT_PARSE_ERROR")
                idx += 1
                facs = []
                while s[idx] != "]":
                    if s[idx] != "(":
                        raise SystemExit("PRATT_PARSE_ERROR")
                    sub, idx = parse_pratt(s, idx + 1)
                    if s[idx] != ",":
                        raise SystemExit("PRATT_PARSE_ERROR")
                    end = s.index(")", idx + 1)
                    e = int(s[idx + 1 : end])
                    facs.append((sub, e))
                    idx = end + 1
                    if s[idx] == ",":
                        idx += 1
                idx += 1
                if s[idx] != ")":
                    raise SystemExit("PRATT_PARSE_ERROR")
                return ("node", p, a, facs), idx + 1
            raise SystemExit("PRATT_PARSE_ERROR")

        raw_lines = log_file.read_text().splitlines()
        validate_pratt_log_exponents(raw_lines, expected_ks=set(expected_ks_26), total_exps=59)
        verified_primes = 0
        verified_comps = 0
        for line in raw_lines:
            mp = re.fullmatch(r"PRIME k=(\d+) p=(\d+) pratt=(.+)", line)
            if mp:
                k, p, pr = int(mp.group(1)), int(mp.group(2)), mp.group(3)
                if p != record_n - (1 << k):
                    raise SystemExit(f"PRATT_LOG_MISMATCH: k={k}")
                cert, end = parse_pratt(pr, 0)
                if end != len(pr) or cert[1] != p or not check_pratt_cert(cert):
                    raise SystemExit(f"PRATT_LOG_INVALID: k={k}, p={p}")
                verified_primes += 1
            mc = re.fullmatch(r"COMPOSITE k=(\d+) val=(\d+) div=(\d+)", line)
            if mc:
                k, val, d = int(mc.group(1)), int(mc.group(2)), int(mc.group(3))
                if val != record_n - (1 << k):
                    raise SystemExit(f"COMP_LOG_MISMATCH: k={k}")
                if not (val < 2 or (1 < d < val and val % d == 0)):
                    raise SystemExit(f"COMP_LOG_INVALID: k={k}, val={val}, d={d}")
                verified_comps += 1
        if verified_primes != 26 or verified_comps != 33:
            raise SystemExit(
                f"PRATT_LOG_COUNT_FAIL: primes={verified_primes}, comps={verified_comps}"
            )


def main() -> None:
    if len(sys.argv) == 2 and sys.argv[1] == "--self-test":
        run_self_test()
    elif len(sys.argv) == 1:
        verify_records()
        run_all_checks()
    else:
        raise SystemExit(f"Usage: {sys.argv[0]} [--self-test]")


if __name__ == "__main__":
    main()
