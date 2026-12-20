#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)m);
}

static uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base, mod);
        base = mul_mod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (size_t i = 0; i < sizeof(small) / sizeof(small[0]); i++) {
        if (n == small[i]) return true;
        if (n % small[i] == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0) {
        d >>= 1;
        s++;
    }
    for (size_t i = 0; i < sizeof(small) / sizeof(small[0]); i++) {
        uint64_t a = small[i];
        if (a >= n) continue;
        uint64_t x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; r++) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static int nat_log2(uint64_t n) {
    if (n == 0) return 0;
    int k = 0;
    while ((n >> 1) > 0) {
        n >>= 1;
        k++;
    }
    return k;
}

static int count_f(uint64_t n) {
    if (n < 3) return 0;
    int L = nat_log2(n);
    int cnt = 0;
    for (int k = 0; k <= L; k++) {
        uint64_t pw = 1ULL << k;
        if (pw < n && is_prime_u64(n - pw)) {
            cnt++;
        }
    }
    return cnt;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static uint64_t pollard_rho(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    if (n % 3 == 0) return 3;
    if (n % 5 == 0) return 5;
    for (uint64_t c = 1; c < n; c++) {
        uint64_t x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (mul_mod(x, x, n) + c) % n;
            y = (mul_mod(y, y, n) + c) % n;
            y = (mul_mod(y, y, n) + c) % n;
            uint64_t diff = x > y ? x - y : y - x;
            d = gcd_u64(diff, n);
        }
        if (d != n) return d;
    }
    return n;
}

static uint64_t find_nontrivial_divisor(uint64_t n) {
    if (n < 4) return 0;
    static const uint64_t small[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
        127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251
    };
    for (size_t i = 0; i < sizeof(small) / sizeof(small[0]); i++) {
        if (n % small[i] == 0 && small[i] < n) return small[i];
    }
    if (is_prime_u64(n)) return 0;
    uint64_t d = pollard_rho(n);
    while (d == n) d = pollard_rho(n);
    return d;
}

static void factor_rec(uint64_t n, uint64_t *factors, int *nf) {
    if (n <= 1) return;
    if (is_prime_u64(n)) {
        factors[(*nf)++] = n;
        return;
    }
    uint64_t d = find_nontrivial_divisor(n);
    factor_rec(d, factors, nf);
    factor_rec(n / d, factors, nf);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

typedef struct {
    uint64_t p;
    int e;
} PrimePow;

static int factor_grouped(uint64_t n, PrimePow *out) {
    uint64_t raw[64];
    int nf = 0;
    factor_rec(n, raw, &nf);
    qsort(raw, (size_t)nf, sizeof(uint64_t), cmp_u64);
    int ng = 0;
    for (int i = 0; i < nf; i++) {
        if (ng > 0 && out[ng - 1].p == raw[i]) {
            out[ng - 1].e++;
        } else {
            out[ng].p = raw[i];
            out[ng].e = 1;
            ng++;
        }
    }
    return ng;
}

static uint64_t find_lucas_witness(uint64_t p, const PrimePow *fac, int ng) {
    for (uint64_t a = 2; a < p; a++) {
        if (pow_mod(a, p - 1, p) != 1) continue;
        bool ok = true;
        for (int i = 0; i < ng; i++) {
            if (pow_mod(a, (p - 1) / fac[i].p, p) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) return a;
    }
    return 0;
}

static bool verify_pratt_node(uint64_t p, uint64_t a, const PrimePow *fac, int ng) {
    if (p < 2 || a < 2 || a >= p) return false;
    if (pow_mod(a, p - 1, p) != 1) return false;
    u128 prod = 1;
    for (int i = 0; i < ng; i++) {
        if (fac[i].p < 2 || fac[i].e < 1) return false;
        if (!is_prime_u64(fac[i].p)) return false;
        if (pow_mod(a, (p - 1) / fac[i].p, p) == 1) return false;
        for (int j = 0; j < fac[i].e; j++) {
            prod *= (u128)fac[i].p;
            if (prod > (u128)(p - 1)) return false;
        }
    }
    return prod == (u128)(p - 1);
}

static bool build_and_print_pratt(uint64_t p, int depth, bool emit) {
    if (p < 1000) {
        if (!is_prime_u64(p)) return false;
        if (emit) printf("small(%" PRIu64 ")", p);
        return true;
    }
    PrimePow fac[32];
    int ng = factor_grouped(p - 1, fac);
    uint64_t a = find_lucas_witness(p, fac, ng);
    if (!verify_pratt_node(p, a, fac, ng)) return false;
    if (emit) printf("node(%" PRIu64 ",%" PRIu64 ",[", p, a);
    for (int i = 0; i < ng; i++) {
        if (emit && i > 0) printf(",");
        if (emit) printf("(");
        if (!build_and_print_pratt(fac[i].p, depth + 1, emit)) return false;
        if (emit) printf(",%d)", fac[i].e);
    }
    if (emit) printf("])");
    return true;
}

static int run_self_test(void) {
    /* 1. Small exact values of f(n) */
    const struct { uint64_t n; int expected; } cases[] = {
        {0, 0}, {1, 0}, {2, 0}, {3, 1}, {4, 2}, {5, 1},
        {6, 2}, {7, 2}, {8, 1}, {9, 2}, {15, 3}, {18, 2}, {19, 3}
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        int got = count_f(cases[i].n);
        if (got != cases[i].expected) {
            fprintf(stderr, "SELF_TEST_FAIL: f(%" PRIu64 ") = %d, expected %d\n",
                    cases[i].n, got, cases[i].expected);
            return 1;
        }
    }

    /* 2. Erdős (1950) covering congruence residue mod 2 * 5592405 */
    const uint64_t M = 5592405ULL;
    const uint64_t r0 = 2036812ULL; /* exact CRT solution mod 5592405 */
    if (r0 % 3 != 1 || r0 % 5 != 2 || r0 % 7 != 1 ||
        r0 % 13 != 11 || r0 % 17 != 8 || r0 % 241 != 121) {
        fprintf(stderr, "SELF_TEST_FAIL: r0 CRT mismatch\n");
        return 1;
    }
    const uint64_t n0 = (r0 & 1ULL) ? r0 : (r0 + M);
    for (uint64_t t = 0; t < 300; t++) {
        uint64_t n = n0 + 2ULL * M * t;
        if (count_f(n) != 0) {
            fprintf(stderr, "SELF_TEST_FAIL: covering progression failed at n=%" PRIu64 "\n", n);
            return 1;
        }
    }

    /* 3. Planted failure A: Carmichael composite 561 must fail primality & Pratt check */
    if (is_prime_u64(561)) {
        fprintf(stderr, "SELF_TEST_FAIL: planted composite 561 passed is_prime_u64\n");
        return 1;
    }
    PrimePow fake_fac[4] = {{2, 4}, {5, 1}, {7, 1}};
    if (verify_pratt_node(561, 2, fake_fac, 3)) {
        fprintf(stderr, "SELF_TEST_FAIL: planted composite 561 passed verify_pratt_node\n");
        return 1;
    }

    /* 4. Planted failure B: false claim f(2m) <= 1 must fail at m = 2 (n = 4) */
    uint64_t even_cex = 0;
    for (uint64_t m = 0; m <= 10; m++) {
        if (count_f(2 * m) > 1) {
            even_cex = 2 * m;
            break;
        }
    }
    if (even_cex != 4) {
        fprintf(stderr, "SELF_TEST_FAIL: planted even bound failure not caught at n=4 (got %" PRIu64 ")\n",
                even_cex);
        return 1;
    }

    /* 5. Planted failure C: perturbed covering residue n0 + 2 must yield f(n) > 0 */
    bool found_nonzero = false;
    for (uint64_t t = 0; t < 200; t++) {
        if (count_f(n0 + 2 + 2ULL * M * t) > 0) {
            found_nonzero = true;
            break;
        }
    }
    if (!found_nonzero) {
        fprintf(stderr, "SELF_TEST_FAIL: planted perturbed residue n0+2 did not trigger f(n)>0\n");
        return 1;
    }

    /* 6. Planted failure D: missing prime factor in Pratt node for prime 1009 */
    PrimePow incomplete_fac[2] = {{2, 4}, {3, 2}}; /* omits factor 7 of 1008 */
    if (verify_pratt_node(1009, 11, incomplete_fac, 2)) {
        fprintf(stderr, "SELF_TEST_FAIL: incomplete Pratt factorization passed for 1009\n");
        return 1;
    }
    if (!build_and_print_pratt(1009, 0, false)) {
        fprintf(stderr, "SELF_TEST_FAIL: valid Pratt certificate failed for 1009\n");
        return 1;
    }

    printf("SELF_TEST: PASS (small_cases=13, erdos_covering_terms=300, planted_failures_caught=4, pratt_ok=1)\n");
    return 0;
}

static int run_search(uint64_t primorial, uint64_t max_t, uint64_t max_n) {
    if (max_n > (1ULL << 61)) {
        fprintf(stderr, "ERROR: max_n must be <= 2^61 to prevent shift overflow\n");
        return 2;
    }
    /* Sieve primes for fast bitmask filtering */
    static const uint32_t sieve_p[] = {
        29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
        101, 103, 107, 109, 113, 127
    };
    const int ns = (int)(sizeof(sieve_p) / sizeof(sieve_p[0]));
    /* For each sieve prime q, precompute mask of k in 0..61 such that 2^k == r (mod q) */
    uint64_t kill_mask[22][128];
    uint32_t rem[22];
    uint32_t step[22];
    bool active[22];

    for (int i = 0; i < ns; i++) {
        uint32_t q = sieve_p[i];
        active[i] = (primorial % q != 0);
        memset(kill_mask[i], 0, sizeof(kill_mask[i]));
        uint32_t pw = 1 % q;
        for (int k = 0; k < 62; k++) {
            kill_mask[i][pw] |= (1ULL << k);
            pw = (pw * 2U) % q;
        }
        rem[i] = (uint32_t)(primorial % q);
        step[i] = (uint32_t)((2ULL * (u128)primorial) % q);
    }

    uint64_t best_n = 0;
    int best_f = 19; /* beat EPAD exhaustive max_{n <= 10^9} f(n) = 19 */
    uint64_t scanned = 0;
    uint64_t mr_candidates = 0;

    for (uint64_t t = 0; t < max_t; t++) {
        u128 n128 = (u128)(2ULL * t + 1ULL) * (u128)primorial;
        if (n128 > (u128)max_n) break;
        uint64_t n = (uint64_t)n128;
        scanned++;

        int L = nat_log2(n);
        /* k = 0 gives n - 1 which is even > 2, never prime (for odd n >= 5) */
        uint64_t avail = ((1ULL << (L + 1)) - 1ULL) ^ 1ULL;
        if ((1ULL << L) == n) avail ^= (1ULL << L);

        for (int i = 0; i < ns; i++) {
            if (active[i]) {
                avail &= ~kill_mask[i][rem[i]];
            }
            uint32_t r = rem[i] + step[i];
            if (r >= sieve_p[i]) r -= sieve_p[i];
            rem[i] = r;
        }

        int surv = __builtin_popcountll(avail);
        /* +1 slack in case n - 2^L equals a tiny sieve prime <= 127 */
        if (surv + 1 > best_f) {
            mr_candidates++;
            int cnt = 0;
            int rem_surv = surv;
            uint64_t m = avail;
            while (m != 0) {
                int k = __builtin_ctzll(m);
                m &= (m - 1ULL);
                rem_surv--;
                uint64_t cand = n - (1ULL << k);
                if (is_prime_u64(cand)) {
                    cnt++;
                }
                if (cnt + rem_surv + 1 <= best_f) break;
            }
            if (cnt + 1 > best_f) {
                /* Double-check exact f(n) across ALL k = 0..L */
                int exact = count_f(n);
                if (exact > best_f) {
                    best_f = exact;
                    best_n = n;
                    printf("RECORD n=%" PRIu64 " f=%d log2=%d t=%" PRIu64 "\n",
                           best_n, best_f, L, t);
                    fflush(stdout);
                }
            }
        }
    }

    if (best_n > 0) {
        printf("SUMMARY primorial=%" PRIu64 " scanned=%" PRIu64 " mr_candidates=%" PRIu64
               " found=true best_n=%" PRIu64 " best_f=%d\n",
               primorial, scanned, mr_candidates, best_n, best_f);
    } else {
        printf("SUMMARY primorial=%" PRIu64 " scanned=%" PRIu64 " mr_candidates=%" PRIu64
               " found=false threshold_f=%d\n",
               primorial, scanned, mr_candidates, best_f);
    }

    if (best_n > 0) {
        int L = nat_log2(best_n);
        printf("WITNESS_BEGIN n_star=%" PRIu64 " f_star=%d log2=%d\n", best_n, best_f, L);
        for (int k = 0; k <= L; k++) {
            uint64_t val = best_n - (1ULL << k);
            if (is_prime_u64(val)) {
                printf("PRIME k=%d p=%" PRIu64 " pratt=", k, val);
                if (!build_and_print_pratt(val, 0, true)) {
                    fprintf(stderr, "ERROR: Pratt cert generation failed for %" PRIu64 "\n", val);
                    return 1;
                }
                printf("\n");
            } else {
                uint64_t d = find_nontrivial_divisor(val);
                printf("COMPOSITE k=%d val=%" PRIu64 " div=%" PRIu64 "\n", k, val, d);
            }
        }
        printf("WITNESS_END\n");
    }
    return 0;
}

static bool parse_u64_strict(const char *s, uint64_t *out) {
    if (!s || *s == '\0') return false;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return false;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0') return false;
    *out = (uint64_t)v;
    return true;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    /* Default: P10 = 3*5*7*11*13*17*19*23*29*31 = 100280245065 */
    uint64_t primorial = 100280245065ULL;
    uint64_t max_t = 5000000ULL;
    uint64_t max_n = 1000000000000000ULL; /* 10^15 (<= 50 bits) */
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--primorial") == 0 && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], &primorial) || primorial == 0) {
                fprintf(stderr, "ERROR: invalid --primorial (expected positive decimal integer)\n");
                return 2;
            }
        } else if (strcmp(argv[i], "--max-t") == 0 && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], &max_t)) {
                fprintf(stderr, "ERROR: invalid --max-t (expected decimal integer)\n");
                return 2;
            }
        } else if (strcmp(argv[i], "--max-n") == 0 && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], &max_n)) {
                fprintf(stderr, "ERROR: invalid --max-n (expected decimal integer)\n");
                return 2;
            }
        } else {
            fprintf(stderr, "Usage: %s [--self-test] [--primorial P] [--max-t T] [--max-n N]\n",
                    (argc > 0 && argv && argv[0]) ? argv[0] : "search_236");
            return 2;
        }
    }
    return run_search(primorial, max_t, max_n);
}
