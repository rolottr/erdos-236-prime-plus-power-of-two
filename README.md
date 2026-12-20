# Erdős Problem #236 — Lean 4 Partial Theorems and Kernel-Verified Record Witness

**Status:** Partial results only — the full Erdős Problem #236 conjecture (`f(n) = o(log n)` as `n → ∞` over all `n : ℕ`) remains **open**.

This repository formalizes unconditional partial results and a pure-kernel Pratt/Lucas record certificate for **Erdős Problem #236** (`Erdos236.f n`, the number of representations `n = p + 2^k` with `p` prime and `k ≥ 0`), matching the definition in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/236.lean) (PR #450):

```lean
def f (n : ℕ) : ℕ :=
  ((List.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2^k))).length
```

## Main Verified Results

All 54 public theorems and lemmas pass Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) with zero `sorry`, zero `admit`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Even-parity closure (`Erdos236.Basic`):**
   - `f_eq_card_filter`, `two_pow_lt_of_prime_sub`, `lt_log2_add_one_of_prime_sub`, and the trivial ceiling `f_le_log2_add_one` (`f n ≤ Nat.log2 n + 1`).
   - `f_even_le_two`: for all `m : ℕ`, `f (2 * m) ≤ 2` (attained at `2 * 2 = 4`, `2 * 3 = 6`, `2 * 9 = 18`, proved in `witness_even_sharp`).
   - `erdos_236_even`: unconditional closure `f (2 * m) = o(log (2 * m))` along all even integers.

2. **Average order `O(1)` and natural density-1 closure (`Erdos236.AverageOrder`):**
   - `sum_f_le_log2_mul_primeCounting`: `∑ n ∈ Icc 1 N, f n ≤ (Nat.log2 N + 1) * Nat.primeCounting N`.
   - `chebyshev_primeCounting_le`: elementary Chebyshev upper bound `π(N) ≤ 5 N / log N` for `N ≥ 2` via Mathlib's `Chebyshev.theta_le_log4_mul_x`.
   - `sum_f_le_fifteen_mul`: `∑ n ∈ Icc 1 N, f n ≤ 15 * N` for all `N`.
   - `markov_f_ge_le`, `erdos_236_density_zero_exceptions`, `erdos_236_density_one`: natural density-1 closure per `ε > 0`.
   - `densityOneSet_isLittleO` and `densityOneSet_density_one`: a single explicit computable natural-density-1 set `S = {n : ℕ | f n ^ 2 ≤ Nat.log2 n}` on which `f n = o(log n)`.

3. **Erdős (1950) covering-congruence progression (`Erdos236.Covering`):**
   - `covering_mod_24`: formalization of the mod-24 covering system `{0 mod 2, 0 mod 3, 1 mod 4, 3 mod 8, 7 mod 12, 23 mod 24}` paired with primes `{3, 7, 5, 17, 13, 241}` (product `M = 5,592,405`).
   - `erdos_1950_odd_ap_zero` and `erdos_1950_infinitely_many_odd_zero`: every odd integer `7,629,217 + 11,184,810 * t` satisfies `f n = 0` (first term witnessed in `witness_erdos_1950_first_odd`).

4. **Periodic modular sieve bounds (`Erdos236.ModularSieve`):**
   - General periodic sieve theorems (`f_le_of_periodic_sieve`, `f_le_of_periodic_sieve_exc_one`, `f_le_of_periodic_sieve_exc_two`) and six concrete upper bounds (writing `L = Nat.log2 n = ⌊log₂ n⌋`):
     - `f_le_of_not_three_dvd` (`3 ∤ n`): `f n ≤ ⌊L / 2⌋ + 2`
     - `f_le_of_not_five_dvd` (`5 ∤ n`): `f n ≤ ⌊3 L / 4⌋ + 3`
     - `f_le_of_mod_fifteen_disjoint` (`n % 15 ∈ {7, 11, 13, 14}`): `f n ≤ ⌊L / 4⌋ + 2`
     - `f_le_of_not_three_dvd_and_mod_seven` (`3 ∤ n`, `n % 7 ∈ {1, 2, 4}`): `f n ≤ ⌊L / 3⌋ + 3`
     - `f_le_of_mod_three_and_seventeen` (`n % 3 = 1` and `n % 17 = 2`, or the symmetric mod-51 class in `Erdos236/ModularSieve.lean`): `f n ≤ ⌊3 (L + 4) / 8⌋ + 2`
     - `f_le_of_mod_105_sieve` (`n % 15 ∈ {7, 11, 13, 14}` and `n % 7 ∈ {1, 2, 4}`): `f n ≤ ⌊L / 6⌋ + 4`
   - `mod15_pow2_surviving_residues`: explicit characterization of the `{3, 5}` overlap obstruction.

5. **Pure-kernel Pratt/Lucas record witness (`Erdos236.PrattCore`, `Erdos236.PrattRecord`):**
   - Soundness of a kernel-checked Pratt/Lucas primality and composite-witness verifier (`powModAux_eq`, `noDivisorsAux_sound`, `prime_of_noDivisorsAux`, `prime_of_checkCert`, `checkFactors_sound`, `f_eq_countPrimes_of_checkEntries`).
   - `recordN_gt_billion`, `f_recordN_eq`, `recordF_le_f_recordN`, `exists_f_gt_nineteen`: certifies the high-multiplicity witness
     **`f(397,765,703,540,370,165) = 26`** across all 59 exponents `0 ≤ k ≤ 58`, strictly exceeding `max_{n ≤ 10^9} f(n) = 19` reported on `erdosproblemaday.com/report/236` (note: `397,765,703,540,370,165 > 10^9`, so this does not contradict the `n ≤ 10^9` exhaustive maximum, and no global maximality is claimed).

6. **Non-vacuity witnesses (`Erdos236.Witnesses`):**
   - `f_defeq_upstream` (local transcription check via `rfl`; not a `--bridge` import of `formal-conjectures`), `f_small_values`, `witness_even_sharp`, `witness_erdos_1950_first_odd`, `witness_modular_sieve_hypotheses`, `witness_density_one_set`, and `witness_record_beats_epad`.

## What Remains Open

The unrestricted conjecture **`f(n) = o(log n)` as `n → ∞`** remains open — equivalently, for every `ε > 0`, there exists `N` such that every integer `n ≥ N` satisfies `f(n) ≤ ε log n`.

## Prior Work & References

- N. P. Romanoff (1934), *Über einige Sätze der additiven Zahlentheorie*, Math. Ann. 109, 668–678.
- P. Erdős (1950), *On integers of the form `2^k + p` and some related problems*, Summa Brasil. Math. 2, 113–123.
- R. Crocker (1971), *On the sum of a prime and of two powers of two*, Pacific J. Math. 36, 103–107.
- [Erdős Problems #236](https://erdosproblems.com/236), [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/236.lean), and related sequences [OEIS A039669](https://oeis.org/A039669) and [OEIS A109925](https://oeis.org/A109925).
- [`erdosproblemaday.com/report/236`](https://erdosproblemaday.com/report/236) (2026-07-26): exhaustive computation establishing `max_{n ≤ 10^9} f(n) = 19`.

## Reproducible Verification

```bash
lake exe cache get
bash verify.sh
```

`verify.sh` runs:
1. `scripts/lean_gate.py` auditing all 54 public theorems and lemmas in `Erdos236.Main` and `Erdos236.Witnesses` (with `leanchecker` replay and axiom audit).
2. `python3 -O checks/236_check.py --self-test` (6 planted failures caught) and `python3 -O checks/236_check.py` (verifying `f(n)` up to `50,000`, `M = 5,592,405`, `recordN = 397,765,703,540,370,165` with `f = 26`, and `compactN = 53,348,978,828,145` with `f = 24`).
3. `search/search_236.c` compiled with `-O2 -Wall -Wextra -Werror` and executed with `--self-test` (13 small cases, 300 Erdős covering terms, 4 planted failures caught, Pratt self-check). To reproduce the certified `f = 26` witness (`t = 1,983,270`, `--max-t` is exclusive), run:
   ```bash
   cc -O2 -Wall -Wextra -Werror search/search_236.c -lm -o /tmp/search_236
   /tmp/search_236 --primorial 100280245065 --max-t 1983271 --max-n 397765703540370165
   ```

## License

Apache-2.0 (see `LICENSE` and `NOTICE`). Author: Nicolas Fernando Martini (`nmartini.dev@gmail.com`).
