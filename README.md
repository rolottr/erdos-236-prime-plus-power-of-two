# Erdős Problem #236 — Lean 4 Partial Theorems and Kernel-Verified Record Witness

**Status:** Partial results only — the full Erdős Problem #236 conjecture (`f(n) = o(log n)` as `n → ∞` over all `n : ℕ`) remains **open**.

> **Update (2026-12-21).** A kernel-checked link to the pinned upstream statement was added and is gated by `verify.sh`: the library's `f` and the library's statement of the problem are compared with the pinned file `FormalConjectures/ErdosProblems/236.lean` (formal-conjectures at commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`) in the Lean kernel. See "Kernel-Checked Link to the Pinned Upstream Statement". `f(n) = o(log n)` is still open. The bridge was independently reviewed before publication, by a blind statement check and an independent blind audit (see "AI involvement"): an AI review of a partial transfer of the statement, not human peer review and not a solution.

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
   - `f_defeq_upstream` (local transcription check via `rfl`; the kernel comparison with the pinned upstream definition is `scripts/upstream_audit.py`, see below), `f_small_values`, `witness_even_sharp`, `witness_erdos_1950_first_odd`, `witness_modular_sieve_hypotheses`, `witness_density_one_set`, and `witness_record_beats_epad`.
7. **Kernel-checked link to the pinned upstream statement (`Erdos236.UpstreamCheck`, `Erdos236.UpstreamPinned`, `scripts/upstream_audit.py`):** see the section below.


## What Is Not Claimed

- The unrestricted conjecture **`f(n) = o(log n)` as `n → ∞`** is not proved or refuted here; it remains open — equivalently, for every `ε > 0`, there exists `N` such that every integer `n ≥ N` satisfies `f(n) ≤ ε log n`. What is proved (the even bound, the average bound, the density-1 results and the zero progression) leaves open a set of odd integers of density zero on which `f(n)` is not known to be `o(log n)`.
- The kernel-checked link covers the definitions of `f` and of the statement, and an extract of the statement (its restriction to even arguments, the record count, the bounds). It does not prove `upstreamStatement` itself, and the gate's `--bridge` check does not apply.
- The record count `f(397,765,703,540,370,165) = 26` is not a claim of a global maximum of `f`.
- The independent review described under "AI involvement" is an AI review of a partial transfer of the statement: it is not human peer review, and it is not a solution of Erdős Problem #236.

## Prior Work & References

Checked on 2026-12-21: the problem page and the trackers below, the pinned upstream file and its pull requests, the two Lean collections listed last, arXiv, Zenodo, OEIS and the Palomar registry. The problem is listed as open wherever a status is given, and no arXiv paper, Zenodo record or registry entry on it was found.

- N. P. Romanoff (1934), *Über einige Sätze der additiven Zahlentheorie*, Math. Ann. 109, 668–678.
- P. Erdős (1950), *On integers of the form `2^k + p` and some related problems*, Summa Brasil. Math. 2, 113–123.
- R. Crocker (1971), *On the sum of a prime and of two powers of two*, Pacific J. Math. 36, 103–107.
- [Erdős Problems #236](https://erdosproblems.com/236): open in the [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) database and on [`erdosproblemaday.com`](https://erdosproblemaday.com/problem/236); [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/236.lean) (statement added by [PR #450](https://github.com/google-deepmind/formal-conjectures/pull/450), merged 2025-08-13); related sequences [OEIS A039669](https://oeis.org/A039669) and [OEIS A109925](https://oeis.org/A109925).
- [`erdosproblemaday.com/report/236`](https://erdosproblemaday.com/report/236) (2026-07-26): exhaustive computation establishing `max_{n ≤ 10^9} f(n) = 19`.
- **Concurrent Lean work on the same statement** (read on 2026-12-21; neither is used here):
  - **conjectures.io**: one contribution for `Erdos236.erdos_236` ([index](https://github.com/conjectures-io/conjectures-contribution/blob/5776e5243a4805741ecf07cd24d1a9d158c3aa6d/contributions/erdos-236/index.md), added 2026-09-01), *Finite-cover API, even-input little-o, and an odd zero progression for Erdős 236* ([Lean source](https://github.com/conjectures-io/conjectures-contribution/blob/5776e5243a4805741ecf07cd24d1a9d158c3aa6d/contributions/erdos-236/2a366f4052a2d4025c68cc2b8ab17c71f4813f32df74d7a6c1bc249a6ae1dca4/script.lean), [source notes](https://github.com/conjectures-io/conjectures-contribution/blob/5776e5243a4805741ecf07cd24d1a9d158c3aa6d/contributions/erdos-236/2a366f4052a2d4025c68cc2b8ab17c71f4813f32df74d7a6c1bc249a6ae1dca4/sources.md)). It proves `f n ≤ 2` for every even `n`, with the little-`o` statement along the even inputs: the same bound as `f_even_le_two` and `erdos_236_even` here. It also proves `f (509203 + (2^24 − 1) · t) = 0` for every `t`, a zero progression built on the same six covering primes `{3, 5, 7, 13, 17, 241}` as the Erdős progression here (`f (7629217 + 11184810 · t) = 0`), with another modulus and residue, and it states a reusable finite-cover bound. The average-order, density-1, modular-sieve and record results of this repository have no counterpart in it.
  - **Left-to-Solve**: the [problem page](https://wiki.lefttosolve.com/api/problem/Erdos236.erdos_236) lists four Lean reductions of `Erdos236.erdos_236` in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) (routes R1, R2, R3 and R5; for example [`R1`](https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/reductions/Erdos236.erdos_236.R1.lean)), and the problem as open. Each reduction derives the statement from two hypotheses; the bridging hypothesis is proved and the other is open: in R1 and R2 it is the pointwise bound itself in another form (`K · f(n) ≤ ⌊log₂ n⌋` for all large `n`, for every `K ≥ 1`), in R3 and R5 the complementary case, that of the integers `n` that are not a power of `2` modulo every one of certain small moduli. The declarations listed are reductions and lemmas for them; no unconditional bound on `f` is proved there.

## How to verify

```bash
lake exe cache get
bash verify.sh
```

On a fresh clone, `lake exe cache get` fetches the compiled Mathlib, and `verify.sh` then also compiles the pinned `formal_conjectures` package. [GitHub Actions](https://github.com/rolottr/erdos-236-prime-plus-power-of-two/actions/workflows/verify.yml) runs these two steps, after installing elan, on every push to `main`, on a clean runner without any restored build; the run for commit `063809e7` took 9 m 55 s ([run 50872158416](https://github.com/rolottr/erdos-236-prime-plus-power-of-two/actions/runs/50872158416)).

`verify.sh` runs:
1. `scripts/lean_gate.py` auditing all 54 public theorems and lemmas in `Erdos236.Main` and `Erdos236.Witnesses` (with `leanchecker` replay and axiom audit), then the same gate for `Erdos236.UpstreamCheck` and for `Erdos236.UpstreamPinned`, through `scripts/gate_upstream.py` (which first runs the source scan with nothing accepted and checks that the only flagged construct is the quoted numeric component of the upstream module name on its import line), then `scripts/upstream_audit.py --self-test` and `scripts/upstream_audit.py` (the kernel comparison with the pinned upstream file), then `scripts/bridge_check.py --self-test` and `scripts/bridge_check.py` (planted failures and their corrected twins).
2. `python3 -O checks/236_check.py --self-test` (6 planted failures caught) and `python3 -O checks/236_check.py` (verifying `f(n)` up to `50,000`, `M = 5,592,405`, `recordN = 397,765,703,540,370,165` with `f = 26`, and `compactN = 53,348,978,828,145` with `f = 24`).
3. `logs/` holds the recorded outputs of these steps from this commit's code, run on a single-CPU Linux machine: `lean_gate.log`, `lean_gate_upstream.log`, `upstream_audit.log`, `bridge_check.log`, `236_check*.log`, `search_236_selftest.log`.
4. `search/search_236.c` compiled with `-O2 -Wall -Wextra -Werror` and executed with `--self-test` (13 small cases, 300 Erdős covering terms, 4 planted failures caught, Pratt self-check). To reproduce the certified `f = 26` witness (`t = 1,983,270`, `--max-t` is exclusive), run:
   ```bash
   cc -O2 -Wall -Wextra -Werror search/search_236.c -lm -o /tmp/search_236
   /tmp/search_236 --primorial 100280245065 --max-t 1983271 --max-n 397765703540370165
   ```

## Kernel-Checked Link to the Pinned Upstream Statement

`google-deepmind/formal-conjectures` is a Lake dependency, pinned to commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (`lakefile.toml`, `lake-manifest.json`; it pins the same Mathlib commit as this repository). Upstream's `Erdos236.f` and this library's `Erdos236.f` have the same name, and Lean refuses a module that imports two declarations of the same constant, so no module can import both: **a direct import next to the library is impossible, and only a pinned extract, checked out of band, is possible.** The link is made in two steps.

1. `Erdos236/UpstreamCheck.lean` (imports only this library): `upstreamStatement` is the pinned statement `Erdos236.erdos_236` written with the library's `f`; `upstreamStatementOnEvens` is its restriction to even arguments, and `upstreamStatementOnEvens_of_upstreamStatement` shows the upstream statement gives that restriction, which holds (`upstreamStatementOnEvens_holds`). `f_recordN_eq` is the concrete count `f 397765703540370165 = 26`; `f_even_le_two`, `sum_f_le_fifteen_mul` and `erdos_1950_odd_ap_zero` restate the bounds. `controlMisreadF` and `controlMisreadStatement` are planted misreadings for the audit (exponents shifted by one; big `O` for little `o`).
2. `Erdos236/UpstreamPinned.lean` imports only the upstream file, so that Lake builds it. `scripts/upstream_audit.py` runs `scripts/lean/UpstreamAudit.lean` with the toolchain's own `lean`, as `scripts/lean_gate.py` runs its axiom audit: the upstream module and the library's module are loaded as two separate environments, as data, and the kernel compares
   - upstream's `Erdos236.f` with the library's `Erdos236.f`: their types (definitional equality), their universe parameters, and their values (definitional equality);
   - the type of upstream's `Erdos236.erdos_236` with `upstreamStatement` (definitional equality);
   - and, as controls that must not compare equal, the two planted misreadings.
   Both upstream declarations must be declared in `FormalConjectures.ErdosProblems.«236»`. The audit also checks that nothing is shadowed: every constant the upstream expressions mention, transitively (1,814 for `f`, 15,905 for the statement at the pinned commit), must be the same declaration (kind, universe parameters, type and value) in both environments, except the audited names themselves; a constant of the upstream expression missing from the library environment is a failure. A declaration that is attributed to different modules in the two environments is reported as a note, not a failure, when its type and value are identical (Lean generates some equation lemmas on demand and attributes them to the module that first triggers them).
   The audit's self-test rejects six altered lists of audit lines, and five real audit runs on planted mis-mappings (a misreading offered as the library definition or as the library statement, a mis-mapped local name, a non-definition offered as the library definition, an equal pair offered as a control), each of which must make the Lean audit itself exit with a failure line.

Not proved: `upstreamStatement` itself. The gate's `--bridge` check compares a bridge theorem's type with the full upstream statement (or its negation) and therefore does not apply; `verify.sh` prints `statement fidelity: not kernel-checked (no --bridge)` for that reason. The gate still builds both modules, replays them with `leanchecker`, checks the pins of the upstream package, and audits the axioms of the six bridge theorems (at most `propext`, `Classical.choice`, `Quot.sound`); the two modules are gated in separate runs because they cannot share an environment.

Controls (`checks/bridge/`, run by `scripts/bridge_check.py`): `Negative.lean` holds five planted claims with plausible proofs that the kernel must reject (the even case presented as the full statement; big `O` presented as little `o`; the record count stated as `25`; the even bound stated as `1`; the shifted exponent range identified with `f`). A block that fails for another reason (an unknown name, a syntax error) is rejected by the harness, and the controls are compiled with auto-bound implicit variables switched off. `Positive.lean` holds the corrected twins and asserts the binder counts of the six bridge theorems. `--self-test` plants five harness failures and requires each to be rejected.

## AI involvement

The reviews named here were performed by AI models. None of them is a human peer review, and none is a solution of Erdős Problem #236.

- **Bridge (2026-12-21).** `Erdos236/UpstreamCheck.lean`, `Erdos236/UpstreamPinned.lean`, the audit and the controls were drafted with GLM-5.4 (Z.ai) under the owner's direction. The commit was staged, tested cold in CI and pushed by a GLM-5.4 worker under the owner's direction.
- **Independent review of the bridge, before publication.**
  - *Blind statement check.* A fresh reader (Gemini, Google DeepMind) received only the anonymized statements of the bridge, without the repository, the proofs, the mapping or any review, translated them back into mathematics, and only afterwards compared them with the pinned upstream files. Its verdict for this repository: a faithful partial bridge with its misreadings kept apart as controls, no statement to fix, and no solution of the problem.
  - *Independent blind audit.* A second reviewer (Gemini), in an isolated workspace and without running Lean, audited the frozen candidate's source and its raw verification logs: the proofs, the comparison with the pinned upstream definitions, the planted-failure controls and the axioms passed. The audit's one release condition, a cold CI run of the new dependency on a clean runner, was met before the push to `main` and again on `main` ([run 50872158416](https://github.com/rolottr/erdos-236-prime-plus-power-of-two/actions/runs/50872158416)).
- **Original release (`v0.1.0`, 2026-12-20).** The library, the checks and the search program were published as the first commit; the tools or models used to draft them are not recorded in this repository.
- **Evidence.** The statement-check report, the audit report, the cold CI logs and the push receipts are kept in the maintainers' private evidence record (reference `6f2a8bdb`) and are available on request.

## License

Apache-2.0 (see `LICENSE` and `NOTICE`). Author: Nicolas Fernando Martini (`nmartini.dev@gmail.com`).
