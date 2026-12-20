import Erdos236.Basic
import Erdos236.AverageOrder
import Erdos236.Covering
import Erdos236.ModularSieve
import Erdos236.PrattCore
import Erdos236.PrattRecord

/-!
# Erdős Problem #236 — Main Entry Point

Re-exports all formalized results on `Erdos236.f n` (the number of solutions to
`n = p + 2 ^ k` with `p` prime and `k ≥ 0`):
1. `Erdos236.Basic`: `Finset.card` equivalence, trivial ceiling `f n ≤ Nat.log2 n + 1`,
   even-parity bound `f (2 * m) ≤ 2`, and even-integer closure `erdos_236_even`.
2. `Erdos236.AverageOrder`: double counting, elementary Chebyshev `π(N) ≤ 5 N / log N`,
   average order `∑_{n=1}^N f n ≤ 15 N`, Markov inequality, and natural density-1 closure
   (`erdos_236_density_one`, `densityOneSet_density_one`, `densityOneSet_isLittleO`).
3. `Erdos236.Covering`: Erdős (1950) mod-24 covering-congruence theorem yielding the infinite
   odd arithmetic progression `7629217 + 11184810 * t` with `f n = 0`.
4. `Erdos236.ModularSieve`: general periodic modular sieve and concrete bounds for `3 ∤ n`,
   `5 ∤ n`, disjoint `{3, 5}` (`1/4` slope), independent `{3, 7}` (`1/3` slope),
   `{3, 17}` (`3/8` slope), `{3, 5, 7}` (`1/6` slope), plus the `{3, 5}` overlap obstruction.
5. `Erdos236.PrattCore` & `Erdos236.PrattRecord`: pure-kernel Pratt/Lucas verifier and
   record witness `f 397765703540370165 = 26` beating `max_{n ≤ 10^9} f(n) = 19`.
-/
