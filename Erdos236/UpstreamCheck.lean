/-
Copyright the contributors of this file.
Licensed under the Apache License, Version 2.0 (see LICENSE). This module quotes the statement of
google-deepmind/formal-conjectures (Copyright the Formal Conjectures Authors), pinned to a commit in
`lakefile.toml`; that statement is Apache-2.0 (see NOTICE).
-/
import Erdos236.Main
import Erdos236.Witnesses

/-!
# Kernel-checked link to the pinned upstream statement

`FormalConjectures/ErdosProblems/236.lean` at the pinned commit defines `Erdos236.f` and states
`Erdos236.erdos_236`: `f = o (log)`. Upstream's `f` and this library's `f` have the same name, and Lean refuses
to import two modules that declare the same constant, so no module can import both. This module therefore
writes the link with the library's `f`, and `scripts/upstream_audit.py` checks it against the pinned file in
the kernel, out of band:

* the value of upstream's `Erdos236.f` is definitionally equal to the value of the library's `Erdos236.f`;
* the type of upstream's `Erdos236.erdos_236` is definitionally equal to `upstreamStatement`;
* the planted misreadings `controlMisreadF` and `controlMisreadStatement` are not definitionally equal to
  those upstream declarations.

What is proved here about `upstreamStatement`: its restriction to even arguments, the record count, and the
library's headline bounds. Not proved: `upstreamStatement` itself.
-/

namespace Erdos236.UpstreamCheck

open Filter Asymptotics

/-- The pinned upstream statement `Erdos236.erdos_236`, written with the library's `f`: `f n = o (log n)`. -/
def upstreamStatement : Prop :=
  (fun n => (f n : ℝ)) =o[atTop] (fun n => Real.log (n : ℝ))

/-- Planted misreading for the audit: big `O` for little `o`. It must not be definitionally equal to the
pinned statement. -/
def controlMisreadStatement : Prop :=
  (fun n => (f n : ℝ)) =O[atTop] (fun n => Real.log (n : ℝ))

/-- Planted misreading for the audit: exponents shifted by one. It must not be definitionally equal to
upstream's `Erdos236.f`. -/
def controlMisreadF (n : ℕ) : ℕ :=
  ((List.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ (k + 1)))).length

/-- The upstream statement restricted to even arguments. -/
def upstreamStatementOnEvens : Prop :=
  (fun m : ℕ => (f (2 * m) : ℝ)) =o[atTop] (fun m : ℕ => Real.log ((2 * m : ℕ) : ℝ))

/-- The upstream statement gives its restriction to even arguments. -/
theorem upstreamStatementOnEvens_of_upstreamStatement :
    upstreamStatement → upstreamStatementOnEvens := by
  intro h
  have hk : Tendsto (fun m : ℕ => 2 * m) atTop (atTop : Filter ℕ) := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    have : b ≤ 2 * m := by omega
    exact this
  exact h.comp_tendsto hk

/-- The restriction to even arguments holds. -/
theorem upstreamStatementOnEvens_holds : upstreamStatementOnEvens := by
  have hEq : (fun m : ℕ => Real.log ((2 * m : ℕ) : ℝ)) = (fun m : ℕ => Real.log (2 * m : ℝ)) := by
    funext m
    push_cast
    ring
  unfold upstreamStatementOnEvens
  rw [hEq]
  exact erdos_236_even

/-- The record count, with the library's `f`. -/
theorem f_recordN_eq : f recordN = 26 :=
  Erdos236.f_recordN_eq

/-- The even bound, with the library's `f`. -/
theorem f_even_le_two (m : ℕ) : f (2 * m) ≤ 2 :=
  Erdos236.f_even_le_two m

/-- The average-order bound, with the library's `f`. -/
theorem sum_f_le_fifteen_mul (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, f n ≤ 15 * N :=
  Erdos236.sum_f_le_fifteen_mul N

/-- Erdős (1950): the covering progression, with the library's `f`. -/
theorem erdos_1950_odd_ap_zero (t : ℕ) :
    f (erdosOddResidue + 2 * erdosModulus * t) = 0 :=
  (Erdos236.erdos_1950_odd_ap_zero t).2

end Erdos236.UpstreamCheck
