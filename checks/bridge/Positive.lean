/-
Corrected twins of `checks/bridge/Negative.lean` (run by `scripts/bridge_check.py`). They must
compile: the names and terms of the planted failures are well formed, and only the claim is wrong.
The last command checks that the bridge theorems carry exactly the binders they declare, so that no
auto-bound variable hides inside a statement. This file is not part of the library.
-/
import Lean
import Erdos236.UpstreamCheck

open Lean

/-- `n1` corrected: the even restriction is what the library proves. -/
theorem p1 : Erdos236.UpstreamCheck.upstreamStatementOnEvens :=
  Erdos236.UpstreamCheck.upstreamStatementOnEvens_holds

/-- `n2` corrected: little `o` gives big `O`. -/
theorem p2 : Erdos236.UpstreamCheck.upstreamStatement → Erdos236.UpstreamCheck.controlMisreadStatement :=
  fun h => h.isBigO

/-- `n3`: the record count is `26`, not `25`. -/
theorem p3 : Erdos236.f Erdos236.recordN = 26 ∧ ¬ Erdos236.f Erdos236.recordN = 25 :=
  ⟨Erdos236.UpstreamCheck.f_recordN_eq,
    fun e => by rw [Erdos236.UpstreamCheck.f_recordN_eq] at e; omega⟩

/-- `n4`: the even bound is `2`, and it is attained (`f 4 = 2`). -/
theorem p4 (m : ℕ) : Erdos236.f (2 * m) ≤ 2 ∧ ¬ Erdos236.f (2 * 2) ≤ 1 :=
  ⟨Erdos236.f_even_le_two m, by rw [Erdos236.Witnesses.witness_even_sharp.1]; decide⟩

/-- `n5`: the shifted range counts something else at `n = 4` (`1`, where `f 4 = 2`). -/
theorem p5 : Erdos236.UpstreamCheck.controlMisreadF 4 ≠ Erdos236.f 4 := by
  rw [Erdos236.Witnesses.witness_even_sharp.1]
  decide

/-- Every bridge theorem has exactly the binders written in its statement. -/
private partial def piCount : Expr → Nat
  | .forallE _ _ b _ => piCount b + 1
  | .letE _ _ _ b _ => piCount b
  | _ => 0

/- The binder counts of the bridge theorems are as declared. -/
run_cmd do
  let expected : List (Name × Nat) :=
    [(`Erdos236.UpstreamCheck.upstreamStatementOnEvens_of_upstreamStatement, 1),
     (`Erdos236.UpstreamCheck.upstreamStatementOnEvens_holds, 0),
     (`Erdos236.UpstreamCheck.f_recordN_eq, 0),
     (`Erdos236.UpstreamCheck.f_even_le_two, 1),
     (`Erdos236.UpstreamCheck.sum_f_le_fifteen_mul, 1),
     (`Erdos236.UpstreamCheck.erdos_1950_odd_ap_zero, 1)]
  let env ← getEnv
  for (name, binders) in expected do
    match env.find? name with
    | none => logError m!"missing bridge theorem {name}"
    | some info =>
      if piCount info.type != binders then
        logError m!"{name} has {piCount info.type} binders, expected {binders}: {info.type}"
      if !info.levelParams.isEmpty then
        logError m!"{name} has universe parameters {info.levelParams}"
  logInfo m!"binder counts of {expected.length} bridge theorems are as declared"
