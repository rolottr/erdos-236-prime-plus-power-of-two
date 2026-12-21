/-
Planted failures for the pinned-upstream link (run by `scripts/bridge_check.py`).

Every `-- PLANTED` block states something false, or an over-claim of what the library proves,
together with a plausible proof. The kernel must reject each block with a failed proof. This file
is not part of the library and never compiles. Names are written in full: with auto-bound implicit
variables switched off by the harness, a misspelt name is an error, and the harness rejects a block
that fails for that reason.
-/
import Erdos236.UpstreamCheck

open Filter Asymptotics

-- PLANTED over-claim: the even case would be the full upstream statement
theorem n1 : Erdos236.UpstreamCheck.upstreamStatement :=
  Erdos236.erdos_236_even

-- PLANTED a big-`O` bound would be the little-`o` statement
theorem n2 : Erdos236.UpstreamCheck.controlMisreadStatement → Erdos236.UpstreamCheck.upstreamStatement :=
  fun h => h

-- PLANTED the record count mis-stated
theorem n3 : Erdos236.f Erdos236.recordN = 25 :=
  Erdos236.UpstreamCheck.f_recordN_eq

-- PLANTED the even bound over-stated (`f 4 = 2`)
theorem n4 (m : ℕ) : Erdos236.f (2 * m) ≤ 1 :=
  Erdos236.f_even_le_two m

-- PLANTED a shifted exponent range would be upstream's `f`
theorem n5 : Erdos236.UpstreamCheck.controlMisreadF = Erdos236.f :=
  rfl
