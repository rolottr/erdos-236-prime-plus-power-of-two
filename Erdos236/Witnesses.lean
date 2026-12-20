import Erdos236.Main

/-!
# Non-Vacuity Witnesses and Small-Value Sanity Checks for `Erdos236`

Verifies definitional equality with `FormalConjectures/ErdosProblems/236.lean` (`Erdos236.f`),
small concrete values of `f`, sharpness of the even-parity bound, non-vacuity of every
congruence hypothesis in `Covering` and `ModularSieve`, and non-vacuity of the density-1 set
and pure-kernel record witness.
-/

namespace Erdos236.Witnesses

open Erdos236

/-- Definitional equality with `FormalConjectures/ErdosProblems/236.lean` (`Erdos236.f`). -/
theorem f_defeq_upstream (n : ℕ) :
    f n = ((List.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))).length :=
  rfl

/-- Small-value sanity checks of `Erdos236.f` matching hand computations. -/
theorem f_small_values :
    f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 1 ∧ f 4 = 2 ∧ f 5 = 1 ∧
    f 6 = 2 ∧ f 7 = 2 ∧ f 9 = 2 ∧ f 15 = 3 ∧ f 18 = 2 ∧ f 19 = 3 := by
  decide

/-- Sharpness witnesses for `f_even_le_two`: `f (2 * m) = 2` at `m = 2, 3, 9`. -/
theorem witness_even_sharp :
    f (2 * 2) = 2 ∧ f (2 * 3) = 2 ∧ f (2 * 9) = 2 := by
  decide

/-- Non-vacuity witness for Erdős (1950) covering progression: first odd term `7629217`. -/
theorem witness_erdos_1950_first_odd :
    Odd erdosOddResidue ∧ erdosOddResidue % erdosModulus = erdosResidue ∧
      f erdosOddResidue = 0 := by
  have h := erdos_1950_odd_ap_zero 0
  simp only [mul_zero, add_zero] at h
  exact ⟨h.1, by decide, h.2⟩

/-- Non-vacuity witnesses showing every modular-sieve hypothesis is inhabited. -/
theorem witness_modular_sieve_hypotheses :
    (¬ 3 ∣ 7 ∧ f 7 ≤ Nat.log2 7 / 2 + 2) ∧
    (¬ 5 ∣ 7 ∧ f 7 ≤ (3 * Nat.log2 7) / 4 + 3) ∧
    ((7 % 15 = 7 ∨ 7 % 15 = 11 ∨ 7 % 15 = 13 ∨ 7 % 15 = 14) ∧ f 7 ≤ Nat.log2 7 / 4 + 2) ∧
    (¬ 3 ∣ 11 ∧ (11 % 7 = 1 ∨ 11 % 7 = 2 ∨ 11 % 7 = 4) ∧ f 11 ≤ Nat.log2 11 / 3 + 3) ∧
    ((19 % 3 = 1 ∧ 19 % 17 = 2) ∧ f 19 ≤ (3 * (Nat.log2 19 + 4)) / 8 + 2) ∧
    (22 % 15 = 7 ∧ 22 % 7 = 1 ∧ f 22 ≤ Nat.log2 22 / 6 + 4) := by
  decide

/-- Non-vacuity witness for `densityOneSet` (`n = 5 ∈ densityOneSet`, `n = 15 ∉ densityOneSet`). -/
theorem witness_density_one_set :
    5 ∈ densityOneSet ∧ 15 ∉ densityOneSet := by
  unfold densityOneSet
  simp only [Set.mem_ofPred_eq]
  decide

/-- Non-vacuity witness for the record theorem beating `max_{n ≤ 10^9} f(n) = 19`. -/
theorem witness_record_beats_epad :
    10 ^ 9 < recordN ∧ 19 < f recordN ∧ f recordN = 26 :=
  ⟨recordN_gt_billion, by rw [f_recordN_eq]; decide, f_recordN_eq⟩

end Erdos236.Witnesses
