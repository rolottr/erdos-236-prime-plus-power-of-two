import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Basic Properties and Even-Parity Closure for Erdős Problem #236

Defines `Erdos236.f` identically to `FormalConjectures/ErdosProblems/236.lean`,
proves its `Finset.card` equivalence, the trivial ceiling `f n ≤ Nat.log2 n + 1`,
the sharp even-parity bound `f (2 * m) ≤ 2`, and unconditional closure of
Erdős Problem #236 along all even integers.
-/

open Filter Asymptotics

namespace Erdos236

/--
`f n` counts the number of solutions to `n = p + 2^k` for prime `p` and `k ≥ 0`.
Matches `FormalConjectures/ErdosProblems/236.lean` (`Erdos236.f`) definitionally.
-/
def f (n : ℕ) : ℕ :=
  ((List.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2^k))).length

/-- Helper connecting `List.range` filter length to `Finset.range` filter cardinality. -/
lemma list_range_filter_length_eq_finset_card (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range m).filter (fun k => decide (p k))).length =
      ((Finset.range m).filter p).card := by
  rw [Finset.card_def, Finset.filter_val]
  have hr : (Finset.range m).val = (List.range m : Multiset ℕ) := rfl
  rw [hr, Multiset.filter_coe, Multiset.coe_card]

/-- `Finset.card` characterization of `Erdos236.f`. -/
theorem f_eq_card_filter (n : ℕ) :
    f n = ((Finset.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))).card := by
  unfold f
  exact list_range_filter_length_eq_finset_card (Nat.log2 n + 1) (fun k => Nat.Prime (n - 2 ^ k))

/-- If `n - 2 ^ k` is prime, then strictly `2 ^ k < n` (no truncated-subtraction degeneracy). -/
theorem two_pow_lt_of_prime_sub {n k : ℕ} (hp : Nat.Prime (n - 2 ^ k)) : 2 ^ k < n := by
  have h2 : 2 ≤ n - 2 ^ k := hp.two_le
  omega

/-- If `n - 2 ^ k` is prime, then `k` automatically lies in `range (Nat.log2 n + 1)`. -/
theorem lt_log2_add_one_of_prime_sub {n k : ℕ} (hp : Nat.Prime (n - 2 ^ k)) :
    k < Nat.log2 n + 1 := by
  have hlt : 2 ^ k < n := two_pow_lt_of_prime_sub hp
  rw [Nat.log2_eq_log_two]
  have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h2 : 2 ^ k < 2 ^ (Nat.log 2 n + 1) := lt_trans hlt hn
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2

/-- Trivial upper ceiling `f n ≤ Nat.log2 n + 1`. -/
theorem f_le_log2_add_one (n : ℕ) : f n ≤ Nat.log2 n + 1 := by
  rw [f_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- For any fixed target value `p`, at most one exponent `k` satisfies `n - 2 ^ k = p`
    with `n - 2 ^ k` prime. -/
theorem card_filter_eq_val_le_one (n p : ℕ) :
    ((Finset.range (Nat.log2 n + 1)).filter
      (fun k => Nat.Prime (n - 2 ^ k) ∧ n - 2 ^ k = p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  simp only [Finset.mem_filter] at hk₁ hk₂
  have h1 : 2 ^ k₁ < n := two_pow_lt_of_prime_sub hk₁.2.1
  have h2 : 2 ^ k₂ < n := two_pow_lt_of_prime_sub hk₂.2.1
  have hpow : 2 ^ k₁ = 2 ^ k₂ := by omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

/-- Sharp even-parity upper bound: every even integer has at most `2` representations `p + 2 ^ k`. -/
theorem f_even_le_two (m : ℕ) : f (2 * m) ≤ 2 := by
  rw [f_eq_card_filter]
  set S := (Finset.range (Nat.log2 (2 * m) + 1)).filter (fun k => Nat.Prime (2 * m - 2 ^ k))
  have hsub : S ⊆ S.filter (fun k => k = 0) ∪ S.filter (fun k => k ≠ 0) := by
    intro k hk
    by_cases h0 : k = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h0⟩)
  have hc0 : (S.filter (fun k => k = 0)).card ≤ 1 := by
    refine (Finset.card_le_card (t := ({0} : Finset ℕ)) ?_).trans (by simp)
    intro k hk
    simp only [Finset.mem_filter] at hk
    simp [hk.2]
  have hc1 : (S.filter (fun k => k ≠ 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    simp only [Finset.mem_filter, S] at hk₁ hk₂
    have hprime1 : Nat.Prime (2 * m - 2 ^ k₁) := hk₁.1.2
    have hprime2 : Nat.Prime (2 * m - 2 ^ k₂) := hk₂.1.2
    have hdvd1 : 2 ∣ 2 * m - 2 ^ k₁ :=
      Nat.dvd_sub (dvd_mul_right 2 m) (dvd_pow_self 2 hk₁.2)
    have hdvd2 : 2 ∣ 2 * m - 2 ^ k₂ :=
      Nat.dvd_sub (dvd_mul_right 2 m) (dvd_pow_self 2 hk₂.2)
    have heq1 : 2 * m - 2 ^ k₁ = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime1).mp hdvd1).symm
    have heq2 : 2 * m - 2 ^ k₂ = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime2).mp hdvd2).symm
    have hlt1 : 2 ^ k₁ < 2 * m := two_pow_lt_of_prime_sub hprime1
    have hlt2 : 2 ^ k₂ < 2 * m := two_pow_lt_of_prime_sub hprime2
    have hpow : 2 ^ k₁ = 2 ^ k₂ := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
  calc S.card
      ≤ (S.filter (fun k => k = 0) ∪ S.filter (fun k => k ≠ 0)).card := Finset.card_le_card hsub
    _ ≤ (S.filter (fun k => k = 0)).card + (S.filter (fun k => k ≠ 0)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hc0 hc1
    _ = 2 := rfl

/-- Unconditional closure of Erdős Problem #236 along all even integers. -/
theorem erdos_236_even :
    (fun m : ℕ => (f (2 * m) : ℝ)) =o[atTop] (fun m : ℕ => Real.log (2 * m : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog_top : Tendsto (fun m : ℕ => Real.log (2 * (m : ℝ))) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in atTop, max 1 (2 / c) ≤ Real.log (2 * (m : ℝ)) :=
    hlog_top.eventually (Filter.eventually_ge_atTop (max 1 (2 / c)))
  filter_upwards [hev] with m hm
  have hlog_pos : 0 ≤ Real.log (2 * (m : ℝ)) := le_trans (by norm_num) (le_trans (le_max_left _ _) hm)
  have hlog_ge : 2 / c ≤ Real.log (2 * (m : ℝ)) := le_trans (le_max_right _ _) hm
  have hf_le : (f (2 * m) : ℝ) ≤ 2 := by exact_mod_cast f_even_le_two m
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos]
  calc (f (2 * m) : ℝ)
      ≤ 2 := hf_le
    _ = c * (2 / c) := by field_simp
    _ ≤ c * Real.log (2 * (m : ℝ)) := by gcongr

end Erdos236
