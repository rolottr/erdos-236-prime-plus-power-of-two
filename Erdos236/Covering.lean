import Erdos236.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Erdős (1950) Covering-Congruence Theorem (`f n = 0`)

Formalizes Paul Erdős's 1950 covering-congruence construction using the mod-24 covering system
`{0 mod 2, 0 mod 3, 1 mod 4, 3 mod 8, 7 mod 12, 23 mod 24}` paired with primes
`{3, 7, 5, 17, 13, 241}` of product `M = 5592405`.

Every integer `n ≡ 2036812 (mod 5592405)` (in particular, every odd integer in the infinite
arithmetic progression `7629217 + 11184810 * t`) satisfies `Erdos236.f n = 0` unconditionally
(with no lower threshold needed, because mod 3 and mod 7 also rule out `n - 2 ^ k = p` for all
six covering primes `p ∈ {3, 5, 7, 13, 17, 241}`).
-/

namespace Erdos236

/-- Product of Erdős's six covering primes `3 * 5 * 7 * 13 * 17 * 241 = 5592405`. -/
def erdosModulus : ℕ := 5592405

/-- Unique CRT residue modulo `5592405` satisfying
    `1 mod 3, 2 mod 5, 1 mod 7, 11 mod 13, 8 mod 17, 121 mod 241`. -/
def erdosResidue : ℕ := 2036812

/-- Smallest positive odd residue modulo `2 * erdosModulus = 11184810` in the covering class. -/
def erdosOddResidue : ℕ := 7629217

/-- Periodicity of `2 ^ k % p` when `2 ^ d ≡ 1 (mod p)`. -/
lemma two_pow_mod_periodic {d p : ℕ} (hpow : 2 ^ d % p = 1 % p) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % d) % p := by
  conv_lhs => rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

/-- The six congruences `{0 mod 2, 0 mod 3, 1 mod 4, 3 mod 8, 7 mod 12, 23 mod 24}`
    cover every integer. -/
theorem covering_mod_24 (k : ℕ) :
    k % 2 = 0 ∨ k % 3 = 0 ∨ k % 4 = 1 ∨ k % 8 = 3 ∨ k % 12 = 7 ∨ k % 24 = 23 := by
  omega

private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  rw [two_pow_mod_periodic (d := 2) (by decide) k]
  have hk : k % 2 < 2 := Nat.mod_lt k (by decide)
  interval_cases (k % 2) <;> decide

private lemma two_pow_mod_seven_cases (k : ℕ) :
    2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4 := by
  rw [two_pow_mod_periodic (d := 3) (by decide) k]
  have hk : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases (k % 3) <;> decide

/-- If `n - 2 ^ k` is prime and `n ≡ 2 ^ k (mod p)` for a prime `p`, then `n = p + 2 ^ k`. -/
lemma eq_add_two_pow_of_prime_sub_mod {n k p : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime (n - 2 ^ k)) (hmod : n % p = 2 ^ k % p) :
    n = p + 2 ^ k := by
  have hlt : 2 ^ k < n := two_pow_lt_of_prime_sub hq
  have hdvd : p ∣ n - 2 ^ k := by
    have h1 := Nat.div_add_mod n p
    have h2 := Nat.div_add_mod (2 ^ k) p
    have hle : 2 ^ k / p ≤ n / p := Nat.div_le_div_right (le_of_lt hlt)
    refine ⟨n / p - 2 ^ k / p, ?_⟩
    have hmul : p * (n / p - 2 ^ k / p) = p * (n / p) - p * (2 ^ k / p) :=
      Nat.mul_sub_left_distrib p _ _
    omega
  have heq : p = n - 2 ^ k := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
  omega

private lemma false_of_add_two_pow_mod3 {n k p : ℕ}
    (h3 : n % 3 = 1) (hp3 : p % 3 = 1) (heq : n = p + 2 ^ k) (hmod3 : 2 ^ k % 3 ≠ 0) :
    False := by
  omega

private lemma false_of_add_two_pow_mod7 {n k p : ℕ}
    (h7 : n % 7 = 1) (hp7 : p % 7 = 3 ∨ p % 7 = 5) (heq : n = p + 2 ^ k)
    (hmod7 : 2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4) :
    False := by
  omega

/-- Every integer congruent to `erdosResidue` modulo `erdosModulus` has zero representations
    as `p + 2 ^ k`. -/
theorem f_eq_zero_of_mod_erdosModulus {n : ℕ} (hn : n % erdosModulus = erdosResidue) :
    f n = 0 := by
  have h3 : n % 3 = 1 := by
    have hdiv : 3 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  have h5 : n % 5 = 2 := by
    have hdiv : 5 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  have h7 : n % 7 = 1 := by
    have hdiv : 7 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  have h13 : n % 13 = 11 := by
    have hdiv : 13 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  have h17 : n % 17 = 8 := by
    have hdiv : 17 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  have h241 : n % 241 = 121 := by
    have hdiv : 241 ∣ erdosModulus := by decide
    rw [← Nat.mod_mod_of_dvd n hdiv, hn]; decide
  rw [f_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hprime
  have hmod3 := two_pow_mod_three_ne_zero k
  have hmod7 := two_pow_mod_seven_cases k
  rcases covering_mod_24 k with hk2 | hk3 | hk4 | hk8 | hk12 | hk24
  · have h2k : 2 ^ k % 3 = 1 := by
      rw [two_pow_mod_periodic (d := 2) (by norm_num) k, hk2]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (h3.trans h2k.symm)
    exact false_of_add_two_pow_mod7 h7 (Or.inl rfl) heq hmod7
  · have h2k : 2 ^ k % 7 = 1 := by
      rw [two_pow_mod_periodic (d := 3) (by norm_num) k, hk3]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 7) hprime (h7.trans h2k.symm)
    exact false_of_add_two_pow_mod3 h3 rfl heq hmod3
  · have h2k : 2 ^ k % 5 = 2 := by
      rw [two_pow_mod_periodic (d := 4) (by norm_num) k, hk4]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime (h5.trans h2k.symm)
    exact false_of_add_two_pow_mod7 h7 (Or.inr rfl) heq hmod7
  · have h2k : 2 ^ k % 17 = 8 := by
      rw [two_pow_mod_periodic (d := 8) (by norm_num) k, hk8]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 17) hprime (h17.trans h2k.symm)
    exact false_of_add_two_pow_mod7 h7 (Or.inl rfl) heq hmod7
  · have h2k : 2 ^ k % 13 = 11 := by
      rw [two_pow_mod_periodic (d := 12) (by norm_num) k, hk12]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 13) hprime (h13.trans h2k.symm)
    exact false_of_add_two_pow_mod3 h3 rfl heq hmod3
  · have h2k : 2 ^ k % 241 = 121 := by
      rw [two_pow_mod_periodic (d := 24) (by norm_num) k, hk24]; norm_num
    have heq := eq_add_two_pow_of_prime_sub_mod (by norm_num : Nat.Prime 241) hprime (h241.trans h2k.symm)
    exact false_of_add_two_pow_mod3 h3 rfl heq hmod3

/-- Erdős (1950): every term of the odd arithmetic progression `7629217 + 11184810 * t`
    is odd and satisfies `f n = 0`. -/
theorem erdos_1950_odd_ap_zero (t : ℕ) :
    Odd (erdosOddResidue + 2 * erdosModulus * t) ∧
      f (erdosOddResidue + 2 * erdosModulus * t) = 0 := by
  refine ⟨?_, ?_⟩
  · refine ⟨3814608 + erdosModulus * t, ?_⟩
    unfold erdosOddResidue erdosModulus
    omega
  · apply f_eq_zero_of_mod_erdosModulus
    have hbase : erdosOddResidue % erdosModulus = erdosResidue := by decide
    have hmul : (erdosOddResidue + 2 * erdosModulus * t) % erdosModulus =
        erdosOddResidue % erdosModulus := by
      have : erdosOddResidue + 2 * erdosModulus * t = erdosOddResidue + erdosModulus * (2 * t) := by
        ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmul, hbase]

/-- Corollary: infinitely many odd integers satisfy `Erdos236.f n = 0`. -/
theorem erdos_1950_infinitely_many_odd_zero :
    Set.Infinite {n : ℕ | Odd n ∧ f n = 0} := by
  have hinj : Function.Injective (fun t : ℕ => erdosOddResidue + 2 * erdosModulus * t) := by
    intro a b hab
    dsimp only at hab
    unfold erdosModulus at hab
    omega
  exact Set.infinite_of_injective_forall_mem hinj erdos_1950_odd_ap_zero

end Erdos236
