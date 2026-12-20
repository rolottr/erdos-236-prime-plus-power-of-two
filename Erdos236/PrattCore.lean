import Erdos236.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Pure-Kernel Pratt/Lucas Primality and Exact `f(n)` Certificate Verifier

Implements tail-recursive base-4 modular exponentiation (`powModAux`),
bounded small-prime trial division (`noDivisorsAux`), mutual inductive Pratt
certificates (`PrattCert` / `PrattList`), and exact `ReprEntry` lists for certifying
`Erdos236.f n = K` in pure Lean kernel arithmetic (zero `native_decide`).
-/

namespace Erdos236

/-- Tail-recursive base-4 modular exponentiation `(acc * base ^ e) % m` for `e < 4 ^ fuel`.
    Using base-4 halves recursion depth (at most 32 steps for any 64-bit exponent). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, m => acc % m
  | fuel + 1, acc, base, e, m =>
    if e == 0 then acc % m
    else
      let b1 := base % m
      let b2 := (b1 * b1) % m
      let b3 := (b2 * b1) % m
      let b4 := (b2 * b2) % m
      let acc' :=
        match e % 4 with
        | 0 => acc % m
        | 1 => (acc * b1) % m
        | 2 => (acc * b2) % m
        | _ => (acc * b3) % m
      powModAux fuel acc' b4 (e / 4) m

/-- Soundness of `powModAux`: equals `(acc * base ^ e) % m` whenever `e < 4 ^ fuel`. -/
theorem powModAux_eq : ∀ (fuel acc base e m : ℕ), e < 4 ^ fuel →
    powModAux fuel acc base e m = (acc * base ^ e) % m
  | 0, acc, base, e, m, h => by
    have he : e = 0 := by simp at h; omega
    subst he
    simp [powModAux]
  | fuel + 1, acc, base, e, m, h => by
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 4 < 4 ^ fuel := by
        rw [pow_succ'] at h
        omega
      rw [powModAux_eq fuel _ _ (e / 4) m hdiv]
      have hb4 : ((base % m * (base % m)) % m * ((base % m * (base % m)) % m)) % m =
          base ^ 4 % m := by
        have h2 : (base % m * (base % m)) % m = base ^ 2 % m := by
          rw [← Nat.mul_mod, sq]
        rw [h2, ← Nat.mul_mod, ← pow_add]
      have hb4_pow :
          (((base % m * (base % m)) % m * ((base % m * (base % m)) % m)) % m) ^ (e / 4) % m =
            base ^ (4 * (e / 4)) % m := by
        rw [hb4, ← Nat.pow_mod, ← pow_mul]
      have hrem : e % 4 < 4 := Nat.mod_lt e (by decide)
      have hacc :
          (match e % 4 with
           | 0 => acc % m
           | 1 => (acc * (base % m)) % m
           | 2 => (acc * ((base % m * (base % m)) % m)) % m
           | _ => (acc * (((base % m * (base % m)) % m * (base % m)) % m)) % m) % m =
            (acc * base ^ (e % 4)) % m := by
        generalize e % 4 = r at hrem
        interval_cases r
        · simp
        · change ((acc * (base % m)) % m) % m = (acc * base ^ 1) % m
          rw [Nat.mod_mod, Nat.mul_mod_mod, pow_one]
        · change ((acc * ((base % m * (base % m)) % m)) % m) % m = (acc * base ^ 2) % m
          have h2 : (base % m * (base % m)) % m = base ^ 2 % m := by
            rw [← Nat.mul_mod, sq]
          rw [h2, Nat.mod_mod, Nat.mul_mod_mod]
        · change ((acc * (((base % m * (base % m)) % m * (base % m)) % m)) % m) % m =
            (acc * base ^ 3) % m
          have h3 : ((base % m * (base % m)) % m * (base % m)) % m = base ^ 3 % m := by
            have h2 : (base % m * (base % m)) % m = base ^ 2 % m := by
              rw [← Nat.mul_mod, sq]
            rw [h2, ← Nat.mul_mod, ← pow_succ]
          rw [h3, Nat.mod_mod, Nat.mul_mod_mod]
      rw [Nat.mul_mod, hacc, hb4_pow, ← Nat.mul_mod, mul_assoc, ← pow_add]
      have heq : e % 4 + 4 * (e / 4) = e := by omega
      rw [heq]

/-- Structurally recursive trial-division checker for small primes (`p < 1000` needs `fuel ≤ 35`). -/
def noDivisorsAux : ℕ → ℕ → ℕ → Bool
  | 0, p, d => decide (p < d * d)
  | fuel + 1, p, d =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivisorsAux fuel p (d + 1)

/-- Soundness of `noDivisorsAux`. -/
lemma noDivisorsAux_sound : ∀ (fuel p d : ℕ), noDivisorsAux fuel p d = true →
    ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, p, d, h, k, hdk, hkk => by
    simp only [noDivisorsAux, decide_eq_true_eq] at h
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, p, d, h, k, hdk, hkk => by
    unfold noDivisorsAux at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : p % d = 0
      · have hmb : (p % d == 0) = true := beq_iff_eq.mpr hmod
        rw [hmb] at h
        simp at h
      · have hmb : (p % d == 0) = false := beq_false_of_ne hmod
        rw [hmb] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact noDivisorsAux_sound fuel p (d + 1) h k (by omega) hkk

/-- Small prime soundness from `2 ≤ p` and `noDivisorsAux`. -/
lemma prime_of_noDivisorsAux {fuel p : ℕ} (hp2 : 2 ≤ p) (hnd : noDivisorsAux fuel p 2 = true) :
    Nat.Prime p := by
  by_contra hnp
  have hm_ge : 2 ≤ p.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  exact noDivisorsAux_sound fuel p 2 hnd p.minFac hm_ge hm_sq hm_dvd

mutual
  /-- Mutual inductive Pratt primality certificate tree. -/
  inductive PrattCert where
    | small (p : ℕ) : PrattCert
    | node (p a : ℕ) (factors : PrattList) : PrattCert

  /-- List of `(PrattCert, exponent)` factors of `p - 1`. -/
  inductive PrattList where
    | nil : PrattList
    | cons (c : PrattCert) (e : ℕ) (rest : PrattList) : PrattList
end

/-- Target integer certified by a `PrattCert`. -/
def PrattCert.val : PrattCert → ℕ
  | .small p => p
  | .node p _ _ => p

/-- Product `∏ q_i ^ e_i` represented by a `PrattList`. -/
def PrattList.prod : PrattList → ℕ
  | .nil => 1
  | .cons c e rest => c.val ^ e * rest.prod

/-- Convenience threshold `4 ^ 32 = 2 ^ 64` for 64-bit exponents. -/
abbrev expBound : ℕ := 18446744073709551616

private lemma expBound_eq : expBound = 4 ^ 32 := by decide

mutual
  /-- Pure boolean verifier for a `PrattCert` (64-bit exponent window, base-4 fuel 32). -/
  def checkCert : PrattCert → Bool
    | .small p => decide (2 ≤ p) && noDivisorsAux 35 p 2
    | .node p a factors =>
      decide (2 ≤ p) &&
      decide (p - 1 < expBound) &&
      (powModAux 32 1 a (p - 1) p == 1) &&
      (factors.prod == p - 1) &&
      checkFactors p a factors

  /-- Pure boolean verifier for every prime factor in a `PrattList`. -/
  def checkFactors (p a : ℕ) : PrattList → Bool
    | .nil => true
    | .cons c e rest =>
      decide (1 ≤ e) &&
      decide ((p - 1) / c.val < expBound) &&
      checkCert c &&
      (powModAux 32 1 a ((p - 1) / c.val) p != 1) &&
      checkFactors p a rest
end

private lemma zmod_pow_eq_one_of_mod {p a e : ℕ} (hp2 : 2 ≤ p) (h : a ^ e % p = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have heq : a ^ e % p = 1 % p := by rw [h, h1]
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mpr heq
  simpa using hcast

private lemma zmod_pow_ne_one_of_mod {p a e : ℕ} (hp2 : 2 ≤ p) (h : a ^ e % p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hmod : a ^ e % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp hcast
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  exact h (hmod.trans h1)

mutual
  /-- Soundness of the Pratt certificate verifier: `checkCert c = true → Nat.Prime c.val`. -/
  theorem prime_of_checkCert : ∀ (c : PrattCert), checkCert c = true → Nat.Prime c.val
    | .small p, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      exact prime_of_noDivisorsAux h.1 h.2
    | .node p a factors, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, hlt⟩, hpow⟩, hprod⟩, hfac⟩
      rw [expBound_eq] at hlt
      have ha_mod : a ^ (p - 1) % p = 1 := by
        simpa [one_mul] using (powModAux_eq 32 1 a (p - 1) p hlt).symm.trans hpow
      have ha : (a : ZMod p) ^ (p - 1) = 1 := zmod_pow_eq_one_of_mod hp2 ha_mod
      have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
        intro q hq hdvd
        rw [← hprod] at hdvd
        have hqmod := checkFactors_sound p a factors hfac q hq hdvd
        exact zmod_pow_ne_one_of_mod hp2 hqmod
      exact lucas_primality p (a : ZMod p) ha hd

  /-- Soundness of `checkFactors`: every prime dividing `factors.prod` fails the Lucas sub-order test. -/
  theorem checkFactors_sound (p a : ℕ) :
      ∀ (factors : PrattList), checkFactors p a factors = true →
        ∀ q : ℕ, q.Prime → q ∣ factors.prod → a ^ ((p - 1) / q) % p ≠ 1
    | .nil, _, q, hq, hdvd => by
      simp only [PrattList.prod] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
    | .cons c e rest, h, q, hq, hdvd => by
      simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨⟨⟨_, hlt⟩, hc⟩, hneq⟩, hrest⟩
      rw [expBound_eq] at hlt
      simp only [PrattList.prod] at hdvd
      rcases hq.dvd_mul.mp hdvd with hd1 | hd2
      · have hqc : q ∣ c.val := hq.dvd_of_dvd_pow hd1
        have hc_prime : Nat.Prime c.val := prime_of_checkCert c hc
        have hqeq : q = c.val := (Nat.prime_dvd_prime_iff_eq hq hc_prime).mp hqc
        rw [hqeq]
        rw [powModAux_eq 32 1 a ((p - 1) / c.val) p hlt, one_mul] at hneq
        exact hneq
      · exact checkFactors_sound p a rest hrest q hq hd2
end

/-- Entry certifying either primality (`prime c`) or compositeness (`comp d`) of `n - 2 ^ k`. -/
inductive ReprEntry where
  | prime (c : PrattCert) : ReprEntry
  | comp (d : ℕ) : ReprEntry

/-- Boolean verifier for a single exponent `k`. -/
def checkEntry (n k : ℕ) : ReprEntry → Bool
  | .prime c => (c.val == n - 2 ^ k) && checkCert c
  | .comp d =>
    let m := n - 2 ^ k
    decide (m < 2) || (decide (1 < d) && decide (d < m) && (m % d == 0))

/-- Boolean verifier for a contiguous list of entries starting at exponent `k`. -/
def checkEntries (n : ℕ) : ℕ → List ReprEntry → Bool
  | _, [] => true
  | k, e :: es => checkEntry n k e && checkEntries n (k + 1) es

/-- Step lemma for assembling `checkEntries` proofs entry-by-entry. -/
lemma checkEntries_cons {n k : ℕ} {e : ReprEntry} {es : List ReprEntry}
    (h1 : checkEntry n k e = true) (h2 : checkEntries n (k + 1) es = true) :
    checkEntries n k (e :: es) = true := by
  simp [checkEntries, h1, h2]

/-- Number of `ReprEntry.prime` items in an entry list. -/
def countPrimes : List ReprEntry → ℕ
  | [] => 0
  | .prime _ :: es => countPrimes es + 1
  | .comp _ :: es => countPrimes es

private lemma checkEntry_sound {n k : ℕ} :
    ∀ (e : ReprEntry), checkEntry n k e = true →
      match e with
      | .prime _ => Nat.Prime (n - 2 ^ k)
      | .comp _ => ¬ Nat.Prime (n - 2 ^ k)
  | .prime c, h => by
    simp only [checkEntry, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]
    exact prime_of_checkCert c h.2
  | .comp d, h => by
    simp only [checkEntry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro hp
    rcases h with hlt2 | ⟨⟨hd1, hdm⟩, hmod⟩
    · exact absurd hp.two_le (by omega)
    · have hdvd : d ∣ n - 2 ^ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma range'_filter_length_eq_countPrimes (n : ℕ) :
    ∀ (k : ℕ) (es : List ReprEntry), checkEntries n k es = true →
      ((List.range' k es.length).filter (fun j => decide (Nat.Prime (n - 2 ^ j)))).length =
        countPrimes es
  | _, [], _ => by simp [countPrimes]
  | k, e :: es, h => by
    simp only [checkEntries, Bool.and_eq_true] at h
    have he := checkEntry_sound e h.1
    have ih := range'_filter_length_eq_countPrimes n (k + 1) es h.2
    simp only [List.length_cons, List.range'_succ, List.filter_cons]
    cases e with
    | prime c =>
      simp only [countPrimes]
      have hdec : decide (Nat.Prime (n - 2 ^ k)) = true := decide_eq_true he
      rw [hdec]
      simp [ih]
    | comp d =>
      simp only [countPrimes]
      have hdec : decide (Nat.Prime (n - 2 ^ k)) = false := decide_eq_false he
      rw [hdec]
      simp [ih]

/-- Exact `Erdos236.f n` certification from a verified `ReprEntry` table covering `0 .. Nat.log2 n`. -/
theorem f_eq_countPrimes_of_checkEntries {n L : ℕ} {es : List ReprEntry}
    (hlo : 2 ^ L ≤ n) (hhi : n < 2 ^ (L + 1))
    (hlen : es.length = L + 1) (hchk : checkEntries n 0 es = true) :
    f n = countPrimes es := by
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hlog : Nat.log2 n = L := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hlo, hhi⟩
  unfold f
  rw [hlog, ← hlen, List.range_eq_range']
  exact range'_filter_length_eq_countPrimes n 0 es hchk

end Erdos236
