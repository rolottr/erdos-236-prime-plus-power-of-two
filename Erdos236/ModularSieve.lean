import Erdos236.Basic
import Erdos236.Covering
import Mathlib.Tactic.IntervalCases

/-!
# Modular Non-Divisibility Sieve Upper Bounds for Erdős Problem #236

Proves a general periodic residue-class sieve upper bound on `Erdos236.f` and applies it to obtain
explicit upper bounds (writing `L = Nat.log2 n`):
- `3 ∤ n` ⇒ `f n ≤ Nat.log2 n / 2 + 2` (1/2 slope).
- `5 ∤ n` ⇒ `f n ≤ (3 * Nat.log2 n) / 4 + 3` (3/4 slope).
- `n % 15 ∈ {7, 11, 13, 14}` ⇒ `f n ≤ Nat.log2 n / 4 + 2` (1/4 slope, disjoint `{3, 5}` sieve).
- `3 ∤ n ∧ n % 7 ∈ {1, 2, 4}` ⇒ `f n ≤ Nat.log2 n / 3 + 3` (1/3 slope, independent `{3, 7}` sieve).
- `{3, 17}` opposite-parity sieve ⇒ `f n ≤ (3 * (Nat.log2 n + 4)) / 8 + 2` (3/8 slope).
- `{3, 5, 7}` disjoint sieve ⇒ `f n ≤ Nat.log2 n / 6 + 4` (1/6 slope).
- Explicit `{3, 5}` overlap obstruction (`mod15_pow2_surviving_residues`): for
  `n % 15 ∈ {1, 2, 4, 8}`, `ord_3(2) = 2 ∣ 4 = ord_5(2)` causes the mod-5 exclusion to collide
  with a mod-3 exclusion, leaving 2 of 4 residues mod 4 (density 1/2) unsieved by `{3, 5}`.
-/

namespace Erdos236

private def shiftEmb (c : ℕ) : ℕ ↪ ℕ :=
  ⟨fun j => c + j, fun _ _ h => Nat.add_left_cancel h⟩

@[simp]
private lemma shiftEmb_apply (c j : ℕ) : shiftEmb c j = c + j := rfl

/-- Exact count of integers in `range (m * q)` whose residue mod `m` satisfies `P`. -/
lemma card_range_mul_filter_mod (m : ℕ) (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    ((Finset.range (m * q)).filter (fun k => P (k % m))).card =
      q * ((Finset.range m).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range (m * (q + 1)) =
        Finset.range (m * q) ∪ (Finset.range m).map (shiftEmb (m * q)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, shiftEmb_apply]
      constructor
      · intro hk
        by_cases h : k < m * q
        · exact Or.inl h
        · right
          refine ⟨k - m * q, ?_, ?_⟩
          · rw [Nat.mul_succ] at hk; omega
          · omega
      · rintro (h | ⟨j, hj, rfl⟩)
        · rw [Nat.mul_succ]; omega
        · rw [Nat.mul_succ]; omega
    have hdisj : Disjoint (Finset.range (m * q))
        ((Finset.range m).map (shiftEmb (m * q))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_map, shiftEmb_apply] at hk1 hk2
      rcases hk2 with ⟨j, _, rfl⟩
      omega
    have hblock :
        (((Finset.range m).map (shiftEmb (m * q))).filter (fun k => P (k % m))).card =
          ((Finset.range m).filter P).card := by
      refine Finset.card_bij (fun k _ => k - m * q) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, shiftEmb_apply] at hk ⊢
        rcases hk with ⟨⟨j, hj, rfl⟩, hP⟩
        have hmod : (m * q + j) % m = j := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
        rw [hmod] at hP
        exact ⟨by omega, by simpa using hP⟩
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_map, shiftEmb_apply] at ha hb
        rcases ha.1 with ⟨ja, _, rfl⟩
        rcases hb.1 with ⟨jb, _, rfl⟩
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨m * q + j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, shiftEmb_apply]
        have hmod : (m * q + j) % m = j := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj.1]
        exact ⟨⟨j, hj.1, rfl⟩, by rw [hmod]; exact hj.2⟩
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, hblock, Nat.succ_mul]

/-- Exact count of integers in `range (L + 1)` whose residue mod `m` satisfies `P`,
    expressed cleanly in terms of `L / m` and `L % m + 1` (no boundary wraparound!). -/
theorem card_range_succ_filter_mod (m : ℕ) (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    ((Finset.range (L + 1)).filter (fun k => P (k % m))).card =
      (L / m) * ((Finset.range m).filter P).card +
        ((Finset.range (L % m + 1)).filter P).card := by
  let q := L / m
  let r := L % m
  have hL : L = m * q + r := (Nat.div_add_mod L m).symm
  have hr : r < m := Nat.mod_lt L hm
  have hsplit : Finset.range (L + 1) =
      Finset.range (m * q) ∪ (Finset.range (r + 1)).map (shiftEmb (m * q)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, shiftEmb_apply]
    constructor
    · intro hk
      by_cases h : k < m * q
      · exact Or.inl h
      · right
        refine ⟨k - m * q, ?_, ?_⟩ <;> omega
    · rintro (h | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (m * q))
      ((Finset.range (r + 1)).map (shiftEmb (m * q))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_map, shiftEmb_apply] at hk1 hk2
    rcases hk2 with ⟨j, _, rfl⟩
    omega
  have htail :
      (((Finset.range (r + 1)).map (shiftEmb (m * q))).filter (fun k => P (k % m))).card =
        ((Finset.range (r + 1)).filter P).card := by
    refine Finset.card_bij (fun k _ => k - m * q) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, shiftEmb_apply] at hk ⊢
      rcases hk with ⟨⟨j, hj, rfl⟩, hP⟩
      have hjm : j < m := by omega
      have hmod : (m * q + j) % m = j := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hjm]
      rw [hmod] at hP
      exact ⟨by omega, by simpa using hP⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_map, shiftEmb_apply] at ha hb
      rcases ha.1 with ⟨ja, _, rfl⟩
      rcases hb.1 with ⟨jb, _, rfl⟩
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨m * q + j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, shiftEmb_apply]
      have hjm : j < m := by omega
      have hmod : (m * q + j) % m = j := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hjm]
      exact ⟨⟨j, hj.1, rfl⟩, by rw [hmod]; exact hj.2⟩
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    card_range_mul_filter_mod m hm P q, htail]

/-- General periodic modular sieve upper bound on `Erdos236.f`. -/
theorem f_le_of_periodic_sieve {n m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (E : Finset ℕ)
    (hkill : ∀ k : ℕ, ¬ P (k % m) → Nat.Prime (n - 2 ^ k) → n - 2 ^ k ∈ E) :
    f n ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + E.card := by
  rw [f_eq_card_filter]
  set S := (Finset.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))
  have hsub : S ⊆ S.filter (fun k => P (k % m)) ∪ S.filter (fun k => ¬ P (k % m)) := by
    intro k hk
    by_cases hP : P (k % m)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
  have hsurv : (S.filter (fun k => P (k % m))).card ≤
      ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card := by
    refine Finset.card_le_card ?_
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1.1, hk.2⟩
  have hex : (S.filter (fun k => ¬ P (k % m))).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun k => n - 2 ^ k) ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_coe, Finset.mem_filter] at hk ⊢
      exact hkill k hk.2 hk.1.2
    · intro a ha b hb hab
      dsimp only at hab
      simp only [S, Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha_lt : 2 ^ a < n := two_pow_lt_of_prime_sub ha.1.2
      have hb_lt : 2 ^ b < n := two_pow_lt_of_prime_sub hb.1.2
      have hpow : 2 ^ a = 2 ^ b := by omega
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
  calc S.card
      ≤ (S.filter (fun k => P (k % m)) ∪ S.filter (fun k => ¬ P (k % m))).card :=
        Finset.card_le_card hsub
    _ ≤ (S.filter (fun k => P (k % m))).card + (S.filter (fun k => ¬ P (k % m))).card :=
        Finset.card_union_le _ _
    _ ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + E.card :=
        Nat.add_le_add hsurv hex

/-- Periodic sieve variant when at most `1` killed exponent can yield a prime. -/
lemma f_le_of_periodic_sieve_exc_one {n m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hkill_unique : ∀ a b : ℕ, ¬ P (a % m) → Nat.Prime (n - 2 ^ a) →
      ¬ P (b % m) → Nat.Prime (n - 2 ^ b) → a = b) :
    f n ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + 1 := by
  rw [f_eq_card_filter]
  set S := (Finset.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))
  have hsub : S ⊆ S.filter (fun k => P (k % m)) ∪ S.filter (fun k => ¬ P (k % m)) := by
    intro k hk
    by_cases hP : P (k % m)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
  have hsurv : (S.filter (fun k => P (k % m))).card ≤
      ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card := by
    refine Finset.card_le_card ?_
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1.1, hk.2⟩
  have hex : (S.filter (fun k => ¬ P (k % m))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [S, Finset.mem_filter] at ha hb
    exact hkill_unique a b ha.2 ha.1.2 hb.2 hb.1.2
  calc S.card
      ≤ (S.filter (fun k => P (k % m)) ∪ S.filter (fun k => ¬ P (k % m))).card :=
        Finset.card_le_card hsub
    _ ≤ (S.filter (fun k => P (k % m))).card + (S.filter (fun k => ¬ P (k % m))).card :=
        Finset.card_union_le _ _
    _ ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + 1 :=
        Nat.add_le_add hsurv hex

/-- Periodic sieve variant when killed exponents split into at most 2 classes, each of card ≤ 1. -/
lemma f_le_of_periodic_sieve_exc_two {n m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (Q : ℕ → Prop) [DecidablePred Q]
    (h1 : ∀ a b : ℕ, ¬ P (a % m) → Q a → Nat.Prime (n - 2 ^ a) →
      ¬ P (b % m) → Q b → Nat.Prime (n - 2 ^ b) → a = b)
    (h2 : ∀ a b : ℕ, ¬ P (a % m) → ¬ Q a → Nat.Prime (n - 2 ^ a) →
      ¬ P (b % m) → ¬ Q b → Nat.Prime (n - 2 ^ b) → a = b) :
    f n ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + 2 := by
  rw [f_eq_card_filter]
  set S := (Finset.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))
  set K := S.filter (fun k => ¬ P (k % m))
  have hsub : S ⊆ S.filter (fun k => P (k % m)) ∪ K := by
    intro k hk
    by_cases hP : P (k % m)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hP⟩)
  have hKsub : K ⊆ K.filter Q ∪ K.filter (fun k => ¬ Q k) := by
    intro k hk
    by_cases hQ : Q k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hQ⟩)
  have hc1 : (K.filter Q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [K, S, Finset.mem_filter] at ha hb
    exact h1 a b ha.1.2 ha.2 ha.1.1.2 hb.1.2 hb.2 hb.1.1.2
  have hc2 : (K.filter (fun k => ¬ Q k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [K, S, Finset.mem_filter] at ha hb
    exact h2 a b ha.1.2 ha.2 ha.1.1.2 hb.1.2 hb.2 hb.1.1.2
  have hK : K.card ≤ 2 :=
    (Finset.card_le_card hKsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hc1 hc2))
  have hsurv : (S.filter (fun k => P (k % m))).card ≤
      ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card := by
    refine Finset.card_le_card ?_
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1.1, hk.2⟩
  calc S.card
      ≤ (S.filter (fun k => P (k % m)) ∪ K).card := Finset.card_le_card hsub
    _ ≤ (S.filter (fun k => P (k % m))).card + K.card := Finset.card_union_le _ _
    _ ≤ ((Finset.range (Nat.log2 n + 1)).filter (fun k => P (k % m))).card + 2 :=
        Nat.add_le_add hsurv hK

/-- Auxiliary power-of-two difference uniqueness: `2 ^ a = 2 ^ b + 2` forces `b = 1, a = 2`. -/
private lemma two_pow_eq_add_two {a b : ℕ} (h : 2 ^ a = 2 ^ b + 2) : b = 1 ∧ a = 2 := by
  have hb_lt : b < a := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  have hba : 2 ^ b ∣ 2 ^ a := Nat.pow_dvd_pow 2 (le_of_lt hb_lt)
  have hdvd : 2 ^ b ∣ 2 := by
    have hsub : 2 ^ b ∣ 2 ^ a - 2 ^ b := Nat.dvd_sub hba dvd_rfl
    have heq : 2 ^ a - 2 ^ b = 2 := by omega
    rwa [heq] at hsub
  have hble : 2 ^ b ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hb1 : b ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    omega
  interval_cases b
  · exfalso
    have h2a : 2 ^ a = 3 := by omega
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by intro ha; subst ha; omega)
    omega
  · refine ⟨rfl, ?_⟩
    have h2a : 2 ^ a = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2a

/-- Auxiliary power-of-two difference uniqueness: `2 ^ a = 2 ^ b + 4` forces `b = 2, a = 3`. -/
private lemma two_pow_eq_add_four {a b : ℕ} (h : 2 ^ a = 2 ^ b + 4) : b = 2 ∧ a = 3 := by
  have hb_lt : b < a := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  have hba : 2 ^ b ∣ 2 ^ a := Nat.pow_dvd_pow 2 (le_of_lt hb_lt)
  have hdvd : 2 ^ b ∣ 4 := by
    have hsub : 2 ^ b ∣ 2 ^ a - 2 ^ b := Nat.dvd_sub hba dvd_rfl
    have heq : 2 ^ a - 2 ^ b = 4 := by omega
    rwa [heq] at hsub
  have hble : 2 ^ b ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hb2 : b ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    omega
  interval_cases b
  · exfalso
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by intro ha; subst ha; omega)
    omega
  · exfalso
    have ha2 : 2 ≤ a := by omega
    have h4 : 4 ∣ 2 ^ a := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_dvd_pow 2 ha2
    omega
  · refine ⟨rfl, ?_⟩
    have h2a : 2 ^ a = 2 ^ 3 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2a

/-- Auxiliary power-of-two difference uniqueness: `2 ^ a = 2 ^ b + 14` forces `b = 1, a = 4`. -/
private lemma two_pow_eq_add_fourteen {a b : ℕ} (h : 2 ^ a = 2 ^ b + 14) : b = 1 ∧ a = 4 := by
  have hb_lt : b < a := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  have hba : 2 ^ b ∣ 2 ^ a := Nat.pow_dvd_pow 2 (le_of_lt hb_lt)
  have hdvd : 2 ^ b ∣ 14 := by
    have hsub : 2 ^ b ∣ 2 ^ a - 2 ^ b := Nat.dvd_sub hba dvd_rfl
    have heq : 2 ^ a - 2 ^ b = 14 := by omega
    rwa [heq] at hsub
  have hb1 : b ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h4 : 4 ∣ 2 ^ b := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_dvd_pow 2 hgt
    have h414 : 4 ∣ 14 := dvd_trans h4 hdvd
    omega
  interval_cases b
  · exfalso
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by intro ha; subst ha; omega)
    omega
  · refine ⟨rfl, ?_⟩
    have h2a : 2 ^ a = 2 ^ 4 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2a

/-- Tail bound: `((Finset.range (L % m + 1)).filter P).card ≤ ((Finset.range m).filter P).card`. -/
private lemma card_tail_le_full {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    ((Finset.range (L % m + 1)).filter P).card ≤ ((Finset.range m).filter P).card := by
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  have hlt : L % m < m := Nat.mod_lt L hm
  exact ⟨by omega, hk.2⟩

/-- Mod-3 sieve upper bound: if `3 ∤ n`, then `f n ≤ Nat.log2 n / 2 + 2`. -/
theorem f_le_of_not_three_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    f n ≤ Nat.log2 n / 2 + 2 := by
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hstep := f_le_of_periodic_sieve (n := n) (m := 2) (fun r => r = 1) {3} (by
      intro k hk hprime
      have hk0 : k % 2 = 0 := by omega
      have h2k : 2 ^ k % 3 = 1 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k, hk0]; decide
      have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (h1.trans h2k.symm)
      simp only [Finset.mem_singleton]
      omega)
    rw [card_range_succ_filter_mod 2 (by decide) (fun r => r = 1)] at hstep
    have htail := card_tail_le_full (by decide : 0 < 2) (fun r => r = 1) (Nat.log2 n)
    have hfull : ((Finset.range 2).filter (fun r => r = 1)).card = 1 := by decide
    have hcard3 : ({3} : Finset ℕ).card = 1 := by decide
    rw [hfull, hcard3] at hstep
    rw [hfull] at htail
    omega
  · have hstep := f_le_of_periodic_sieve (n := n) (m := 2) (fun r => r = 0) {3} (by
      intro k hk hprime
      have hk1 : k % 2 = 1 := by omega
      have h2k : 2 ^ k % 3 = 2 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k, hk1]; decide
      have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (h2.trans h2k.symm)
      simp only [Finset.mem_singleton]
      omega)
    rw [card_range_succ_filter_mod 2 (by decide) (fun r => r = 0)] at hstep
    have htail := card_tail_le_full (by decide : 0 < 2) (fun r => r = 0) (Nat.log2 n)
    have hfull : ((Finset.range 2).filter (fun r => r = 0)).card = 1 := by decide
    have hcard3 : ({3} : Finset ℕ).card = 1 := by decide
    rw [hfull, hcard3] at hstep
    rw [hfull] at htail
    omega

/-- Mod-5 sieve upper bound: if `5 ∤ n`, then `f n ≤ (3 * Nat.log2 n) / 4 + 3`. -/
theorem f_le_of_not_five_dvd {n : ℕ} (h5 : ¬ 5 ∣ n) :
    f n ≤ (3 * Nat.log2 n) / 4 + 3 := by
  have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have hfor_r : ∀ r₀ : ℕ, r₀ < 4 → 2 ^ r₀ % 5 = n % 5 →
      f n ≤ (3 * Nat.log2 n) / 4 + 3 := by
    intro r₀ hr₀ h2r
    have hstep := f_le_of_periodic_sieve (n := n) (m := 4) (fun r => r ≠ r₀) {5} (by
      intro k hk hprime
      push Not at hk
      have h2k : 2 ^ k % 5 = n % 5 := by
        rw [two_pow_mod_periodic (d := 4) (by decide) k, hk, h2r]
      have heq := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime h2k.symm
      simp only [Finset.mem_singleton]
      omega)
    rw [card_range_succ_filter_mod 4 (by decide) (fun r => r ≠ r₀)] at hstep
    have hcard5 : ({5} : Finset ℕ).card = 1 := by decide
    have hfull : ((Finset.range 4).filter (fun r => r ≠ r₀)).card = 3 := by
      interval_cases r₀ <;> decide
    have htail_le : ((Finset.range (Nat.log2 n % 4 + 1)).filter (fun r => r ≠ r₀)).card ≤
        (3 * (Nat.log2 n % 4)) / 4 + 2 := by
      have hrem : Nat.log2 n % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize Nat.log2 n % 4 = rv at hrem ⊢
      interval_cases r₀ <;> interval_cases rv <;> decide
    rw [hfull, hcard5] at hstep
    omega
  rcases hmod with h | h | h | h
  · exact hfor_r 0 (by decide) (by omega)
  · exact hfor_r 1 (by decide) (by omega)
  · exact hfor_r 3 (by decide) (by omega)
  · exact hfor_r 2 (by decide) (by omega)

/-- Helper proving that for `n % 15 ∈ {7, 11, 13, 14}`, 3 of 4 residues `k % 4` force
    `n - 2 ^ k ∈ {3, 5}`. -/
private lemma mod15_disjoint_kill {n : ℕ}
    (h15 : n % 15 = 7 ∨ n % 15 = 11 ∨ n % 15 = 13 ∨ n % 15 = 14) :
    ∃ r4 < 4, ∀ k : ℕ, k % 4 ≠ r4 → Nat.Prime (n - 2 ^ k) → n - 2 ^ k = 3 ∨ n - 2 ^ k = 5 := by
  rcases h15 with h | h | h | h
  · refine ⟨3, by decide, fun k hk hprime => ?_⟩
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := by omega
    rcases hk4 with h0 | h1 | h2
    · left
      have h2k : 2 ^ k % 3 = 1 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 0 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
    · right
      have h2k : 2 ^ k % 5 = 2 := by
        rw [two_pow_mod_periodic (d := 4) (by decide) k, h1]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime (by omega)
      omega
    · left
      have h2k : 2 ^ k % 3 = 1 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 0 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
  · refine ⟨2, by decide, fun k hk hprime => ?_⟩
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases hk4 with h0 | h1 | h3
    · right
      have h2k : 2 ^ k % 5 = 1 := by
        rw [two_pow_mod_periodic (d := 4) (by decide) k, h0]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime (by omega)
      omega
    · left
      have h2k : 2 ^ k % 3 = 2 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 1 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
    · left
      have h2k : 2 ^ k % 3 = 2 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 1 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
  · refine ⟨1, by decide, fun k hk hprime => ?_⟩
    have hk4 : k % 4 = 0 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h0 | h2 | h3
    · left
      have h2k : 2 ^ k % 3 = 1 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 0 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
    · left
      have h2k : 2 ^ k % 3 = 1 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 0 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
    · right
      have h2k : 2 ^ k % 5 = 3 := by
        rw [two_pow_mod_periodic (d := 4) (by decide) k, h3]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime (by omega)
      omega
  · refine ⟨0, by decide, fun k hk hprime => ?_⟩
    have hk4 : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h1 | h2 | h3
    · left
      have h2k : 2 ^ k % 3 = 2 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 1 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega
    · right
      have h2k : 2 ^ k % 5 = 4 := by
        rw [two_pow_mod_periodic (d := 4) (by decide) k, h2]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 5) hprime (by omega)
      omega
    · left
      have h2k : 2 ^ k % 3 = 2 := by
        rw [two_pow_mod_periodic (d := 2) (by decide) k]; have : k % 2 = 1 := by omega
        rw [this]; decide
      have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hprime (by omega)
      omega

/-- Sharp disjoint `{3, 5}` modular sieve: when `n % 15 ∈ {7, 11, 13, 14}`
    (i.e. `3 ∤ n`, `5 ∤ n`, and `n % 15` is not a power of 2 mod 15),
    only 1 of every 4 exponents survives, giving `f n ≤ Nat.log2 n / 4 + 2`. -/
theorem f_le_of_mod_fifteen_disjoint {n : ℕ}
    (h15 : n % 15 = 7 ∨ n % 15 = 11 ∨ n % 15 = 13 ∨ n % 15 = 14) :
    f n ≤ Nat.log2 n / 4 + 2 := by
  by_cases hn7 : n = 7
  · subst hn7; decide
  obtain ⟨r₀, hr₀, hkill⟩ := mod15_disjoint_kill h15
  have hstep := f_le_of_periodic_sieve_exc_one (n := n) (m := 4) (fun r => r = r₀) (by
    intro a b ha hpa hb hpb
    have h1 := hkill a ha hpa
    have h2 := hkill b hb hpb
    have ha_lt : 2 ^ a < n := two_pow_lt_of_prime_sub hpa
    have hb_lt : 2 ^ b < n := two_pow_lt_of_prime_sub hpb
    rcases h1 with ha3 | ha5 <;> rcases h2 with hb3 | hb5
    · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega)
    · exfalso
      obtain ⟨rfl, rfl⟩ := two_pow_eq_add_two (by omega : 2 ^ a = 2 ^ b + 2)
      omega
    · exfalso
      obtain ⟨rfl, rfl⟩ := two_pow_eq_add_two (by omega : 2 ^ b = 2 ^ a + 2)
      omega
    · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega))
  rw [card_range_succ_filter_mod 4 (by decide) (fun r => r = r₀)] at hstep
  have htail := card_tail_le_full (by decide : 0 < 4) (fun r => r = r₀) (Nat.log2 n)
  have hfull : ((Finset.range 4).filter (fun r => r = r₀)).card = 1 := by
    interval_cases r₀ <;> decide
  rw [hfull] at hstep htail
  omega

/-- Independent `{3, 7}` modular sieve: `ord_3(2) = 2` and `ord_7(2) = 3` are coprime,
    so whenever `3 ∤ n` and `n % 7 ∈ {1, 2, 4}`, only 2 of every 6 exponents survive,
    giving `f n ≤ Nat.log2 n / 3 + 3`. -/
theorem f_le_of_not_three_dvd_and_mod_seven {n : ℕ}
    (h3 : ¬ 3 ∣ n) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :
    f n ≤ Nat.log2 n / 3 + 3 := by
  by_cases hn11 : n = 11
  · subst hn11; decide
  have hmod3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hcore : ∀ (r3 r7 : ℕ), r3 < 2 → r7 < 3 →
      2 ^ r3 % 3 = n % 3 → 2 ^ r7 % 7 = n % 7 →
      f n ≤ Nat.log2 n / 3 + 3 := by
    intro r3 r7 hr3 hr7 h2r3 h2r7
    have hstep := f_le_of_periodic_sieve_exc_one (n := n) (m := 6)
      (fun r => r % 2 ≠ r3 ∧ r % 3 ≠ r7) (by
        intro a b ha hpa hb hpb
        have hkill : ∀ k : ℕ, ¬ (k % 6 % 2 ≠ r3 ∧ k % 6 % 3 ≠ r7) →
            Nat.Prime (n - 2 ^ k) → n - 2 ^ k = 3 ∨ n - 2 ^ k = 7 := by
          intro k hk hpk
          by_cases hk3 : k % 2 = r3
          · left
            have h2k : 2 ^ k % 3 = n % 3 := by
              rw [two_pow_mod_periodic (d := 2) (by decide) k, hk3, h2r3]
            have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hpk h2k.symm
            omega
          · right
            have hk7 : k % 3 = r7 := by omega
            have h2k : 2 ^ k % 7 = n % 7 := by
              rw [two_pow_mod_periodic (d := 3) (by decide) k, hk7, h2r7]
            have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 7) hpk h2k.symm
            omega
        have h1 := hkill a ha hpa
        have h2 := hkill b hb hpb
        have ha_lt : 2 ^ a < n := two_pow_lt_of_prime_sub hpa
        have hb_lt : 2 ^ b < n := two_pow_lt_of_prime_sub hpb
        rcases h1 with ha3 | ha7 <;> rcases h2 with hb3 | hb7
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega)
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_four (by omega : 2 ^ a = 2 ^ b + 4)
          omega
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_four (by omega : 2 ^ b = 2 ^ a + 4)
          omega
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega))
    rw [card_range_succ_filter_mod 6 (by decide) (fun r => r % 2 ≠ r3 ∧ r % 3 ≠ r7)] at hstep
    have htail := card_tail_le_full (by decide : 0 < 6)
      (fun r => r % 2 ≠ r3 ∧ r % 3 ≠ r7) (Nat.log2 n)
    have hfull : ((Finset.range 6).filter (fun r => r % 2 ≠ r3 ∧ r % 3 ≠ r7)).card = 2 := by
      interval_cases r3 <;> interval_cases r7 <;> decide
    rw [hfull] at hstep htail
    omega
  rcases hmod3 with h3v | h3v <;> rcases h7 with h7v | h7v | h7v
  · exact hcore 0 0 (by decide) (by decide) (by omega) (by omega)
  · exact hcore 0 1 (by decide) (by decide) (by omega) (by omega)
  · exact hcore 0 2 (by decide) (by decide) (by omega) (by omega)
  · exact hcore 1 0 (by decide) (by decide) (by omega) (by omega)
  · exact hcore 1 1 (by decide) (by decide) (by omega) (by omega)
  · exact hcore 1 2 (by decide) (by decide) (by omega) (by omega)

/-- `{3, 17}` opposite-parity modular sieve: 5 of every 8 exponents are killed by `{3, 17}`,
    giving `f n ≤ (3 * (Nat.log2 n + 4)) / 8 + 2`. -/
theorem f_le_of_mod_three_and_seventeen {n : ℕ}
    (h : (n % 3 = 1 ∧ (n % 17 = 2 ∨ n % 17 = 8 ∨ n % 17 = 9 ∨ n % 17 = 15)) ∨
         (n % 3 = 2 ∧ (n % 17 = 1 ∨ n % 17 = 4 ∨ n % 17 = 13 ∨ n % 17 = 16))) :
    f n ≤ (3 * (Nat.log2 n + 4)) / 8 + 2 := by
  by_cases hn19 : n = 19
  · subst hn19; decide
  have hcore : ∀ (r3 r17 : ℕ), r3 < 2 → r17 < 8 → r17 % 2 ≠ r3 →
      2 ^ r3 % 3 = n % 3 → 2 ^ r17 % 17 = n % 17 →
      f n ≤ (3 * (Nat.log2 n + 4)) / 8 + 2 := by
    intro r3 r17 hr3 hr17 hpar h2r3 h2r17
    have hstep := f_le_of_periodic_sieve_exc_one (n := n) (m := 8)
      (fun r => r % 2 ≠ r3 ∧ r ≠ r17) (by
        intro a b ha hpa hb hpb
        have hkill : ∀ k : ℕ, ¬ (k % 8 % 2 ≠ r3 ∧ k % 8 ≠ r17) →
            Nat.Prime (n - 2 ^ k) → n - 2 ^ k = 3 ∨ n - 2 ^ k = 17 := by
          intro k hk hpk
          by_cases hk3 : k % 2 = r3
          · left
            have h2k : 2 ^ k % 3 = n % 3 := by
              rw [two_pow_mod_periodic (d := 2) (by decide) k, hk3, h2r3]
            have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 3) hpk h2k.symm
            omega
          · right
            have hk17 : k % 8 = r17 := by omega
            have h2k : 2 ^ k % 17 = n % 17 := by
              rw [two_pow_mod_periodic (d := 8) (by decide) k, hk17, h2r17]
            have := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 17) hpk h2k.symm
            omega
        have h1 := hkill a ha hpa
        have h2 := hkill b hb hpb
        have ha_lt : 2 ^ a < n := two_pow_lt_of_prime_sub hpa
        have hb_lt : 2 ^ b < n := two_pow_lt_of_prime_sub hpb
        rcases h1 with ha3 | ha17 <;> rcases h2 with hb3 | hb17
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega)
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_fourteen (by omega : 2 ^ a = 2 ^ b + 14)
          omega
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_fourteen (by omega : 2 ^ b = 2 ^ a + 14)
          omega
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega))
    rw [card_range_succ_filter_mod 8 (by decide) (fun r => r % 2 ≠ r3 ∧ r ≠ r17)] at hstep
    have hfull : ((Finset.range 8).filter (fun r => r % 2 ≠ r3 ∧ r ≠ r17)).card = 3 := by
      interval_cases r3 <;> interval_cases r17 <;> first | omega | decide
    have htail_le :
        ((Finset.range (Nat.log2 n % 8 + 1)).filter (fun r => r % 2 ≠ r3 ∧ r ≠ r17)).card ≤
          (3 * (Nat.log2 n % 8 + 4)) / 8 + 1 := by
      have hrem : Nat.log2 n % 8 < 8 := Nat.mod_lt _ (by decide)
      generalize Nat.log2 n % 8 = rv at hrem ⊢
      interval_cases r3 <;> interval_cases r17 <;>
        first | omega | (interval_cases rv <;> decide)
    rw [hfull] at hstep
    omega
  rcases h with ⟨h3, h17⟩ | ⟨h3, h17⟩
  · rcases h17 with h17 | h17 | h17 | h17
    · exact hcore 0 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 0 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 0 7 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 0 5 (by decide) (by decide) (by decide) (by omega) (by omega)
  · rcases h17 with h17 | h17 | h17 | h17
    · exact hcore 1 0 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 1 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 1 6 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact hcore 1 4 (by decide) (by decide) (by decide) (by omega) (by omega)

/-- Combined `{3, 5, 7}` sieve: 10 of every 12 exponents are killed, giving
    `f n ≤ Nat.log2 n / 6 + 4`. -/
theorem f_le_of_mod_105_sieve {n : ℕ}
    (h15 : n % 15 = 7 ∨ n % 15 = 11 ∨ n % 15 = 13 ∨ n % 15 = 14)
    (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :
    f n ≤ Nat.log2 n / 6 + 4 := by
  have hn7 : n ≠ 7 := by omega
  obtain ⟨r4, hr4, hkill15⟩ := mod15_disjoint_kill h15
  have hcore : ∀ r7 : ℕ, r7 < 3 → 2 ^ r7 % 7 = n % 7 →
      f n ≤ Nat.log2 n / 6 + 4 := by
    intro r7 hr7 h2r7
    have hstep := f_le_of_periodic_sieve_exc_two (n := n) (m := 12)
      (fun r => r % 4 = r4 ∧ r % 3 ≠ r7) (fun k => k % 4 ≠ r4)
      (by
        intro a b _ ha4 hpa _ hb4 hpb
        have h1 := hkill15 a ha4 hpa
        have h2 := hkill15 b hb4 hpb
        have ha_lt : 2 ^ a < n := two_pow_lt_of_prime_sub hpa
        have hb_lt : 2 ^ b < n := two_pow_lt_of_prime_sub hpb
        rcases h1 with ha3 | ha5 <;> rcases h2 with hb3 | hb5
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega)
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_two (by omega : 2 ^ a = 2 ^ b + 2)
          omega
        · exfalso
          obtain ⟨rfl, rfl⟩ := two_pow_eq_add_two (by omega : 2 ^ b = 2 ^ a + 2)
          omega
        · exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega))
      (by
        intro a b ha hna4 hpa hb hnb4 hpb
        push Not at hna4 hnb4
        have ha7 : a % 3 = r7 := by omega
        have hb7 : b % 3 = r7 := by omega
        have h2a : 2 ^ a % 7 = n % 7 := by
          rw [two_pow_mod_periodic (d := 3) (by decide) a, ha7, h2r7]
        have h2b : 2 ^ b % 7 = n % 7 := by
          rw [two_pow_mod_periodic (d := 3) (by decide) b, hb7, h2r7]
        have heqa := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 7) hpa h2a.symm
        have heqb := eq_add_two_pow_of_prime_sub_mod (by decide : Nat.Prime 7) hpb h2b.symm
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ a = 2 ^ b by omega))
    rw [card_range_succ_filter_mod 12 (by decide) (fun r => r % 4 = r4 ∧ r % 3 ≠ r7)] at hstep
    have htail := card_tail_le_full (by decide : 0 < 12)
      (fun r => r % 4 = r4 ∧ r % 3 ≠ r7) (Nat.log2 n)
    have hfull : ((Finset.range 12).filter (fun r => r % 4 = r4 ∧ r % 3 ≠ r7)).card = 2 := by
      interval_cases r4 <;> interval_cases r7 <;> decide
    rw [hfull] at hstep htail
    omega
  rcases h7 with h7v | h7v | h7v
  · exact hcore 0 (by decide) (by omega)
  · exact hcore 1 (by decide) (by omega)
  · exact hcore 2 (by decide) (by omega)

/-- Exact `{3, 5}` sieve overlap obstruction: when `n % 15 ∈ {1, 2, 4, 8}`,
    the mod-5 exclusion is subsumed by the mod-3 exclusion, leaving 2 of the 4 residues
    `k % 4` (density 1/2, not 1/4 or 3/8) coprime to both 3 and 5. -/
theorem mod15_pow2_surviving_residues {r : ℕ}
    (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8) :
    ((Finset.range 4).filter (fun k => r % 3 ≠ 2 ^ k % 3 ∧ r % 5 ≠ 2 ^ k % 5)).card = 2 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

end Erdos236
