import Erdos236.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Order O(1) and Natural Density-1 Closure for Erdős Problem #236

Proves:
1. Double-counting bound `∑ n ∈ Icc 1 N, f n ≤ (Nat.log2 N + 1) * Nat.primeCounting N`.
2. Elementary Chebyshev prime-counting bound `(Nat.primeCounting N : ℝ) ≤ 5 * N / Real.log N`
   for `N ≥ 2` via Mathlib's `Chebyshev.theta_le_log4_mul_x`.
3. Average-order bound `∑ n ∈ Icc 1 N, f n ≤ 15 * N` for all `N`.
4. Markov exception bound and natural density-1 closure of `f n = o(log n)`
   (both per-`ε` and on a single explicit computable density-1 set `S = {n | f n ^ 2 ≤ Nat.log2 n}`).
-/

open Filter Topology

namespace Erdos236

/-- Cardinality of `Nat.primesLE N` equals `Nat.primeCounting N`. -/
lemma card_primesLE_eq_primeCounting (N : ℕ) :
    (Nat.primesLE N).card = Nat.primeCounting N := by
  rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]

/-- Double-counting bound relating the cumulative sum of `f` to `Nat.primeCounting`. -/
theorem sum_f_le_log2_mul_primeCounting (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n ≤ (Nat.log2 N + 1) * Nat.primeCounting N := by
  let S : ℕ → Finset ℕ := fun n =>
    (Finset.range (Nat.log2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))
  have hsum : ∑ n ∈ Finset.Icc 1 N, f n = ((Finset.Icc 1 N).sigma S).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact f_eq_card_filter n
  rw [hsum, ← card_primesLE_eq_primeCounting N, ← Finset.card_range (Nat.log2 N + 1),
    ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x.2, x.1 - 2 ^ x.2)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range, S] at hx
    rcases hx with ⟨⟨_, hnN⟩, hk, hprime⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_primesLE]
    refine ⟨?_, Nat.sub_le _ _ |>.trans hnN, hprime⟩
    have hlog_mono : Nat.log2 x.1 ≤ Nat.log2 N := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hnN
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, S] at hx hy
    have hk : x.2 = y.2 := congrArg Prod.fst hxy
    have hp : x.1 - 2 ^ x.2 = y.1 - 2 ^ y.2 := congrArg Prod.snd hxy
    have hxlt : 2 ^ x.2 < x.1 := two_pow_lt_of_prime_sub hx.2.2
    have hylt : 2 ^ y.2 < y.1 := two_pow_lt_of_prime_sub hy.2.2
    have hn : x.1 = y.1 := by rw [hk] at hp hxlt; omega
    cases x; cases y
    simp only at hn hk
    subst hn; subst hk; rfl

/-- Elementary Chebyshev upper bound `π(N) ≤ 5 N / log N` for all `N ≥ 2`. -/
theorem chebyshev_primeCounting_le (N : ℕ) (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  rw [le_div_iff₀ hlogN_pos]
  let M := Nat.sqrt N
  let P := Nat.primesLE N
  let A := P.filter (fun p => p ≤ M)
  let B := P.filter (fun p => M < p)
  have hcard : Nat.primeCounting N = A.card + B.card := by
    rw [← card_primesLE_eq_primeCounting N]
    have hunion : P = A ∪ B := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hle : p ≤ M
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp, not_le.mp hle⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_filter] at hpA hpB
      omega
    change P.card = A.card + B.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound on small primes A: A.card ≤ M ≤ √N
  have hA_le_M : A.card ≤ M := by
    have hsub : A ⊆ Finset.Icc 1 M := by
      intro p hp
      simp only [A, P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.2.one_le, hp.2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg N)]
    have hsq : M * M ≤ N := Nat.sqrt_le N
    have hsq' : (M : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
    simpa [sq] using hsq'
  have hA_real : (A.card : ℝ) ≤ Real.sqrt (N : ℝ) :=
    le_trans (by exact_mod_cast hA_le_M) hM_le_sqrt
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hA_mul : (A.card : ℝ) * Real.log (N : ℝ) ≤ 2 * (N : ℝ) := by
    have hlog_eq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_sqrt (le_of_lt hN_pos)]
      ring
    have hlog_le : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    calc (A.card : ℝ) * Real.log (N : ℝ)
        ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hA_real (le_of_lt hlogN_pos)
      _ = 2 * Real.sqrt (N : ℝ) * Real.log (Real.sqrt (N : ℝ)) := by rw [hlog_eq]; ring
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
          have h2s : 0 ≤ 2 * Real.sqrt (N : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog_le h2s
      _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * (N : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hN_pos)]
  -- Bound on large primes B via Chebyshev's θ(N) ≤ (log 4) * N
  have hB_mul : (B.card : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.log 4 * (N : ℝ) := by
    have hsum_ge : (B.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ ∑ p ∈ B, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [B, P, Finset.mem_filter, Nat.mem_primesLE] at hp
      have hp_gt_sqrt : N < p * p := by
        have h1 : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
        have h2 : M + 1 ≤ p := hp.2
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
      have hp_gt_sqrtR : (N : ℝ) < (p : ℝ) ^ 2 := by
        have : (N : ℝ) < (p : ℝ) * (p : ℝ) := by exact_mod_cast hp_gt_sqrt
        simpa [sq] using this
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
      have hlog_lt : Real.log (N : ℝ) < 2 * Real.log (p : ℝ) := by
        have h := Real.log_lt_log hN_pos hp_gt_sqrtR
        rw [Real.log_pow] at h
        simpa using h
      linarith
    have hsum_le_theta : ∑ p ∈ B, Real.log (p : ℝ) ≤ Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log N]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun p hp _ => ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact Real.log_nonneg hp1
    have htheta_le : Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    linarith
  have hlog4_lt : Real.log 4 < 3 / 2 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have htot : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤
      (2 + 2 * Real.log 4) * (N : ℝ) := by
    rw [hcard, Nat.cast_add, add_mul]
    linarith
  calc (Nat.primeCounting N : ℝ) * Real.log (N : ℝ)
      ≤ (2 + 2 * Real.log 4) * (N : ℝ) := htot
    _ ≤ 5 * (N : ℝ) := by
        have h5 : 2 + 2 * Real.log 4 ≤ 5 := by linarith
        exact mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg N)

/-- Natural-number form of the Chebyshev log-factor bound:
    `(Nat.log2 N + 1) * π(N) ≤ 15 * N` for all `N`. -/
theorem log2_add_one_mul_primeCounting_le (N : ℕ) :
    (Nat.log2 N + 1) * Nat.primeCounting N ≤ 15 * N := by
  by_cases hN : N < 2
  · interval_cases N <;> simp [Nat.primeCounting_zero, Nat.primeCounting_one]
  push Not at hN
  have hlog2_pos : 1 ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  have hpow_le : 2 ^ Nat.log2 N ≤ N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlog2_real : (Nat.log2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpowR : ((2 : ℝ) ^ Nat.log2 N) ≤ (N : ℝ) := by exact_mod_cast hpow_le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 N := by positivity
    have h := Real.log_le_log hpos hpowR
    rwa [Real.log_pow] at h
  have hcheb : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤ 5 * (N : ℝ) := by
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    exact (le_div_iff₀ hlogN_pos).mp (chebyshev_primeCounting_le N hN)
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hstep : ((Nat.log2 N + 1 : ℕ) : ℝ) * (Nat.primeCounting N : ℝ) * Real.log 2 ≤
      10 * (N : ℝ) := by
    have h2l : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log2 N : ℝ) := by
      exact_mod_cast (by omega : Nat.log2 N + 1 ≤ 2 * Nat.log2 N)
    calc ((Nat.log2 N + 1 : ℕ) : ℝ) * (Nat.primeCounting N : ℝ) * Real.log 2
        ≤ (2 * (Nat.log2 N : ℝ)) * (Nat.primeCounting N : ℝ) * Real.log 2 := by
          have hnn : 0 ≤ (Nat.primeCounting N : ℝ) * Real.log 2 := by
            exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos (by norm_num)))
          calc ((Nat.log2 N + 1 : ℕ) : ℝ) * (Nat.primeCounting N : ℝ) * Real.log 2
              = ((Nat.log2 N + 1 : ℕ) : ℝ) * ((Nat.primeCounting N : ℝ) * Real.log 2) := by ring
            _ ≤ (2 * (Nat.log2 N : ℝ)) * ((Nat.primeCounting N : ℝ) * Real.log 2) :=
                mul_le_mul_of_nonneg_right h2l hnn
            _ = (2 * (Nat.log2 N : ℝ)) * (Nat.primeCounting N : ℝ) * Real.log 2 := by ring
      _ = 2 * (Nat.primeCounting N : ℝ) * ((Nat.log2 N : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := by
          have hnn : 0 ≤ 2 * (Nat.primeCounting N : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog2_real hnn
      _ = 2 * ((Nat.primeCounting N : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 2 * (5 * (N : ℝ)) := by linarith
      _ = 10 * (N : ℝ) := by ring
  have hfinalR : (((Nat.log2 N + 1) * Nat.primeCounting N : ℕ) : ℝ) ≤ (15 * N : ℕ) := by
    have hnn : 0 ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) * (Nat.primeCounting N : ℝ) := by positivity
    have hmul : ((Nat.log2 N + 1 : ℕ) : ℝ) * (Nat.primeCounting N : ℝ) * (2 / 3) ≤
        10 * (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) hnn) hstep
    push_cast at hmul ⊢
    linarith
  exact_mod_cast hfinalR

/-- Unconditional O(1) average-order bound for `Erdos236.f`. -/
theorem sum_f_le_fifteen_mul (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n ≤ 15 * N :=
  (sum_f_le_log2_mul_primeCounting N).trans (log2_add_one_mul_primeCounting_le N)

/-- Discrete Markov inequality for `Erdos236.f`. -/
theorem markov_f_ge_le (N T : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => T ≤ f n)).card * T ≤ 15 * N := by
  calc ((Finset.Icc 1 N).filter (fun n => T ≤ f n)).card * T
      = ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => T ≤ f n), T := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => T ≤ f n), f n := by
        refine Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.Icc 1 N, f n :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 15 * N := sum_f_le_fifteen_mul N

/-- Helper: `Real.sqrt` tends to `atTop`. -/
private lemma tendsto_real_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(max 0 b) ^ 2, fun x hx => ?_⟩
  have h0 : 0 ≤ max 0 b := le_max_left 0 b
  calc b ≤ max 0 b := le_max_right 0 b
    _ = Real.sqrt ((max 0 b) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-- Helper: `(Nat.sqrt N : ℝ) / N → 0` as `N → ∞`. -/
private lemma tendsto_sqrt_div_self :
    Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_real_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h1
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hle : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hsq' : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
    simpa [sq] using hsq'
  calc (Nat.sqrt N : ℝ) / (N : ℝ)
      ≤ Real.sqrt (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hle (le_of_lt hN_pos)
    _ = 1 / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hN_pos) (ne_of_gt hsqrt_pos)]
        rw [one_mul, Real.mul_self_sqrt (le_of_lt hN_pos)]

/-- Natural density 0 of exceptions to `(f n : ℝ) < ε * Real.log n` for every `ε > 0`. -/
theorem erdos_236_density_zero_exceptions (ε : ℝ) (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => ε * Real.log (n : ℝ) ≤ (f n : ℝ))).card : ℝ) /
          (N : ℝ))
      atTop (nhds 0) := by
  have hbound_top :
      Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ) + 30 / (ε * Real.log (N : ℝ)))
        atTop (nhds 0) := by
    have h2 : Tendsto (fun N : ℕ => 30 / (ε * Real.log (N : ℝ))) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
    simpa using tendsto_sqrt_div_self.add h2
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hbound_top
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let K := Nat.sqrt N
  let Bad := (Finset.Icc 1 N).filter (fun n : ℕ => ε * Real.log (n : ℝ) ≤ (f n : ℝ))
  let BadLo := Bad.filter (fun n => n ≤ K)
  let BadHi := Bad.filter (fun n => K < n)
  have hcard_eq : Bad.card = BadLo.card + BadHi.card := by
    have hu : Bad = BadLo ∪ BadHi := by
      ext n
      simp only [BadLo, BadHi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn
        by_cases hle : n ≤ K
        · exact Or.inl ⟨hn, hle⟩
        · exact Or.inr ⟨hn, not_le.mp hle⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hd : Disjoint BadLo BadHi := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [BadLo, BadHi, Finset.mem_filter] at h1 h2
      omega
    rw [hu, Finset.card_union_of_disjoint hd]
  have hlo : BadLo.card ≤ K := by
    have hsub : BadLo ⊆ Finset.Icc 1 K := by
      intro n hn
      simp only [BadLo, Bad, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1.1.1, hn.2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhi_sum : (BadHi.card : ℝ) * (ε * Real.log (N : ℝ) / 2) ≤ 15 * (N : ℝ) := by
    calc (BadHi.card : ℝ) * (ε * Real.log (N : ℝ) / 2)
        = ∑ _n ∈ BadHi, (ε * Real.log (N : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ BadHi, (f n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [BadHi, Bad, Finset.mem_filter, Finset.mem_Icc] at hn
          have hgt : N < n * n := by
            have h1 : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul hn.2 hn.2)
          have hgtR : (N : ℝ) < (n : ℝ) ^ 2 := by
            have : (N : ℝ) < (n : ℝ) * (n : ℝ) := by exact_mod_cast hgt
            simpa [sq] using this
          have hlog_lt : Real.log (N : ℝ) < 2 * Real.log (n : ℝ) := by
            have h := Real.log_lt_log hN_pos hgtR
            rw [Real.log_pow] at h
            simpa using h
          have h1 : ε * Real.log (N : ℝ) / 2 ≤ ε * Real.log (n : ℝ) := by
            nlinarith
          exact le_trans h1 hn.1.2
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (f n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      _ ≤ 15 * (N : ℝ) := by
          exact_mod_cast sum_f_le_fifteen_mul N
  have hhi_div : (BadHi.card : ℝ) / (N : ℝ) ≤ 30 / (ε * Real.log (N : ℝ)) := by
    have hdenom : 0 < ε * Real.log (N : ℝ) := mul_pos hε hlogN_pos
    rw [div_le_div_iff₀ hN_pos hdenom]
    linarith
  have hlo_div : (BadLo.card : ℝ) / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt hN_pos)
  rw [hcard_eq, Nat.cast_add, add_div]
  exact add_le_add hlo_div hhi_div

/-- Natural density-1 closure of Erdős Problem #236: for every `ε > 0`, the proportion of
    integers `n ∈ [1, N]` with `f n < ε * log n` tends to `1`. -/
theorem erdos_236_density_one (ε : ℝ) (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => (f n : ℝ) < ε * Real.log (n : ℝ))).card : ℝ) /
          (N : ℝ))
      atTop (nhds 1) := by
  have hsub :
      Tendsto
        (fun N : ℕ =>
          1 - (((Finset.Icc 1 N).filter (fun n : ℕ => ε * Real.log (n : ℝ) ≤ (f n : ℝ))).card : ℝ) /
            (N : ℝ))
        atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (erdos_236_density_zero_exceptions ε hε)
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let G := (Finset.Icc 1 N).filter (fun n : ℕ => (f n : ℝ) < ε * Real.log (n : ℝ))
  let B := (Finset.Icc 1 N).filter (fun n : ℕ => ε * Real.log (n : ℝ) ≤ (f n : ℝ))
  have hsum : G.card + B.card = N := by
    have hu : Finset.Icc 1 N = G ∪ B := by
      ext n
      simp only [G, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn
        by_cases hlt : (f n : ℝ) < ε * Real.log (n : ℝ)
        · exact Or.inl ⟨hn, hlt⟩
        · exact Or.inr ⟨hn, not_lt.mp hlt⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hd : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [G, B, Finset.mem_filter] at h1 h2
      linarith
    have hcard : (Finset.Icc 1 N).card = G.card + B.card := by
      rw [hu, Finset.card_union_of_disjoint hd]
    simpa using hcard.symm
  have hsumR : (G.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  field_simp [hN_ne]
  linarith

/-- Explicit computable density-1 set `S = {n | f n ^ 2 ≤ Nat.log2 n}` on which `f n = o(log n)`
    holds uniformly. -/
def densityOneSet : Set ℕ := {n : ℕ | (f n) ^ 2 ≤ Nat.log2 n}

/-- Uniform `o(log n)` bound along `densityOneSet`. -/
theorem densityOneSet_isLittleO (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n ∈ densityOneSet → (f n : ℝ) ≤ ε * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, max 1 (1 / (ε ^ 2 * Real.log 2)) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hlog hn2 hmem
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlog)
  have hlog_ge : 1 / (ε ^ 2 * Real.log 2) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) hlog
  have hpow_le : 2 ^ Nat.log2 n ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlog2_le : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpowR : ((2 : ℝ) ^ Nat.log2 n) ≤ (n : ℝ) := by exact_mod_cast hpow_le
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  have hf_sq : (f n : ℝ) ^ 2 ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hmem
  have hf_sq_log : (f n : ℝ) ^ 2 ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    exact le_trans (mul_le_mul_of_nonneg_right hf_sq (le_of_lt hlog2_pos)) hlog2_le
  have hcomp : Real.log (n : ℝ) / Real.log 2 ≤ (ε * Real.log (n : ℝ)) ^ 2 := by
    have h1 : 1 ≤ ε ^ 2 * Real.log 2 * Real.log (n : ℝ) := by
      have hpos : 0 < ε ^ 2 * Real.log 2 := by positivity
      rw [div_le_iff₀ hpos, mul_comm] at hlog_ge
      exact hlog_ge
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have hsq_le : (f n : ℝ) ^ 2 ≤ (ε * Real.log (n : ℝ)) ^ 2 := le_trans hf_sq_log hcomp
  have hrhs_nn : 0 ≤ ε * Real.log (n : ℝ) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (f n)]

/-- `densityOneSet` has natural density `1`. -/
theorem densityOneSet_density_one :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => (f n) ^ 2 ≤ Nat.log2 n)).card : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbad_zero :
      Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n => ¬ (f n) ^ 2 ≤ Nat.log2 n)).card : ℝ) / (N : ℝ))
        atTop (nhds 0) := by
    have hdenom_top :
        Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ) / (2 * Real.log 2))) atTop atTop := by
      refine tendsto_real_sqrt_atTop.comp ?_
      have h1 := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have h2 : (0 : ℝ) < (2 * Real.log 2)⁻¹ := by positivity
      simpa [div_eq_mul_inv, mul_comm] using h1.const_mul_atTop h2
    have hbound :
        Tendsto
          (fun N : ℕ =>
            (Nat.sqrt N : ℝ) / (N : ℝ) +
              30 / Real.sqrt (Real.log (N : ℝ) / (2 * Real.log 2)))
          atTop (nhds 0) := by
      simpa using tendsto_sqrt_div_self.add (tendsto_const_nhds.div_atTop hdenom_top)
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hbound
    have hev_sqrt : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.sqrt (Real.log (N : ℝ) / (2 * Real.log 2)) :=
      hdenom_top.eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [hev_sqrt, Filter.eventually_ge_atTop 4] with N hsq2 hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let K := Nat.sqrt N
    let Bad := (Finset.Icc 1 N).filter (fun n => ¬ (f n) ^ 2 ≤ Nat.log2 n)
    let BadLo := Bad.filter (fun n => n ≤ K)
    let BadHi := Bad.filter (fun n => K < n)
    have hcard_eq : Bad.card = BadLo.card + BadHi.card := by
      have hu : Bad = BadLo ∪ BadHi := by
        ext n
        simp only [BadLo, BadHi, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hn
          by_cases hle : n ≤ K
          · exact Or.inl ⟨hn, hle⟩
          · exact Or.inr ⟨hn, not_le.mp hle⟩
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
      have hd : Disjoint BadLo BadHi := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [BadLo, BadHi, Finset.mem_filter] at h1 h2
        omega
      rw [hu, Finset.card_union_of_disjoint hd]
    have hlo : BadLo.card ≤ K := by
      have hsub : BadLo ⊆ Finset.Icc 1 K := by
        intro n hn
        simp only [BadLo, Bad, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1.1.1, hn.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    set R := Real.sqrt (Real.log (N : ℝ) / (2 * Real.log 2))
    have hR_pos : 0 < R := by linarith
    have hhi_sum : (BadHi.card : ℝ) * (R / 2) ≤ 15 * (N : ℝ) := by
      calc (BadHi.card : ℝ) * (R / 2)
          = ∑ _n ∈ BadHi, (R / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ BadHi, (f n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [BadHi, Bad, Finset.mem_filter, Finset.mem_Icc, not_le] at hn
            have hgt : N < n * n := by
              have h1 : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul hn.2 hn.2)
            have hgtR : (N : ℝ) < (n : ℝ) ^ 2 := by
              have : (N : ℝ) < (n : ℝ) * (n : ℝ) := by exact_mod_cast hgt
              simpa [sq] using this
            have hlog_lt : Real.log (N : ℝ) < 2 * Real.log (n : ℝ) := by
              have h := Real.log_lt_log hN_pos hgtR
              rw [Real.log_pow] at h
              simpa using h
            have hn_lt_pow : n < 2 ^ (Nat.log2 n + 1) := by
              rw [Nat.log2_eq_log_two]
              exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
            have hlog_n_le : Real.log (n : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by exact_mod_cast hn_lt_pow
              have h := Real.log_le_log hn_pos (le_of_lt hltR)
              rwa [Real.log_pow] at h
            have hsq_ge : Real.log (N : ℝ) / (2 * Real.log 2) ≤ ((f n : ℝ) + 1) ^ 2 := by
              have h1 : Real.log (N : ℝ) / (2 * Real.log 2) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
                rw [div_le_iff₀ (by positivity)]
                linarith
              have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ (f n : ℝ) ^ 2 := by
                exact_mod_cast hn.1.2
              have hnn : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hR_le : R ≤ (f n : ℝ) + 1 := by
              have hnn : 0 ≤ (f n : ℝ) + 1 := by positivity
              calc R = Real.sqrt (Real.log (N : ℝ) / (2 * Real.log 2)) := rfl
                _ ≤ Real.sqrt (((f n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq_ge
                _ = (f n : ℝ) + 1 := Real.sqrt_sq hnn
            linarith
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (f n : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        _ ≤ 15 * (N : ℝ) := by exact_mod_cast sum_f_le_fifteen_mul N
    have hhi_div : (BadHi.card : ℝ) / (N : ℝ) ≤ 30 / R := by
      rw [div_le_div_iff₀ hN_pos hR_pos]
      linarith
    have hlo_div : (BadLo.card : ℝ) / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt hN_pos)
    rw [hcard_eq, Nat.cast_add, add_div]
    exact add_le_add hlo_div hhi_div
  have hsub :
      Tendsto
        (fun N : ℕ =>
          1 - (((Finset.Icc 1 N).filter (fun n => ¬ (f n) ^ 2 ≤ Nat.log2 n)).card : ℝ) /
            (N : ℝ))
        atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hbad_zero
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let G := (Finset.Icc 1 N).filter (fun n => (f n) ^ 2 ≤ Nat.log2 n)
  let B := (Finset.Icc 1 N).filter (fun n => ¬ (f n) ^ 2 ≤ Nat.log2 n)
  have hsum : G.card + B.card = N := by
    have hu : Finset.Icc 1 N = G ∪ B := by
      ext n
      simp only [G, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn
        by_cases hle : (f n) ^ 2 ≤ Nat.log2 n
        · exact Or.inl ⟨hn, hle⟩
        · exact Or.inr ⟨hn, hle⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hd : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [G, B, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hcard : (Finset.Icc 1 N).card = G.card + B.card := by
      rw [hu, Finset.card_union_of_disjoint hd]
    simpa using hcard.symm
  have hsumR : (G.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  field_simp [hN_ne]
  linarith

end Erdos236
