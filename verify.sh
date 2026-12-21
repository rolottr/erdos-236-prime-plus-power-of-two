#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 -O scripts/lean_gate.py \
  --root . \
  --module Erdos236.Main \
  --module Erdos236.Witnesses \
  --theorem Erdos236.card_primesLE_eq_primeCounting \
  --theorem Erdos236.sum_f_le_log2_mul_primeCounting \
  --theorem Erdos236.chebyshev_primeCounting_le \
  --theorem Erdos236.log2_add_one_mul_primeCounting_le \
  --theorem Erdos236.sum_f_le_fifteen_mul \
  --theorem Erdos236.markov_f_ge_le \
  --theorem Erdos236.erdos_236_density_zero_exceptions \
  --theorem Erdos236.erdos_236_density_one \
  --theorem Erdos236.densityOneSet_isLittleO \
  --theorem Erdos236.densityOneSet_density_one \
  --theorem Erdos236.list_range_filter_length_eq_finset_card \
  --theorem Erdos236.f_eq_card_filter \
  --theorem Erdos236.two_pow_lt_of_prime_sub \
  --theorem Erdos236.lt_log2_add_one_of_prime_sub \
  --theorem Erdos236.f_le_log2_add_one \
  --theorem Erdos236.card_filter_eq_val_le_one \
  --theorem Erdos236.f_even_le_two \
  --theorem Erdos236.erdos_236_even \
  --theorem Erdos236.two_pow_mod_periodic \
  --theorem Erdos236.covering_mod_24 \
  --theorem Erdos236.eq_add_two_pow_of_prime_sub_mod \
  --theorem Erdos236.f_eq_zero_of_mod_erdosModulus \
  --theorem Erdos236.erdos_1950_odd_ap_zero \
  --theorem Erdos236.erdos_1950_infinitely_many_odd_zero \
  --theorem Erdos236.card_range_mul_filter_mod \
  --theorem Erdos236.card_range_succ_filter_mod \
  --theorem Erdos236.f_le_of_periodic_sieve \
  --theorem Erdos236.f_le_of_periodic_sieve_exc_one \
  --theorem Erdos236.f_le_of_periodic_sieve_exc_two \
  --theorem Erdos236.f_le_of_not_three_dvd \
  --theorem Erdos236.f_le_of_not_five_dvd \
  --theorem Erdos236.f_le_of_mod_fifteen_disjoint \
  --theorem Erdos236.f_le_of_not_three_dvd_and_mod_seven \
  --theorem Erdos236.f_le_of_mod_three_and_seventeen \
  --theorem Erdos236.f_le_of_mod_105_sieve \
  --theorem Erdos236.mod15_pow2_surviving_residues \
  --theorem Erdos236.powModAux_eq \
  --theorem Erdos236.noDivisorsAux_sound \
  --theorem Erdos236.prime_of_noDivisorsAux \
  --theorem Erdos236.prime_of_checkCert \
  --theorem Erdos236.checkFactors_sound \
  --theorem Erdos236.checkEntries_cons \
  --theorem Erdos236.f_eq_countPrimes_of_checkEntries \
  --theorem Erdos236.recordN_gt_billion \
  --theorem Erdos236.f_recordN_eq \
  --theorem Erdos236.recordF_le_f_recordN \
  --theorem Erdos236.exists_f_gt_nineteen \
  --theorem Erdos236.Witnesses.f_defeq_upstream \
  --theorem Erdos236.Witnesses.f_small_values \
  --theorem Erdos236.Witnesses.witness_even_sharp \
  --theorem Erdos236.Witnesses.witness_erdos_1950_first_odd \
  --theorem Erdos236.Witnesses.witness_modular_sieve_hypotheses \
  --theorem Erdos236.Witnesses.witness_density_one_set \
  --theorem Erdos236.Witnesses.witness_record_beats_epad

# Pinned upstream statement (google-deepmind/formal-conjectures at the commit in lakefile.toml).
# Upstream's `Erdos236.f` and this library's `Erdos236.f` share a name, so the link is checked in two
# steps: `Erdos236/UpstreamCheck.lean` states it with the library's `f` and is gated like the other
# modules (`Erdos236/UpstreamPinned.lean` only imports the upstream file); then the out-of-band audit
# compares the two definitions and the two statements in the kernel. The gate wrapper accepts exactly
# one flagged construct, the quoted numeric component of the upstream module name on the import line.
# The two modules are gated separately: the gate loads all its modules into one environment, and
# the library's and upstream's `Erdos236.f` cannot meet in one.
python3 -O scripts/gate_upstream.py -- \
  --root . \
  --module Erdos236.UpstreamCheck \
  --theorem Erdos236.UpstreamCheck.upstreamStatementOnEvens_of_upstreamStatement \
  --theorem Erdos236.UpstreamCheck.upstreamStatementOnEvens_holds \
  --theorem Erdos236.UpstreamCheck.f_recordN_eq \
  --theorem Erdos236.UpstreamCheck.f_even_le_two \
  --theorem Erdos236.UpstreamCheck.sum_f_le_fifteen_mul \
  --theorem Erdos236.UpstreamCheck.erdos_1950_odd_ap_zero

python3 -O scripts/gate_upstream.py -- \
  --root . \
  --module Erdos236.UpstreamPinned

python3 -O scripts/upstream_audit.py --self-test
python3 -O scripts/upstream_audit.py

# Planted failures and their corrected twins for the upstream link (must reject, must compile).
python3 -O scripts/bridge_check.py --self-test
python3 -O scripts/bridge_check.py

python3 -O checks/236_check.py --self-test
python3 -O checks/236_check.py

BIN="$(mktemp)"
trap 'rm -f "$BIN"' EXIT
cc -O2 -Wall -Wextra -Werror search/search_236.c -lm -o "$BIN"
"$BIN" --self-test
