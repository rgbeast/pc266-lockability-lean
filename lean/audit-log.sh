#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Eq 'sorryAx|error:|warning:' "$1"; then exit 1; fi
if grep -Eq '(^|[[:space:]])(sorry|admit|axiom|native_decide)([[:space:]]|$)' Lockability.lean Instrument.lean Limits.lean Preparation.lean Optimality.lean Stopping.lean Closure.lean Prefixes.lean Sharpness.lean Branching.lean; then exit 1; fi
for name in circuit_gap tree_converse Instrument.instrument_gap Instrument.purification_exists Instrument.secrecy Instrument.compile Instrument.secure_gap Instrument.decoder_pass Instrument.distance_iff Instrument.repeated_run Instrument.actual_matrix Instrument.flagged_exact Instrument.flagged_achievable Instrument.operational_fraction Instrument.operational_gap Instrument.canonical_spectrum Instrument.secret_distance Instrument.includes_unbounded Instrument.general_gap Instrument.general_fraction Instrument.density_key Instrument.prepare_exact Instrument.distribution Instrument.sample_factor Instrument.normalized_locals Instrument.bell_to_secret Instrument.bell_one_shot Instrument.key_one_shot Instrument.flag_capacity Instrument.optimal_fraction Instrument.optimal_gap Instrument.Stopping.key_bound Instrument.Stopping.bell_bound Instrument.Stopping.finite_flag Instrument.Stopping.finite_residual Instrument.Stopping.stopping_fraction Instrument.Stopping.stopping_gap Instrument.Stopping.array_traces Instrument.Stopping.stopping_bounds Instrument.Closure.before_iff Instrument.Closure.after_iff Instrument.Closure.choi_sequence Instrument.Closure.no_simulator Instrument.Closure.closed_gap Instrument.Prefix.no_escape Instrument.Prefix.from_coherent Instrument.Prefix.extract Instrument.Prefix.reduction Instrument.Prefix.fraction Instrument.Prefix.gap Instrument.Sequential.instrument_test Instrument.Sequential.sequential_test Instrument.Sequential.coupling_test Instrument.Readout.actual_bound Instrument.Readout.limit_test Instrument.Readout.limit_of_as Instrument.Readout.path_fraction Instrument.Readout.path_gap Instrument.Effects.operator_series Instrument.Effects.operator_inclusion Instrument.Effects.path_inclusion Instrument.Effects.restored Instrument.Effects.unchanged Instrument.Cylinder.overlap Instrument.Cylinder.strong Instrument.Cylinder.resolved_limit Instrument.Cylinder.resolved_series Instrument.Cylinder.general Instrument.Cylinder.fresh_distance Instrument.Sharpness.balance Instrument.Sharpness.faithful_cross Instrument.Sharpness.robust Instrument.Sharpness.y_obstruction Instrument.Sharpness.r_obstruction Instrument.Sharpness.weighted Instrument.Transport.arbitrary_branch Instrument.Transport.success_mass Instrument.Transport.intrinsic Instrument.Transport.branch_example Instrument.Prediction.variable_metric Instrument.Prediction.certificate Instrument.VariableMetric.limit Instrument.VariableMetric.finite_error Instrument.VariableMetric.general Instrument.message_inclusion Instrument.message_test Instrument.message_converse Instrument.kraus_compile Instrument.kraus_converse Instrument.reduced_finish Instrument.cp_instrument Instrument.cp_compile Instrument.cp_density Instrument.cp_success Instrument.cp_inclusion Instrument.cp_converse Instrument.cp_bound Instrument.cp_fraction Instrument.cp_gap Instrument.cp_order Instrument.exchange_cp Instrument.flag_transfer Instrument.flag_cp_lower Instrument.flag_cp_capacity Instrument.cp_lockability Instrument.cp_loss Instrument.cp_unbounded_loss Instrument.flagSim_iff Instrument.flagSim_eq Instrument.residualSim_iff Instrument.residualSim_eq; do
  grep -Fq "'Lockability.$name'" "$1"
done
for src in Lockability Instrument Limits Preparation Optimality Stopping Closure Sharpness Prefixes Branching; do
  prefix=Lockability
  if [[ $src != Lockability ]]; then prefix=Lockability.Instrument; fi
  if [[ $src == Stopping ]]; then prefix=Lockability.Instrument.Stopping; fi
  if [[ $src == Closure ]]; then prefix=Lockability.Instrument.Closure; fi
  while read -r name; do
    line=$(grep -F "'$prefix.$name' " "$1") || { echo "Missing $prefix.$name" >&2; exit 1; }
    case "$line" in
      "'$prefix.$name' does not depend on any axioms") ;;
      "'$prefix.$name' depends on axioms: ["*"]")
        axioms=${line#*[}
        axioms=${axioms%]}
        [[ "$axioms" =~ ^(propext|Classical\.choice|Quot\.sound)(,\ (propext|Classical\.choice|Quot\.sound))*$ ]] ||
          { echo "Unexpected axioms for $name" >&2; exit 1; } ;;
      *) echo "Unexpected dependency report for $name" >&2; exit 1 ;;
    esac
  done < <(awk '
    /^namespace / && FILENAME == "Limits.lean" && $2 != "Lockability.Instrument" {nested=$2 "."}
    /^end / {nested=""}
    /^namespace / && (FILENAME == "Prefixes.lean" || FILENAME == "Sharpness.lean") {ns=$2 "."; sub(/^Lockability[.]Instrument[.]/,"",ns)}
    /^theorem / {print ns nested $2}
  ' "$src.lean")
done
