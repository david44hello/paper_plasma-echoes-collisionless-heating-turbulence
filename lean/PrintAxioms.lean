-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes

#check @PlasmaEchoes.Plasma.channel_add_channel
#print axioms PlasmaEchoes.Plasma.channel_add_channel
#check @PlasmaEchoes.Plasma.flux_eq_channel_sub
#print axioms PlasmaEchoes.Plasma.flux_eq_channel_sub
#check @PlasmaEchoes.Plasma.Stationary.tail_balance
#print axioms PlasmaEchoes.Plasma.Stationary.tail_balance
#check @PlasmaEchoes.Plasma.Stationary.tail_balance_reflection
#print axioms PlasmaEchoes.Plasma.Stationary.tail_balance_reflection
#check @PlasmaEchoes.Plasma.Stationary.anomalous_dissipation
#print axioms PlasmaEchoes.Plasma.Stationary.anomalous_dissipation
#check @PlasmaEchoes.Plasma.Stationary.onsager_criterion
#print axioms PlasmaEchoes.Plasma.Stationary.onsager_criterion
#check @PlasmaEchoes.Plasma.Stationary.anomaly_needs_roughness
#print axioms PlasmaEchoes.Plasma.Stationary.anomaly_needs_roughness
#check @PlasmaEchoes.Plasma.chiral_anticommutation
#print axioms PlasmaEchoes.Plasma.chiral_anticommutation
#check @PlasmaEchoes.Plasma.triad_split
#print axioms PlasmaEchoes.Plasma.triad_split
#check @PlasmaEchoes.Plasma.triad_sectors
#print axioms PlasmaEchoes.Plasma.triad_sectors
#check @PlasmaEchoes.Plasma.flute_no_conversion
#print axioms PlasmaEchoes.Plasma.flute_no_conversion
#check @PlasmaEchoes.Plasma.Stationary.flute_column
#print axioms PlasmaEchoes.Plasma.Stationary.flute_column
#check @PlasmaEchoes.Plasma.PassiveEvolution.column_evolution
#print axioms PlasmaEchoes.Plasma.PassiveEvolution.column_evolution
#check @PlasmaEchoes.Plasma.Stationary.flute_linear
#print axioms PlasmaEchoes.Plasma.Stationary.flute_linear
#check @PlasmaEchoes.Plasma.landau_unique
#print axioms PlasmaEchoes.Plasma.landau_unique
#check @PlasmaEchoes.Plasma.Stationary.flute_no_echo
#print axioms PlasmaEchoes.Plasma.Stationary.flute_no_echo
#check @PlasmaEchoes.Plasma.Stationary.collisional_fraction
#print axioms PlasmaEchoes.Plasma.Stationary.collisional_fraction
#check @PlasmaEchoes.Plasma.pullback_landau
#print axioms PlasmaEchoes.Plasma.pullback_landau
#check @PlasmaEchoes.Plasma.pullback_unitary
#print axioms PlasmaEchoes.Plasma.pullback_unitary
#check @PlasmaEchoes.Plasma.trace_conjugate
#print axioms PlasmaEchoes.Plasma.trace_conjugate
#check @PlasmaEchoes.Plasma.covariance_conjugate
#print axioms PlasmaEchoes.Plasma.covariance_conjugate
#check @PlasmaEchoes.Plasma.bandwidth_barrier
#print axioms PlasmaEchoes.Plasma.bandwidth_barrier
#check @PlasmaEchoes.Ladder.shapiroLoginov_closure
#print axioms PlasmaEchoes.Ladder.shapiroLoginov_closure
#check @PlasmaEchoes.Ladder.second_moments_unique
#print axioms PlasmaEchoes.Ladder.second_moments_unique
#check @PlasmaEchoes.Ladder.kraichnan_finite
#print axioms PlasmaEchoes.Ladder.kraichnan_finite
#check @PlasmaEchoes.Ladder.shapiroLoginov_finite
#print axioms PlasmaEchoes.Ladder.shapiroLoginov_finite
#check @PlasmaEchoes.Ladder.kraichnan_limit
#print axioms PlasmaEchoes.Ladder.kraichnan_limit
#check @PlasmaEchoes.Ladder.echo_entries
#print axioms PlasmaEchoes.Ladder.echo_entries
#check @PlasmaEchoes.Ladder.kraichnan_iff_reduced
#print axioms PlasmaEchoes.Ladder.kraichnan_iff_reduced
#check @PlasmaEchoes.Ladder.reduced_symmetric_posDef
#print axioms PlasmaEchoes.Ladder.reduced_symmetric_posDef
#check @PlasmaEchoes.kineticDensity_unique
#print axioms PlasmaEchoes.kineticDensity_unique
#check @PlasmaEchoes.Ladder.closedForm_solves
#print axioms PlasmaEchoes.Ladder.closedForm_solves
#check @PlasmaEchoes.Ladder.reflection_limit
#print axioms PlasmaEchoes.Ladder.reflection_limit
#check @PlasmaEchoes.spectrum_asymptotics
#print axioms PlasmaEchoes.spectrum_asymptotics
#check @PlasmaEchoes.Ladder.heating_law
#print axioms PlasmaEchoes.Ladder.heating_law
#check @PlasmaEchoes.Ladder.kraichnan_all_shells
#print axioms PlasmaEchoes.Ladder.kraichnan_all_shells
#check @PlasmaEchoes.Ladder.tail_contraction
#print axioms PlasmaEchoes.Ladder.tail_contraction
#check @PlasmaEchoes.Ladder.tail_envelope
#print axioms PlasmaEchoes.Ladder.tail_envelope
#check @PlasmaEchoes.suppression_ratio
#print axioms PlasmaEchoes.suppression_ratio
#check @PlasmaEchoes.suppression_strong_echo
#print axioms PlasmaEchoes.suppression_strong_echo
#check @PlasmaEchoes.suppression_window
#print axioms PlasmaEchoes.suppression_window
#check @PlasmaEchoes.Ladder.collisionalFraction_eq_one
#print axioms PlasmaEchoes.Ladder.collisionalFraction_eq_one
#check @PlasmaEchoes.Ladder.generator_sq
#print axioms PlasmaEchoes.Ladder.generator_sq
#check @PlasmaEchoes.Ladder.spectral_gap
#print axioms PlasmaEchoes.Ladder.spectral_gap
#check @PlasmaEchoes.Ladder.spectral_gap_sharp
#print axioms PlasmaEchoes.Ladder.spectral_gap_sharp
#check @PlasmaEchoes.Ladder.frozen_covariance
#print axioms PlasmaEchoes.Ladder.frozen_covariance
#check @PlasmaEchoes.Ladder.cross_eq_resolvent
#print axioms PlasmaEchoes.Ladder.cross_eq_resolvent
#check @PlasmaEchoes.Ladder.resolvent
#print axioms PlasmaEchoes.Ladder.resolvent
#check @PlasmaEchoes.Plasma.Stationary.power_balance
#print axioms PlasmaEchoes.Plasma.Stationary.power_balance
#check @PlasmaEchoes.Plasma.Stationary.partition_identity
#print axioms PlasmaEchoes.Plasma.Stationary.partition_identity
#check @PlasmaEchoes.Plasma.Stationary.partition_limit_of_bounded
#print axioms PlasmaEchoes.Plasma.Stationary.partition_limit_of_bounded
#check @PlasmaEchoes.Plasma.Stationary.partition_limit
#print axioms PlasmaEchoes.Plasma.Stationary.partition_limit
#check @PlasmaEchoes.Plasma.Stationary.shell_balance
#print axioms PlasmaEchoes.Plasma.Stationary.shell_balance
#check @PlasmaEchoes.Plasma.Stationary.mode_covariance
#print axioms PlasmaEchoes.Plasma.Stationary.mode_covariance
#check @PlasmaEchoes.Plasma.example_tail
#print axioms PlasmaEchoes.Plasma.example_tail
#check @PlasmaEchoes.Plasma.example_onsager
#print axioms PlasmaEchoes.Plasma.example_onsager
#check @PlasmaEchoes.Plasma.example_partition
#print axioms PlasmaEchoes.Plasma.example_partition
