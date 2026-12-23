# Kernel axiom audit

Lean reported dependencies for 57 distinct declarations in 57 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PlasmaEchoes.Ladder.closedForm_solves` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.collisionalFraction_eq_one` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.cross_eq_resolvent` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.echo_entries` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.frozen_covariance` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.generator_sq` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.heating_law` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.kraichnan_all_shells` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.kraichnan_finite` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.kraichnan_iff_reduced` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.kraichnan_limit` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.reduced_symmetric_posDef` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.reflection_limit` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.resolvent` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.second_moments_unique` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.shapiroLoginov_closure` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.shapiroLoginov_finite` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.spectral_gap` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.spectral_gap_sharp` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.tail_contraction` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Ladder.tail_envelope` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.PassiveEvolution.column_evolution` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.anomalous_dissipation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.anomaly_needs_roughness` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.collisional_fraction` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.flute_column` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.flute_linear` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.flute_no_echo` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.mode_covariance` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.onsager_criterion` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.partition_identity` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.partition_limit` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.partition_limit_of_bounded` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.power_balance` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.shell_balance` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.tail_balance` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.Stationary.tail_balance_reflection` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.bandwidth_barrier` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.channel_add_channel` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.chiral_anticommutation` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.covariance_conjugate` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.example_onsager` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.example_partition` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.example_tail` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.flute_no_conversion` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.flux_eq_channel_sub` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.landau_unique` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.pullback_landau` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.pullback_unitary` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.trace_conjugate` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.triad_sectors` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.Plasma.triad_split` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.kineticDensity_unique` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.spectrum_asymptotics` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.suppression_ratio` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.suppression_strong_echo` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEchoes.suppression_window` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
