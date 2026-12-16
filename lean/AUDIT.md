# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DenseOrbit.lem2_1_expansion` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem2_1_segre_sum` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem3_1_growth_contradiction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem3_1_residue_class` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem3_1_surjection_injective` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem3_1_transitive_fiber_no_fixed_point` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem4_1_count` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem4_2` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem4_2_schur` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem4_2_simple_root_lift` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem5_1_interpolated_zeros` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem5_1_restricted_series` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem6_1_constant_field` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.lem6_1_jordan_count` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.sec2_bigO_of_growthRate_lt` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.sec2_dynamical_degree_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.sec7_crt_class` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `DenseOrbit.sec7_image_transitive` | 28 | None |
| `DenseOrbit.sec7_stabilizer_transitive` | 29 | `propext` |
