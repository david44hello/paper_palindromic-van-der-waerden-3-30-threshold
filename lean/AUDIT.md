# Kernel axiom audit

Lean reported dependencies for 6 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PalindromicVDW.Paper.lemma_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.proposition_2_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.section_1_thresholds_exist` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.section_3_case_partition_sound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.section_3_cnf_equivalence` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.theorem_1_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
