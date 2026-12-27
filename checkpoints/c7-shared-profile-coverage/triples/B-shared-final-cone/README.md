# TripleB exact shared final cone (candidate; no official verdict)

Immutable input: accepted parent split at 74eeb4a85b90e2f3b5fcb535b7c0a8fca66d4b9d. Archived p.cnf SHA256 600ff44abec9fa0b27320eb6d3d451a9183e4ba328c85cf85d9c78fa68d2226c; p.lrat SHA256 0aec59cd74bdb9d2c73d27b1ebeac032bbe77368db7f232ed8c6af76bfc3aabe. The raw archives remain private, no raw LRAT published.

The archived final row 349271 is the empty clause, with three exact hints: 349261 [35], 349258 [99], 33891 [-35,-99]. The first two closures share effectively the entire exact historical proof and must NOT be replayed twice; H2 states their conjunction, H3 the short negative clause. H1 is the same model existence statement and body as the previous exact TripleB candidate retargeted to the new genuine reduction. H3 follows the five learned additions and nine CNF clauses on the archived cone; direct candidate source is only 1.9 KB. No claim of acceptance until the unchanged OMA guard and permitted-axiom audits pass.

H2 remains the one large shared goal: exact reachable additions for 349261/349258 are respectively 262566/262561, ordered hints 8248226/8248208, each uses 4355 CNF roots. Direct source packing must exploit shared dependencies, and parent theorem-only helper reuse, not duplicate these large cones. Contiguous cuts of 85k hints have median 3669 learned input clauses (28142 literals): they do not fit the 2000-character H limit. No new SAT/path searches. The previously staged four-premise variant is superseded by this three-premise shared variant, not to be dispatched together.

Source SHA256:
- reduction 8db3c22a7ad48a235898c67541cc30cef6e9ea1596b9e665ac6ac6ee978692f1
- H1 model bc0b8425cadcac31be4e63df554f2040ba73688fe51b147e0373cc810708eb76
- H3 terminal ba2093d8a7b82173471840ea8856eabe2da056e31a8db90c0e4af78df545d1c4


The exact H3 statement and short proof passed local stock Lean4.33.1 (only propext, Quot.sound), with supplied exact fixture and receipt; no OMA verdict. The theorem-only replay helper source also passed stock Lean4.33.1 with only the three permitted axioms; those five theorems are now embedded directly in the genuine three-premise root reduction for transitive descendants. No extra definitions and no alias hypotheses.

The three theorem-only generic model root degree/literal helpers (`q7_root_upper`, `q7_root_lower`, `q7_literal_word`) were also stock-Lean verified with permitted axioms and incorporated into the root source to share the same CNF-link basis among descendants.
