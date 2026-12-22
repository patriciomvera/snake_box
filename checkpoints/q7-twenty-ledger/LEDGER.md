# Q7 · twenty public obligations

Checkpoint `30c05d263aeac19423177c0c8b37696f1847a625` · Linux Lean 4.33.1 · proposed ancestors from [PR 335136](https://github.com/lefttosolve2/open-math-agents/pull/335136) at `26b4f6bc54ca49aa93a9f51111849daac01d9519`.

The seven reductions checked by GitHub Actions supply exactly the twenty definitions below. Each expression was matched byte for byte to the recorded hypothesis and to its parent source, with leading and trailing whitespace removed. The names refer to the staged lineage. Recheck every parent on main before filing.

| Check | Complete proofs | Reductions with subgoals | Pending |
|---|---:|---:|---:|
| Official checker on staged ancestry | 3 | 17 | 0 |
| Local guard and official syntax checks | 3 | 17 | 0 |

See [the verdicts by file](ACTIONS.md) for the source commit, runner job, checker time and axiom report. These are checks on staged ancestors. They confer no merged or submitted status.

Each row of counts partitions the same twenty leaves. Private bank applications and the two descendants below C7 are excluded from both counts. A reduction proves an implication and still requires its listed subgoals. Local guards use a smaller dependency scope than the full official client.

| Leaf | Subject | Public candidate | Subgoals | Official checker |
|---|---|---|---:|---|
| [C2.H1](#c2h1) | Induced Q6 path cap | Reduction | 4 | accepted |
| [C2.H2](#c2h2) | Middle run 23 or 24 | Reduction | 4 | accepted |
| [C2.H3](#c2h3) | Middle run 25 or 26 | Reduction | 2 | accepted |
| [C3.H1](#c3h1) | Larger total 24 | Reduction | 4 | accepted |
| [C3.H2](#c3h2) | Larger total 25 | Reduction | 4 | accepted |
| [C3.H3](#c3h3) | Larger total 26 | Reduction | 3 | accepted |
| [C4.H1](#c4h1) | Three ordered tuples | Proof | 0 | accepted |
| [C4.H2](#c4h2) | Complement of the three tuples | Reduction | 2 | accepted |
| [PAIR.H1](#pairh1) | Longer run 14–17 | Reduction | 2 | accepted |
| [PAIR.H2](#pairh2) | Longer run 18–21 | Reduction | 2 | accepted |
| [PAIR.H3](#pairh3) | Longer run 22–24 | Reduction | 2 | accepted |
| [PAIR.H4](#pairh4) | Longer run 25–27 | Reduction | 2 | accepted |
| [C5.H1](#c5h1) | Triangle | Reduction | 2 | accepted |
| [C5.H2](#c5h2) | Triangle-free fork | Reduction | 2 | accepted |
| [C5.H3](#c5h3) | Neither triangle nor fork | Proof | 0 | accepted |
| [C6.H1](#c6h1) | Triangle | Reduction | 2 | accepted |
| [C6.H2](#c6h2) | Triangle-free fork | Reduction | 2 | accepted |
| [C6.H3](#c6h3) | Neither triangle nor fork | Proof | 0 | accepted |
| [C7.H1](#c7h1) | One nine on axis 1 | Reduction | 2 | accepted |
| [C7.H2](#c7h2) | Two eights on axes 1 and 2 | Reduction | 2 | accepted |

## C4 priority and C7 descendants

The standalone C4 proof uses the ordered tuples `[0,37,54,56]`, `[0,41,50,60]` and `[0,53,38,56]`. It covers their union. C4.H2 is the complement. Its separate reduction uses reversal, common translation and a permutation sorting all six coordinate triples. It splits on the parity of b+d after arranging b ≤ d. It actually covers the full input without using nonmembership as a premise of the proof.

Both C7 reductions split on whether a coordinate lacks a fork. The proof for the missing-fork child of each profile is a separate file. Both all-forks children still need standalone public proofs.

- `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1` · [local check](evidence/c7_nine_no_fork/guard.json) · official accepted
- `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H1` · [local check](evidence/c7_eights_no_fork/guard.json) · official accepted

## Reuse and remaining work

The cap and four pair ranges are available through local proof banks. The old cap source would rerun 29 DFS checks at elaboration. The new cap reduction cuts at 27 edges, translates to zero and chooses a least-used coordinate. It retains endpoint parity and splits the minimum into at most one, two, three and four. The pair banks also exceed the standard single-file size limit. The four pair reductions normalize both components by the same isometry. The first four flips are 0,1,2,0 or 0,1,2,3. Neither route is scheduled for search. The C7 bank verifies both full profiles locally with private dependencies. These checks confer no public credit.

The C2 middle-run reductions and C3 maximum reductions share the normalized intermediate 26-edge exclusion in four places. Identical texts have separate public IDs. C3.H2 uses the impossibility of endpoint extensions, and C3.H1 handles two-step extensions. No new searches ran.

Triangles in C5 and C6 normalize to [0,40,48]. Triangle-free forks normalize to [0,12,48]. The two hypotheses separate fourth ports matching earlier groups from all other normalized forms. No exclusion is inferred from this classification.

All 20 targets have local evidence. The three standalone proofs are listed above. The other 17 have separate local applications of prior compiled interfaces. The C2 and C3 projected applications use an earlier private bound and supply no independent route to a public proof. No private modules are included in this source kit.

See [the Lean equality checks](Statements.lean) for all 20 exact types, and [the proposed next-level statements](subgoals.json). The equality checks used the exact definitions extracted from the staged sources with Lean imports.

Use [the runner instructions](../q7-twenty/README.md) and [machine-readable ledger](ledger.json) for filenames, source hashes, Lean constants and parent job IDs. Each parent job link below records the reduction that created the leaf.

## Exact public propositions

### C2.H1

Induced Q6 path cap

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.lean#L10) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean) · [guard](evidence/c2_cap/guard.log) · [lint and any residual statements](evidence/c2_cap/lint.json) · [official verdict](evidence/c2_cap/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (n : Nat) (x : Fin (n+1) → Fin 6 → Bool), ord n x → n ≤ 26
```

### C2.H2

Middle run 23 or 24

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.lean#L18) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.lean) · [guard](evidence/c2_middle23/guard.log) · [lint and any residual statements](evidence/c2_middle23/lint.json) · [official verdict](evidence/c2_middle23/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → 23 ≤ b ∧ b ≤ 24 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))
```

### C2.H3

Middle run 25 or 26

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.lean#L32) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.lean) · [guard](evidence/c2_middle25/guard.log) · [lint and any residual statements](evidence/c2_middle25/lint.json) · [official verdict](evidence/c2_middle25/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → 25 ≤ b ∧ b ≤ 26 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))
```

### C3.H1

Larger total 24

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean#L10) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.lean) · [guard](evidence/c3_max24/guard.log) · [lint and any residual statements](evidence/c3_max24/lint.json) · [official verdict](evidence/c3_max24/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 24 → False
```

### C3.H2

Larger total 25

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean#L21) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean) · [guard](evidence/c3_max25/guard.log) · [lint and any residual statements](evidence/c3_max25/lint.json) · [official verdict](evidence/c3_max25/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 25 → False
```

### C3.H3

Larger total 26

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean#L32) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.lean) · [guard](evidence/c3_max26/guard.log) · [lint and any residual statements](evidence/c3_max26/lint.json) · [official verdict](evidence/c3_max26/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 26 → False
```

### C4.H1

Three ordered tuples

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean#L10) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H1.lean) · [guard](evidence/c4_three/guard.json) · [lint and any residual statements](evidence/c4_three/lint.json) · [official verdict](evidence/c4_three/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let col := fun i => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
    [col ⟨a,by omega⟩,col ⟨a+1+b+1,by omega⟩,col ⟨a+1+b+1+c,by omega⟩,
      col ⟨a+1+b+1+c+1+d+1,by omega⟩] ∈ [[0,37,54,56],[0,41,50,60],[0,53,38,56]] → False
```

### C4.H2

Complement of the three tuples

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean#L24) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean) · [guard](evidence/c4_rest/guard.log) · [lint and any residual statements](evidence/c4_rest/lint.json) · [official verdict](evidence/c4_rest/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let col := fun i => (BitVec.ofBoolListLE (List.ofFn (q i))).toNat
    [col ⟨a,by omega⟩,col ⟨a+1+b+1,by omega⟩,col ⟨a+1+b+1+c,by omega⟩,
      col ⟨a+1+b+1+c+1+d+1,by omega⟩] ∉ [[0,37,54,56],[0,41,50,60],[0,53,38,56]] → False
```

### PAIR.H1

Longer run 14–17

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.lean#L9) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51068900379/job/157684069160)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1.R1.lean) · [guard](evidence/pair1/guard.log) · [lint and any residual statements](evidence/pair1/lint.json) · [official verdict](evidence/pair1/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 14 ≤ u ∧ u ≤ 17 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
```

### PAIR.H2

Longer run 18–21

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.lean#L20) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51068900379/job/157684069160)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.R1.lean) · [guard](evidence/pair2/guard.log) · [lint and any residual statements](evidence/pair2/lint.json) · [official verdict](evidence/pair2/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 18 ≤ u ∧ u ≤ 21 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
```

### PAIR.H3

Longer run 22–24

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.lean#L31) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51068900379/job/157684069160)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.lean) · [guard](evidence/pair3/guard.log) · [lint and any residual statements](evidence/pair3/lint.json) · [official verdict](evidence/pair3/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 22 ≤ u ∧ u ≤ 24 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
```

### PAIR.H4

Longer run 25–27

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H4`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.lean#L42) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51068900379/job/157684069160)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4.R1.lean) · [guard](evidence/pair4/guard.log) · [lint and any residual statements](evidence/pair4/lint.json) · [official verdict](evidence/pair4/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
```

### C5.H1

Triangle

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean#L10) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean) · [guard](evidence/c5_triangle/guard.log) · [lint and any residual statements](evidence/c5_triangle/lint.json) · [official verdict](evidence/c5_triangle/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  triangle → False
```

### C5.H2

Triangle-free fork

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean#L27) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean) · [guard](evidence/c5_fork/guard.log) · [lint and any residual statements](evidence/c5_fork/lint.json) · [official verdict](evidence/c5_fork/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ fork → False
```

### C5.H3

Neither triangle nor fork

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H3`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean#L44) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H3.lean) · [guard](evidence/c5_no_fork/guard.json) · [lint and any residual statements](evidence/c5_no_fork/lint.json) · [official verdict](evidence/c5_no_fork/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ ¬fork → False
```

### C6.H1

Triangle

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean#L10) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean) · [guard](evidence/c6_triangle/guard.log) · [lint and any residual statements](evidence/c6_triangle/lint.json) · [official verdict](evidence/c6_triangle/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  triangle → False
```

### C6.H2

Triangle-free fork

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean#L27) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean) · [guard](evidence/c6_fork/guard.log) · [lint and any residual statements](evidence/c6_fork/lint.json) · [official verdict](evidence/c6_fork/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ fork → False
```

### C6.H3

Neither triangle nor fork

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean#L44) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.lean) · [guard](evidence/c6_no_fork/guard.json) · [lint and any residual statements](evidence/c6_no_fork/lint.json) · [official verdict](evidence/c6_no_fork/verdict.json)

```lean
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ ¬fork → False
```

### C7.H1

One nine on axis 1

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H1`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean#L9) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean) · [guard](evidence/c7_nine/guard.json) · [lint and any residual statements](evidence/c7_nine/lint.json) · [official verdict](evidence/c7_nine/verdict.json)

```lean
¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
    (∀ a, p (Fin.last 51) a = true)
```

### C7.H2

Two eights on axes 1 and 2

Public ID `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2`

Lean target `OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2`

[Parent declaration](../q7-twenty/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean#L18) · [parent check](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410)

[Candidate](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean) · [guard](evidence/c7_eights/guard.json) · [lint and any residual statements](evidence/c7_eights/lint.json) · [official verdict](evidence/c7_eights/verdict.json)

```lean
¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
    (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true)
```
