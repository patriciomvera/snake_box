# Architectural Assessment: Applying Kai's indexed-bank-v1 (878e2a83) to F61 and ZH5

- **Reference commit inspected:** `878e2a83386aaef05f7a190012833b3af78a88cc`
  - Path: `checkpoints/q7-derived/U20a25-new-certified-roots-cnf-v1/indexed-bank-v1/`
  - Structure: 281 static-lint-valid sources (`<= 524,288 B`, `H <= 2,000` chars, zero sibling imports).

## 1. Key mechanism in `indexed-bank-v1`
1. **Theorem-only indexed clause bank (`RootBank` / `MidBank`):**
   - Each reduction embeds a `theorem u25BankK : ∃ b : Nat → Nat, b = (fun j : Nat => ...) := ⟨_, rfl⟩` using 64-row packed delta/prefix hex pages indexed by binary-search `if page < ...`.
   - Because it is a `theorem` (not a `def`), it passes `26b4f6bc` lint without helper `def` violations.
2. **Short `H1` / `H2` via `Classical.choose`:**
   - `H1` (root) extracts a model `∃ f : Nat → Bool, ∀ i < N, Sat f ((Classical.choose ...u25Bank0) i)` **once** from the physical snake hypotheses.
   - `H2` (root) and intermediate `MidBank` nodes assume `∀ i < N, Sat f ((Classical.choose ...Bank) i)` (~300 chars, well under the 2,000-char limit) and transition from one frontier bank to the next without re-evaluating physical geometry or re-proving the root table.
3. **Opaque chunked replay (`Q7RupNew.run_good` + paged output equality `outPg*`):**
   - Each leaf replays <= 16,000 ordered RUP hints in ~20 opaque blocks (`p1..p21`, `ok1..ok21`), and proves output bank membership by 64-row page theorems (`outPg*`).

## 2. Concrete application to F61 (1,591 leaves) and ZH5 (2,306 leaves)
- **Current bottleneck in `f61_coll_test1` (`emit_f61_collective.py`):**
  - `f61_coll_test1` took **707.29 s** (681.66 s Lean, 11,286.2 MiB RSS) for 23,584 steps across a collapsed subtree, re-elaborating the full physical-to-CNF `link` (`Physical → Claims s0`) and all ~2,800 physical root clauses **inside every collapsed leaf**.
- **How `indexed-bank-v1` eliminates redundant work without repeating already-accepted nodes:**
  - **Already-accepted nodes preserved untouched:** `root_R1`, `F61.R1`, `ZH5.R1`, and `F61.R1.H1.R1..H4.R1`.
  - **Place `f61RootBank` / `zh5RootBank` at the next unverified frontier:**
    - For `F61`: on each of the 16 depth-3 nodes (`F61.R1.H{1..4}.R1.H{1..4}`), or via a single 2-way split `RootBank` reduction on each of the 4 depth-2 children's leaves:
      - `H1` proves **once per subtree** that any valid physical snake satisfying the depth-2 `seen` assumptions yields `∃ f : Nat → Bool, ∀ i < N_root, Sat f ((Classical.choose ...f61RootBank) i)` plus the 4 `seen` literals as `f` evaluations.
      - `H2` is pure Boolean CNF refutation from `f61RootBank` + branching `f` assumptions — **zero `Wedge`/`Physical`/`CertFive` elaboration in all 1,591 (F61) / 2,306 (ZH5) leaf proofs!**
    - For `ZH5`: since only `ZH5.R1` is accepted so far, place `zh5RootBank` directly in the **4 depth-2 reductions** `ZH5.R1.H{1..4}.R1` so all 2,306 leaves run purely on `Classical.choose zh5RootBank` + `ReplayFast` (Store4).
- **Expected speedup & size:**
  - Eliminates ~2,160 lines of `Wedge`/`CertFive`/`Physical` preamble and `link` elaboration from every leaf (~100 KB saved per leaf, ~60–120 s saved per leaf).
  - Keeps every leaf strictly `<= 500,000 B`, every `H <= 2,000` chars, and peak RSS well under 12 GiB.
  - Combined with Store4 (`ReplayFast`) opaque chunks (~8,000–12,000 steps per leaf instead of 23,584), leaf Lean time drops from ~11 min to ~2–3 min.
