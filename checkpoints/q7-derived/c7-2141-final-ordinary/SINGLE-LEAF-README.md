# Exact one-leaf format adapter (candidate-only)
This is not a new proof search or official acceptance. The source adapter is an
extension of Juanito's immutable accepted compact214 emitter at
`1465b76a13fe1823b76d1cac44d24b278889b88c`,
`checkpoints/juanito-c5-c7/c7/compact214/legacy_converter_v0/`.
Copy the exact pinned three scripts into a local dependency directory. The
adapter verifies all dependency SHA-256s, source and ordered ancestor SHA-256s,
then uses the existing exact root-proof extraction and live resolution replay,
with fail-closed 15-bit token cap and packed word/token roundtrip. No synthetic
leaf or premise is created. An emitted terminal retains the same parent
import and target theorem. The output uses the full qualified namespace end
from the already accepted compact emitter, because the pinned lint requires
literal `theorem OMA.solution`. Original `end Reuse27` can leave the theorem
in a non-root namespace (actual rejection verdict preserved separately).
Namespace-only fallback is reverse-byte-checked and changes no proof term.
Run locally:
```
python emit-single-leaf.py --deps DIR --pkg ORIGINAL_STAGE --catalog PINNED_CATALOG --out NEW_DIR vseven_deliveryXXX
```
The catalog has `cases` mapping key to target,file,sha256,inputs[],subgoals and
`pins` mapping each input/source path to sha256 and size. Include the immediate
parent key's original file in cases. Reject any ancestry mismatch.
Never duplicate an accepted/live target. Static lint is not a kernel receipt;
the unchanged pinned checker must accept each candidate before counting.
