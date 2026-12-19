# Coexistence check for the 001247 proof

The crossing-4 proof used three module names also needed by other imports.
The crossing-3 bank uses Part014. The higher bank uses Roots and Link.
The overlay renames the crossing-4 copies and updates their direct importers.
The same two certificate fragments are checked. All other fragments come
from the existing compiled bank.

Run `bash restore.sh /absolute/orbit /absolute/overlay` here with the
extracted 001247 proof and its foundation in objects. To test the joint
imports set BANKS to the absolute colon-separated paths for AfterTwoThree,
its dependencies, and the higher TripleA Link and its dependencies. Run

```bash
LEAN_PATH="/absolute/overlay:$BANKS:/absolute/orbit:/absolute/orbit/objects" lean -j1 -s65536 CollisionAudit.lean
```

Verify.lean checks that only the renamed modules occur in the standalone
import. CollisionAudit.lean requires both sets of names in the same Lean
environment. See audits/collision.log. This checks a dependency boundary
and leaves the full four-through-seven assembly open.
