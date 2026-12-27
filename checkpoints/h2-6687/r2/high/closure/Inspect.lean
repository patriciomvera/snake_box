import Lean
open Lean

def main (args : List String) : IO Unit := do
  for f in args do
    let m : System.FilePath := f ++ ".olean"
    let parts ← readModuleDataParts #[m, OLeanLevel.server.adjustFileName m, OLeanLevel.private.adjustFileName m]
    let some (p, _) := parts.back? | throw (IO.userError s!"no private data for {m}")
    let mut n := 0
    for c in p.constants do
      match c with
      | .axiomInfo a => throw (IO.userError s!"unproved constant {a.name}")
      | .thmInfo t =>
        IO.println s!"{m} proof body {t.name} {t.value.getUsedConstants}"
        n := n + 1
      | _ => pure ()
    if n = 0 then throw (IO.userError s!"no proof bodies for {m}")
