import Lean.Elab.ParseImportsFast
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let file := (← stdin.getLine).trimAscii.toString
    if file.isEmpty then break
    let header ← Lean.parseImports' (← IO.FS.readFile file) file
    stdout.putStrLn (String.intercalate " " (header.imports.toList.map fun x => x.module.toString))
    stdout.flush
