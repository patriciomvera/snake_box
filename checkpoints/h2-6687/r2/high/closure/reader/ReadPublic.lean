import Lean

open Lean
-- Explicit application-only storage backend for large private files. No reference
-- to this program or its IO layer occurs in any theorem or its dependencies.
@[extern "q7_storage_park"]
opaque park (file : @& String) : IO Unit

def readModules (imports : Array Import) (options : Options) : IO Environment := do
  let cin ← IO.getStdin
  let cout ← IO.getStdout
  withImporting do
    let mut state : ImportState := default
    repeat
      let row := (← cin.getLine).trimAscii.toString
      if row.isEmpty then throw <| IO.userError "unexpected end of import list"
      if row == "end" then break
      let words := row.splitOn " "
      let mod := words.head!.toName
      let (_,s) ← (importModulesCore #[{module := mod}]).run state
      state := s
      if let [_,path] := words then park path
      cout.putStrLn s!"read {mod}"
      cout.flush
    let (_,s) ← (importModulesCore imports (globalLevel := .private) (isExported := true)).run state
    IO.println "begin finalizeImport"
    cout.flush
    finalizeImport s imports options (leakEnv := true) (loadExts := true) (isModule := true)

unsafe def main (args : List String) : IO Unit := do
  let [f,out] := args | throw <| IO.userError "need input.lean and output.olean"
  initSearchPath (← findSysroot)
  let text ← IO.FS.readFile f
  let ctx := Parser.mkInputContext text f
  let (header,ps,msgs) ← Parser.parseHeader ctx
  if msgs.hasErrors then throw <| IO.userError "invalid header"
  let imps := Elab.headerToImports header
  unless Elab.HeaderSyntax.isModule header do throw <| IO.userError "expected module"
  let opts := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false |>.setBool `Elab.async false
  enableInitializersExecution
  let env ← readModules imps opts
  let env := env.setMainModule (System.FilePath.mk f |>.fileStem |>.get!).toName
  IO.println s!"processing {f}"
  (← IO.getStdout).flush
  let s ← Elab.IO.processCommands ctx ps (Elab.Command.mkState env msgs opts)
  for msg in s.commandState.messages.toList do IO.println (← msg.toString)
  if s.commandState.messages.hasErrors then throw <| IO.userError "Lean errors"
  let checked := s.commandState.env.setExporting false
  for c in checked.toKernelEnv.constants.foldStage2 (fun names n _ => names.push n) (#[] : Array Name) do
    match checked.find? c with
    | some (.thmInfo t) => IO.println s!"kernel theorem {t.name} uses {t.value.getUsedConstants}"
    | some (.axiomInfo _) => throw <| IO.userError s!"unexpected axiom: {c}"
    | _ => pure ()
  writeModule checked out
  IO.println "COMPLETE"
