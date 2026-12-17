import Lean
import R21Logic
open Lean Elab Command Higher.Glued
namespace CertR21
def key (i : Nat) := Name.str `CertR21 ("node" ++ toString i)
def fty := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)
def hyp := mkApp (mkConst ``Roots) (mkBVar 0)
def refNode (i : Nat) := mkApp2 (mkConst (key i)) (mkBVar 1) (mkBVar 0)
def saveNode (i m : Nat) (proof : Expr) : CoreM Unit := do
  let type := mkForall `f .default fty (mkForall `h .default hyp
    (mkApp2 (mkConst ``Valid) (mkBVar 1) (mkRawNatLit m)))
  let value := mkLambda `f .default fty (mkLambda `h .default hyp proof)
  addDecl (.thmDecl {name := key i, type, value, levelParams := []})

def parseLine (s : String) := (s.trimAscii.toString.splitOn " ").map (fun t => t.toNat!)
partial def saveBase (roots : Array (Nat × Nat)) (lo hi : Nat) (e : Expr) : CoreM Unit := do
  if lo+1 == hi then
    let (i,m) := roots[lo]!
    saveNode i m e
  else
    let mid := (lo+hi)/2
    saveBase roots lo mid (mkProj ``And 0 e)
    saveBase roots mid hi (mkProj ``And 1 e)
def loadBase : CoreM Unit := do
  let rows := (← IO.FS.lines "root_ids").map fun s =>
    let ns := parseLine s
    (ns[0]!,ns[1]!)
  saveBase rows 0 rows.size (mkBVar 0)

def loadProof (file : String) : CoreM Unit := do
  let handle ← IO.FS.Handle.mk file .read
  let mut state : Std.HashMap Nat (Expr × Expr) := {}
  repeat
    let l ← handle.getLine
    if l.isEmpty then break
    let line := parseLine l
    if let [i,m] := line then
      state := state.insert i (mkRawNatLit m, refNode i)
      continue
    let [i,m,a,b,k,persist] := line | throwError "bad record"
    let (am,ap) := state[a]!
    let (bm,bp) := state[b]!
    let e := mkApp6 (mkConst ``resolve) (mkBVar 1) am bm (mkRawNatLit k) ap bp
    if persist == 1 then saveNode i m e
    state := state.insert i (mkRawNatLit m,if persist == 1 then refNode i else e)
