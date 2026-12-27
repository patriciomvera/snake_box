from groups import *
def nm(u):return 'hit'+'_'.join(map(str,u))
with open('Routes.lean','w') as out:
 def e(x):print(x,file=out)
 e('''import AllCover
namespace Census
open Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def SetClosed (d : List Nat) (B : Nat → Prop) :=
  ∀ u : List Nat, (∀ x, x ∈ u ↔ x ∈ d) → Excluded u B
''')
 e(f'def targets : List (List Nat) := {[decode(c) for c in groups]}')
 for c,L in groups.items():
  for u,t,p,z in L:
   q=[p.index(i) for i in range(6)]
   e(f'''theorem {nm(u)} (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded {u} B := by
  have same : ∀ x : Nat, x ∈ {t} ↔ x ∈ {decode(c)} := '''+('fun _ => Iff.rfl' if t==decode(c) else 'by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega')+f'''
  let p : Fin 6 → Fin 6 := fun i => ({p} : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ({q} : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) {z} false _
    (donors {decode(c)} (by decide) {t} same)
  decide +revert''')
 e('theorem routeOdd (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : ∀ u ∈ oddRows, Excluded u B :=\n  '+''.join('(consAll ('+nm(u)+' B donors) ' for u in odd)+'(by simp)'+')'*len(odd)+'\n#print axioms routeOdd')
