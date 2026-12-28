import Lean
open scoped Classical
def hitCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
noncomputable def rankCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : hitCompact z n then (Classical.choose h).val else 0
def ACompact (z : Fin 52 → Bool × Fin 64) (w d : List Nat) (n : Nat) : Prop :=
  if n≤128 then hitCompact z n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rankCompact z (n-980)/2%2=1
  else if n≤1492 then hitCompact z ((n-1109)%128+1)∧rankCompact z ((n-1109)%128+1)%3=(n-1109)/128
  else hitCompact z ((n-1493)%128+1)∧rankCompact z ((n-1493)%128+1)%5=(n-1493)/128


def idAt (z : Fin 52 → Bool × Fin 64) (i : Fin 52) : Nat :=
  1+(z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)
noncomputable def rankOrig (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : ∃ i, idAt z i = n then (Classical.choose h).val else 0
theorem idAtZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    idAt z i = (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1 := by unfold idAt; omega
theorem rankCompactEq (z : Fin 52 → Bool × Fin 64) (n : Nat) :
    rankOrig z n = rankCompact z n := by
  let cr := fun P : Fin 52 → Prop => if h : ∃ i, P i then (Classical.choose h).val else 0
  change cr (fun i => idAt z i = n) = cr (fun i => (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n)
  apply congrArg cr
  funext i
  rw [idAtZ]
theorem linkTest (z : Fin 52 → Bool × Fin 64) (w d : List Nat) :
 let hit := fun n : Nat => ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
 let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
 let A := fun n : Nat =>
  if n≤128 then hit n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rk (n-980)/2%2=1
  else if n≤1492 then hit ((n-1109)%128+1)∧rk ((n-1109)%128+1)%3=(n-1109)/128
  else hit ((n-1493)%128+1)∧rk ((n-1493)%128+1)%5=(n-1493)/128
 ∀ f : Nat → Bool, (∀ n,0<n → (f n=true ↔ A n)) →
 ∀ n,0<n → (f n=true ↔ ACompact z w d n) := by
  classical
  dsimp only
  intro f link n hn
  have e := link n hn
  change f n=true ↔ ACompact z w d n at e
  exact e
#print axioms rankCompactEq
#print axioms linkTest
