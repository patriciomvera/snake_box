import Lean
set_option autoImplicit false
 theorem stockBank : ∃ b : Nat → Nat, b = (fun n => n+1) := ⟨_,rfl⟩
def P : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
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
 ∀ i<6647, ∃ k, ((Classical.choose stockBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def L : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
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
 ∀ (i : Nat), (0 ≤ i) → (i < 3330) → ∃ k, ((Classical.choose stockBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def R : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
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
 ∀ (i : Nat), (3330 ≤ i) → (i < 6647) → ∃ k, ((Classical.choose stockBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def LL : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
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
 ∀ (i : Nat), (0 ≤ i) → (i < 66) → ∃ k, ((Classical.choose stockBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def LR : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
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
 ∀ (i : Nat), (66 ≤ i) → (i < 3330) → ∃ k, ((Classical.choose stockBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
theorem rootCut : L → R → P := by
  intro l r z w d h
  dsimp only
  intro f link i hi
  by_cases e : i < 3330
  · exact l z w d h f link i (by omega) e
  · exact r z w d h f link i (by omega) hi

theorem childCut : LL → LR → L := by
  intro l r z w d h
  dsimp only
  intro f link i low hi
  by_cases e : i<66
  · exact l z w d h f link i low e
  · exact r z w d h f link i (by omega) hi

theorem wholeIntro (h : P) : P := by
  intro z w d hp
  dsimp only
  intro f link i hi
  exact h z w d hp f link i hi
#print axioms rootCut
#print axioms childCut
#print axioms wholeIntro
