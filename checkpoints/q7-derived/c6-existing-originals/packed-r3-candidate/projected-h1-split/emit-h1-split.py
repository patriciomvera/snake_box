import json,pathlib,math,re,hashlib
P=pathlib.Path('.')
meta=json.loads("[{\"k\":\"pair6_delivery2411114111111\",\"tail\":\"f 42 → f 76 → f 96 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,-76,-96,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n f 42 → f 76 → f 96 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H1.R1.H1\"},{\"k\":\"pair6_delivery2411114111112\",\"tail\":\"f 42 → f 76 → ¬f 96 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,-76,96,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n f 42 → f 76 → ¬f 96 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H1.R1.H2\"},{\"k\":\"pair6_delivery2411114111121\",\"tail\":\"f 42 → ¬f 76 → f 63 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,76,-63,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n f 42 → ¬f 76 → f 63 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1\"},{\"k\":\"pair6_delivery2411114111122\",\"tail\":\"f 42 → ¬f 76 → ¬f 63 → (¬f 64 → f 97 → False)\",\"clauses\":[[-42,76,63,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n f 42 → ¬f 76 → ¬f 63 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2\"},{\"k\":\"pair6_delivery2411114111131\",\"tail\":\"¬f 42 → f 120 → f 56 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,-120,-56,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n ¬f 42 → f 120 → f 56 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H3.R1.H1\"},{\"k\":\"pair6_delivery2411114111132\",\"tail\":\"¬f 42 → f 120 → ¬f 56 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,-120,56,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n ¬f 42 → f 120 → ¬f 56 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H3.R1.H2\"},{\"k\":\"pair6_delivery241111411114\",\"tail\":\"¬f 42 → ¬f 120 → (¬f 64 → f 97 → False)\",\"clauses\":[[42,120,64,-97]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n ¬f 42 → ¬f 120 → (¬f 64 → f 97 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H1.R1.H4\"},{\"k\":\"pair6_delivery24111141112\",\"tail\":\"f 64 → (f 97 → ¬f 112 → False)\",\"clauses\":[[-64,-97,112]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n\\n f 64 → (f 97 → ¬f 112 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H2\"},{\"k\":\"pair6_delivery24111141113\",\"tail\":\"f 64 → f 112 → (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 91 → f 97 → False) ∧ (¬f 88 → f 97 → ¬f 126 → ¬f 127 → False)\",\"clauses\":[[-64,-112,42,66,67,81,-91,-97],[-64,-112,88,-97,126,127]],\"body\":\"∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧\\n (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨\\n ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧\\n (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧\\n (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧\\n (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧\\n (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧\\n (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP\\n   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧\\n ([0,12,48,7] : List Nat) ⊆ d) →\\n let f := fun n : Nat => if n ≤ 128 then\\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\\n else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d\\n\\n f 64 → f 112 → (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 91 → f 97 → False) ∧ (¬f 88 → f 97 → ¬f 126 → ¬f 127 → False)\",\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H2.R1.H3\"}]")
rules=json.load(open('descriptors/R7-descriptors.json'))
header=(P/'model-bridge-stock.lean').read_text().rstrip()+'\n'+(P/'rows-sound.lean').read_text().rstrip()+'\n'
def nestor(xs):return ' ||| '.join(xs[:1]) if len(xs)==1 else xs[0]+' ||| ('+nestor(xs[1:])+')'
def mask(xs):return sum(1<<(2*abs(x)+(x<0)) for x in xs)
def proofcase(g,j):
 d=json.load(open(f'packed-{g["k"]}-{j}.json'));info=d['info'];cut=mask(info['target'])
 rows=list(zip(d['root_ids'],d['root_words']));rr=[];s=[f'namespace Case{j}',f'def cut : Nat := {hex(cut)}']
 for i in range(0,len(rows),32):
  idx=i//32;rn=f'rows{idx}';rr.append(rn)
  s.append(f'private def {rn} : List C6Projection.Row := ['+',\n'.join(f'({rules[r-1]}, {w})'for r,w in rows[i:i+32])+']')
  s.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem {rn}OK : C6Projection.checkRows cut {rn} = true := by decide +kernel')
 def tree(xs):
  if len(xs)==1:return xs[0],xs[0]+'OK'
  a,pa=tree(xs[:len(xs)//2]);b,pb=tree(xs[len(xs)//2:]);return '('+a+' ++ '+b+')',f'(C6Projection.checkJoin cut {a} {b} {pa} {pb})'
 rrExpr,rrProof=tree(rr)
 s.append('private def rows : List C6Projection.Row := '+rrExpr)
 s.append('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 32768 in\nprivate theorem rowsOK : C6Projection.checkRows cut rows = true := '+rrProof)
 depth2=math.ceil(math.log2(len(rows)));depth4=math.ceil(math.log(info['maxslots'],4));width=info['width']
 s.append(f'private def store : Replay.Store := C6Projection.mkStore {depth2} (rows.map Prod.snd)')
 s.append('private def prog : ReplayFast.Prog := '+d['program'])
 s.append(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg {depth4} (ReplayFast.evenMask {width}) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {{p : Wedge.Path}} {{w d : List Nat}} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims {depth2} (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target {depth4} {width} good prog cert
  simp at hi
end Case{j}
''')
 return '\n'.join(s)
def proveAssumptions(clause,j,indent,prefix=()):
 # each literal in the desired clause is false by a genuine original occupancy assumption.
 a=[]
 for x in clause:
  n=abs(x); var=f'h{n}'; sign='false'if x>0 else 'true'; model=f'Higher.Six.model (C6Projection.ofZ z) d\' w\' {n}'
  if x>0:
   a.append(f"have m{n} : {model} = false := Bool.eq_false_iff.mpr (fun e => {var} ((C6Projection.modelSeenZ z d' w' {n} (by decide)).mp e))")
  else:
   a.append(f"have m{n} : {model} = true := (C6Projection.modelSeenZ z d' w' {n} (by decide)).mpr {var}")
 a.append(f'apply Case{j}.close hs hc sub')
 a.append('intro k hk')
 inds=[2*abs(x)+(x<0)for x in clause];cn=hex(mask(clause));expr=nestor([f'(2^{i})'for i in inds])
 a.append(f'change ({cn} : Nat).testBit k = true at hk')
 a.append(f'rw [show ({cn} : Nat) = {expr} by decide +kernel] at hk')
 a.append('simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk')
 a.append('rcases hk with '+'|'.join('rfl'for _ in inds)+' <;> simp ['+','.join('m'+str(abs(x))for x in clause)+']')
 return '\n'.join(indent+x for x in a)
def body(g):
 a=['  intro z w d h','  obtain ⟨w\',d\',hs,hc,sub⟩ := C6Projection.sheetZ z w d h','  dsimp only']
 cs=g['clauses']
 if len(cs)==1:
  a.append('  intro '+' '.join('h'+str(abs(x))for x in cs[0]));a.append(proveAssumptions(cs[0],0,'  '))
 else:
  assert len(cs)==2 and cs[0][:2]==cs[1][:2]==[-64,-112]
  a+=['  intro h64 h112','  constructor']
  for j,cl in enumerate(cs):
   a.append('  · intro '+' '.join('h'+str(abs(x))for x in cl[2:]));a.append(proveAssumptions(cl,j,'    '))
 return '\n'.join(a)+'\n'


rows=json.load(open('h1-projections-audit.json'))
g=dict(k='pair6_common411_r3_h1',clauses=[r['target'] for r in rows])
root=pathlib.Path('../packed-R3.lean').read_text();stmt=root.split('def H1 : Prop :=\n',1)[1].split('\ndef H2 : Prop :=',1)[0]
parent='OMA.'+root.split('namespace OMA.',1)[1].split('\n',1)[0];ns=parent+'_H1_R1'
stmt_head=stmt.split(' ∀ m ∈ (',1)[0];suffix=stmt.rsplit(' : List Nat),',1)[1]
def statement(ids):
 return stmt_head+' ∀ m ∈ (['+','.join(str(rows[i]['packed_word'])for i in ids)+' ] : List Nat),'+suffix
a=statement(range(6));b=statement([6]);assert max(len(a),len(b))<=2000
reduction='import OMAReductions.'+parent.removeprefix('OMA.')+'\nimport Mathlib\nnamespace '+ns+'\ndef H1 : Prop :=\n'+a+'\ndef H2 : Prop :=\n'+b+'\ntheorem main : H1 → H2 → '+parent+'.H1 := by\n  intro a b z w d h\n  dsimp only\n  intro m hm\n  have split : ∀ q ∈ (['+','.join(str(r['packed_word']) for r in rows)+'] : List Nat), q ∈ (['+','.join(str(r['packed_word']) for r in rows[:6])+'] : List Nat) ∨ q ∈ (['+str(rows[6]['packed_word'])+'] : List Nat) := by decide +kernel\n  rcases split m hm with ha|hb\n  · exact a z w d h m ha\n  · exact b z w d h m hb\nend '+ns+'\n'
opts='set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\n'
for k,ids in enumerate([list(range(6)),[6]],1):
 source=header+'\nnamespace C6R7Projected\n'+''.join(proofcase(g,j)for j in ids)+'\nend C6R7Projected\nopen C6R7Projected\n'
 a=['  intro z w d h','  obtain ⟨w\',d\',hs,hc,sub⟩ := C6Projection.sheetZ z w d h','  dsimp only','  intro m hm','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm','  rcases hm with '+'|'.join('rfl'for _ in ids)]
 for j in ids:
  cl=g['clauses'][j];a.append(('  · intro ' if len(ids)>1 else '  intro ')+' '.join('h'+str(abs(x))for x in cl));a.append(proveAssumptions(cl,j,'    ' if len(ids)>1 else '  '))
 body='\n'.join(a)+'\n'
 stock=source+opts+'theorem exactProjectedH1Part'+str(k)+' : '+statement(ids)+' := by\n'+body+'\n#print axioms exactProjectedH1Part'+str(k)+'\n'
 target=opts+'theorem OMA.solution : '+ns+'.H'+str(k)+' := by\n'+body
 official='import OMAReductions.'+ns.removeprefix('OMA.')+'\nimport Mathlib\n'+source.removeprefix('import Lean\n')+target
 pathlib.Path('projected-H1-part'+str(k)+'-stock.lean').write_text(stock)
 pathlib.Path('projected-H1-part'+str(k)+'-official.lean').write_text(official)
 print('part',k,'stock',len(stock.encode()),'official',len(official.encode()),hashlib.sha256(official.encode()).hexdigest());assert len(official.encode())<=524288
pathlib.Path('projected-H1-split.lean').write_text(reduction);print('reduction',len(reduction.encode()),hashlib.sha256(reduction.encode()).hexdigest())
