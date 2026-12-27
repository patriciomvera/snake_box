import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R2
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([7028836180875812948,2182900750512] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([399488,458947] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
set_option maxHeartbeats 4000000 in
theorem budget (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 2) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 15:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem tight (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 1) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 14:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem strictBound (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 0) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 13:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem sharedRootFacts :
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d

 let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
 let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
 ((¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False)) ∧
 ((f 3 → f 7 → f 11 → False)) ∧
 ((f 6 → f 14 → f 22 → False)) ∧
 ((f 6 → f 22 → f 38 → False)) ∧
 ((f 3 → f 7 → f 23 → False)) ∧
 ((f 7 → f 15 → f 23 → False)) ∧
 ((f 7 → f 23 → f 39 → False)) ∧
 ((¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False)) ∧
 ((f 10 → f 12 → f 14 → f 42 → False)) ∧
 ((f 2 → f 10 → f 12 → f 42 → False)) ∧
 ((f 10 → f 12 → f 26 → f 42 → False)) ∧
 ((f 10 → f 12 → f 42 → f 74 → False)) ∧
 ((f 11 → f 12 → f 15 → f 43 → False)) ∧
 ((f 3 → f 11 → f 12 → f 27 → False)) ∧
 ((f 3 → f 11 → f 12 → f 43 → False)) ∧
 ((f 11 → f 12 → f 27 → f 43 → False)) ∧
 ((f 11 → f 12 → f 27 → f 75 → False)) ∧
 ((f 11 → f 12 → f 75 → f 76 → False)) ∧
 ((¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False)) ∧
 ((¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False)) ∧
 ((f 136 → f 140 → False)) ∧
 ((f 14 → f 29 → False)) ∧
 ((f 15 → f 29 → False)) ∧
 ((f 29 → f 45 → False)) ∧
 ((¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False)) ∧
 ((f 14 → f 78 → False)) ∧
 ((f 129 → f 141 → False)) ∧
 ((f 12 → f 15 → f 16 → False)) ∧
 ((f 12 → f 14 → f 16 → False)) ∧
 ((f 12 → f 16 → f 32 → False)) ∧
 ((f 12 → f 16 → f 48 → False)) ∧
 ((f 16 → f 32 → f 48 → False)) ∧
 ((f 18 → f 20 → f 22 → f 26 → False)) ∧
 ((f 18 → f 22 → f 26 → f 82 → False)) ∧
 ((f 19 → f 20 → f 23 → f 27 → False)) ∧
 ((f 19 → f 23 → f 27 → f 83 → False)) ∧
 ((¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False)) ∧
 ((¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False)) ∧
 ((f 140 → f 148 → False)) ∧
 ((f 21 → f 22 → f 23 → f 53 → False)) ∧
 ((¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False)) ∧
 ((¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False)) ∧
 ((¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False)) ∧
 ((f 148 → f 151 → False)) ∧
 ((¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False)) ∧
 ((f 20 → f 27 → f 28 → f 32 → False)) ∧
 ((f 12 → f 27 → f 28 → f 32 → False)) ∧
 ((f 12 → f 20 → f 27 → f 28 → False)) ∧
 ((f 20 → f 26 → f 28 → f 32 → False)) ∧
 ((f 12 → f 26 → f 28 → f 32 → False)) ∧
 ((f 12 → f 20 → f 26 → f 28 → False)) ∧
 ((f 12 → f 20 → f 28 → f 32 → False)) ∧
 ((f 29 → f 30 → f 61 → False)) ∧
 ((f 22 → f 29 → f 30 → f 32 → False)) ∧
 ((f 22 → f 26 → f 30 → f 32 → False)) ∧
 ((f 26 → f 30 → f 32 → f 62 → False)) ∧
 ((f 27 → f 31 → f 32 → f 63 → False)) ∧
 ((f 23 → f 31 → f 32 → f 63 → False)) ∧
 ((f 23 → f 27 → f 31 → f 63 → False)) ∧
 ((f 30 → f 31 → f 32 → f 96 → False)) ∧
 ((f 28 → f 31 → f 32 → f 96 → False)) ∧
 ((f 28 → f 30 → f 32 → f 96 → False)) ∧
 ((f 30 → f 32 → f 64 → f 96 → False)) ∧
 ((¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False)) ∧
 ((f 140 → f 160 → False)) ∧
 ((f 148 → f 160 → False)) ∧
 ((f 34 → f 36 → f 38 → f 42 → False)) ∧
 ((f 34 → f 36 → f 42 → f 50 → False)) ∧
 ((f 2 → f 34 → f 36 → f 42 → False)) ∧
 ((f 34 → f 38 → f 42 → f 46 → False)) ∧
 ((f 35 → f 36 → f 39 → f 43 → False)) ∧
 ((f 3 → f 35 → f 36 → f 43 → False)) ∧
 ((¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False)) ∧
 ((f 136 → f 164 → False)) ∧
 ((f 140 → f 164 → False)) ∧
 ((f 148 → f 164 → False)) ∧
 ((f 150 → f 164 → False)) ∧
 ((f 160 → f 164 → False)) ∧
 ((¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False)) ∧
 ((f 160 → f 166 → False)) ∧
 ((f 164 → f 166 → False)) ∧
 ((¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False)) ∧
 ((f 140 → f 167 → False)) ∧
 ((f 164 → f 167 → False)) ∧
 ((f 36 → f 38 → f 40 → False)) ∧
 ((f 36 → f 40 → f 48 → False)) ∧
 ((f 36 → f 40 → f 56 → False)) ∧
 ((¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False)) ∧
 ((f 43 → f 47 → f 59 → f 63 → False)) ∧
 ((f 140 → f 171 → False)) ∧
 ((f 12 → f 42 → f 43 → f 44 → False)) ∧
 ((f 12 → f 36 → f 42 → f 44 → False)) ∧
 ((f 12 → f 42 → f 44 → f 108 → False)) ∧
 ((f 38 → f 42 → f 45 → f 46 → False)) ∧
 ((f 38 → f 42 → f 46 → f 48 → False)) ∧
 ((f 42 → f 46 → f 48 → f 110 → False)) ∧
 ((f 38 → f 42 → f 46 → f 62 → False)) ∧
 ((f 14 → f 38 → f 42 → f 46 → False)) ∧
 ((f 38 → f 42 → f 46 → f 110 → False)) ∧
 ((f 39 → f 43 → f 47 → f 48 → False)) ∧
 ((f 43 → f 47 → f 48 → f 63 → False)) ∧
 ((f 43 → f 47 → f 48 → f 111 → False)) ∧
 ((f 39 → f 47 → f 48 → f 63 → False)) ∧
 ((f 47 → f 48 → f 63 → f 111 → False)) ∧
 ((f 39 → f 43 → f 47 → f 63 → False)) ∧
 ((f 43 → f 47 → f 63 → f 111 → False)) ∧
 ((f 39 → f 47 → f 63 → f 111 → False)) ∧
 ((¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False)) ∧
 ((f 140 → f 176 → False)) ∧
 ((f 164 → f 176 → False)) ∧
 ((f 50 → f 51 → False)) ∧
 ((f 50 → f 53 → False)) ∧
 ((f 50 → f 57 → False)) ∧
 ((f 51 → f 53 → False)) ∧
 ((f 51 → f 57 → False)) ∧
 ((f 53 → f 57 → False)) ∧
 ((¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False)) ∧
 ((f 129 → f 177 → False)) ∧
 ((f 36 → f 52 → f 56 → f 60 → False)) ∧
 ((f 52 → f 56 → f 60 → f 116 → False)) ∧
 ((f 20 → f 36 → f 52 → f 56 → False)) ∧
 ((f 36 → f 52 → f 56 → f 116 → False)) ∧
 ((f 20 → f 52 → f 56 → f 116 → False)) ∧
 ((f 20 → f 36 → f 52 → f 60 → False)) ∧
 ((f 22 → f 38 → f 54 → f 56 → False)) ∧
 ((f 22 → f 54 → f 56 → f 118 → False)) ∧
 ((f 39 → f 55 → f 56 → f 63 → False)) ∧
 ((f 23 → f 55 → f 56 → f 63 → False)) ∧
 ((f 55 → f 56 → f 63 → f 119 → False)) ∧
 ((f 23 → f 39 → f 55 → f 63 → False)) ∧
 ((f 23 → f 55 → f 63 → f 119 → False)) ∧
 ((f 55 → f 56 → f 63 → f 64 → False)) ∧
 ((f 55 → f 56 → f 64 → f 120 → False)) ∧
 ((f 54 → f 56 → f 64 → f 120 → False)) ∧
 ((¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False)) ∧
 ((¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False)) ∧
 ((f 140 → f 184 → False)) ∧
 ((f 150 → f 184 → False)) ∧
 ((f 164 → f 184 → False)) ∧
 ((f 166 → f 184 → False)) ∧
 ((f 26 → f 42 → f 58 → f 62 → False)) ∧
 ((f 43 → f 59 → f 60 → f 63 → False)) ∧
 ((f 43 → f 59 → f 63 → f 123 → False)) ∧
 ((f 27 → f 59 → f 63 → f 123 → False)) ∧
 ((f 27 → f 43 → f 59 → f 123 → False)) ∧
 ((f 52 → f 58 → f 60 → f 124 → False)) ∧
 ((f 28 → f 52 → f 60 → f 124 → False)) ∧
 ((¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((f 136 → f 191 → False)) ∧
 ((f 140 → f 191 → False)) ∧
 ((f 160 → f 191 → False)) ∧
 ((f 164 → f 191 → False)) ∧
 ((f 176 → f 191 → False)) ∧
 ((f 56 → f 62 → f 63 → f 64 → False)) ∧
 ((f 32 → f 62 → f 63 → f 64 → False)) ∧
 ((f 32 → f 60 → f 63 → f 64 → False)) ∧
 ((f 48 → f 56 → f 63 → f 64 → False)) ∧
 ((f 32 → f 56 → f 63 → f 64 → False)) ∧
 ((f 32 → f 48 → f 63 → f 64 → False)) ∧
 ((f 32 → f 56 → f 62 → f 64 → False)) ∧
 ((f 32 → f 48 → f 60 → f 64 → False)) ∧
 ((¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False)) ∧
 ((¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False)) ∧
 ((f 75 → f 76 → f 91 → f 107 → False)) ∧
 ((¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False)) ∧
 ((f 78 → f 79 → False)) ∧
 ((f 78 → f 93 → False)) ∧
 ((f 79 → f 93 → False)) ∧
 ((¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False)) ∧
 ((f 74 → f 78 → f 94 → False)) ∧
 ((f 74 → f 78 → f 110 → False)) ∧
 ((f 78 → f 94 → f 110 → False)) ∧
 ((f 82 → f 84 → f 86 → f 90 → False)) ∧
 ((f 18 → f 82 → f 84 → f 90 → False)) ∧
 ((¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False)) ∧
 ((f 83 → f 84 → f 87 → f 91 → False)) ∧
 ((¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False)) ∧
 ((f 89 → f 90 → f 91 → f 93 → False)) ∧
 ((¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False)) ∧
 ((f 27 → f 75 → f 91 → f 95 → False)) ∧
 ((f 90 → f 93 → f 94 → f 96 → False)) ∧
 ((f 93 → f 94 → f 96 → f 126 → False)) ∧
 ((f 90 → f 93 → f 94 → f 126 → False)) ∧
 ((f 86 → f 90 → f 94 → f 96 → False)) ∧
 ((f 78 → f 90 → f 94 → f 96 → False)) ∧
 ((f 90 → f 94 → f 96 → f 126 → False)) ∧
 ((f 86 → f 94 → f 96 → f 126 → False)) ∧
 ((f 78 → f 94 → f 96 → f 126 → False)) ∧
 ((f 91 → f 93 → f 95 → f 96 → False)) ∧
 ((f 87 → f 91 → f 95 → f 96 → False)) ∧
 ((f 79 → f 91 → f 95 → f 96 → False)) ∧
 ((f 91 → f 95 → f 96 → f 127 → False)) ∧
 ((f 97 → f 98 → False)) ∧
 ((f 97 → f 99 → False)) ∧
 ((f 97 → f 101 → False)) ∧
 ((f 97 → f 105 → False)) ∧
 ((f 33 → f 97 → False)) ∧
 ((¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False)) ∧
 ((¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False)) ∧
 ((¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False)) ∧
 ((¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False)) ∧
 ((¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False)) ∧
 ((¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False)) ∧
 ((¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False)) ∧
 ((¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False)) ∧
 ((¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False)) ∧
 ((¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False)) ∧
 ((¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False)) ∧
 ((¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False)) ∧
 ((f 75 → f 107 → f 111 → f 123 → False)) ∧
 ((¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False)) ∧
 ((¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False)) ∧
 ((¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False)) ∧
 ((f 107 → f 108 → f 111 → f 112 → False)) ∧
 ((f 107 → f 108 → f 123 → f 124 → False)) ∧
 ((f 107 → f 108 → f 112 → f 124 → False)) ∧
 ((f 106 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 106 → f 108 → f 124 → False)) ∧
 ((f 100 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 100 → f 108 → f 124 → False)) ∧
 ((f 109 → f 110 → f 111 → False)) ∧
 ((f 109 → f 110 → f 112 → f 126 → False)) ∧
 ((f 106 → f 110 → f 112 → f 126 → False)) ∧
 ((f 102 → f 110 → f 112 → f 126 → False)) ∧
 ((f 78 → f 110 → f 112 → f 126 → False)) ∧
 ((f 46 → f 110 → f 112 → f 126 → False)) ∧
 ((f 107 → f 109 → f 111 → f 112 → False)) ∧
 ((f 103 → f 109 → f 111 → f 112 → False)) ∧
 ((f 109 → f 111 → f 112 → f 127 → False)) ∧
 ((f 103 → f 107 → f 111 → f 112 → False)) ∧
 ((f 107 → f 111 → f 112 → f 127 → False)) ∧
 ((f 79 → f 107 → f 111 → f 112 → False)) ∧
 ((f 47 → f 107 → f 111 → f 112 → False)) ∧
 ((f 103 → f 111 → f 112 → f 127 → False)) ∧
 ((f 79 → f 103 → f 111 → f 112 → False)) ∧
 ((f 47 → f 103 → f 111 → f 112 → False)) ∧
 ((f 47 → f 111 → f 112 → f 127 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((f 97 → f 114 → False)) ∧
 ((f 97 → f 115 → False)) ∧
 ((f 97 → f 117 → False)) ∧
 ((f 97 → f 121 → False)) ∧
 ((f 100 → f 116 → f 120 → f 124 → False)) ∧
 ((f 84 → f 116 → f 120 → f 124 → False)) ∧
 ((f 52 → f 116 → f 120 → f 124 → False)) ∧
 ((f 84 → f 100 → f 116 → f 124 → False)) ∧
 ((f 52 → f 100 → f 116 → f 124 → False)) ∧
 ((f 52 → f 84 → f 116 → f 124 → False)) ∧
 ((¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False)) ∧
 ((f 102 → f 118 → f 120 → f 126 → False)) ∧
 ((f 86 → f 118 → f 120 → f 126 → False)) ∧
 ((f 54 → f 118 → f 120 → f 126 → False)) ∧
 ((f 103 → f 119 → f 120 → f 127 → False)) ∧
 ((f 87 → f 103 → f 119 → f 120 → False)) ∧
 ((f 55 → f 87 → f 119 → f 120 → False)) ∧
 ((¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False)) ∧
 ((f 106 → f 122 → f 124 → f 126 → False)) ∧
 ((f 90 → f 122 → f 124 → f 126 → False)) ∧
 ((f 58 → f 122 → f 124 → f 126 → False)) ∧
 ((f 107 → f 123 → f 124 → f 127 → False)) ∧
 ((f 91 → f 123 → f 124 → f 127 → False)) ∧
 ((f 91 → f 107 → f 123 → f 124 → False)) ∧
 ((f 59 → f 107 → f 123 → f 124 → False)) ∧
 ((f 116 → f 122 → f 123 → f 124 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((f 94 → f 118 → f 122 → f 126 → False)) ∧
 ((f 94 → f 110 → f 122 → f 126 → False)) ∧
 ((¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False)) ∧
 ((¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False)) ∧
 ((¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False)) ∧
 ((¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False)) ∧
 ((¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False)) ∧
 ((f 120 → f 124 → f 126 → f 128 → False)) ∧
 ((f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False)) ∧
 ((f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False)) ∧
 ((f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False)) ∧
 ((f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False)) ∧
 ((f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False)) ∧
 ((f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False)) ∧
 ((f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False)) ∧
 ((f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False)) ∧
 ((f 32 → f 36 → f 56 → f 96 → f 100 → f 120 → False)) ∧
 ((f 17 → f 97 → False)) ∧
 ((f 81 → f 97 → False)) ∧
 ((¬f 20 → ¬f 84 → f 97 → False)) ∧
 ((¬f 22 → ¬f 86 → f 97 → False)) ∧
 ((¬f 23 → ¬f 87 → f 97 → False)) ∧
 ((¬f 26 → ¬f 90 → f 97 → False)) ∧
 ((¬f 27 → ¬f 91 → f 97 → False)) ∧
 ((¬f 36 → f 97 → ¬f 100 → False)) ∧
 ((¬f 38 → f 97 → ¬f 102 → False)) ∧
 ((¬f 39 → f 97 → ¬f 103 → False)) ∧
 ((¬f 42 → f 97 → ¬f 106 → False)) ∧
 ((¬f 43 → f 97 → ¬f 107 → False)) ∧
 ((¬f 63 → f 97 → ¬f 127 → False)) ∧
 ((¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False)) ∧
 ((¬f 2 → ¬f 66 → ¬(1 ∉ w) → False)) ∧
 ((1 ∉ w) → ¬c 1 1 → False) ∧
 ((¬f 3 → ¬f 67 → ¬(2 ∉ w) → False)) ∧
 (((2 ∉ w) → c 1 1 → ¬c 2 2 → False)) ∧
 ((¬f 5 → ¬f 69 → ¬(4 ∉ w) → False)) ∧
 (((4 ∉ w) → c 2 2 → ¬c 3 3 → False)) ∧
 ((c 3 3 → ¬c 4 3 → False)) ∧
 ((¬f 9 → ¬f 73 → ¬(8 ∉ w) → False)) ∧
 (((8 ∉ w) → c 4 3 → ¬c 5 4 → False)) ∧
 ((c 5 4 → ¬c 6 4 → False)) ∧
 ((¬f 14 → ¬f 78 → ¬(13 ∉ w) → False)) ∧
 ((c 6 4 → ¬c 7 4 → False)) ∧
 (((13 ∉ w) → c 6 4 → ¬c 7 5 → False)) ∧
 ((¬f 15 → ¬f 79 → ¬(14 ∉ w) → False)) ∧
 ((c 7 4 → ¬c 8 4 → False)) ∧
 ((c 7 5 → ¬c 8 5 → False)) ∧
 (((14 ∉ w) → c 7 4 → ¬c 8 5 → False)) ∧
 (((14 ∉ w) → c 7 5 → ¬c 8 6 → False)) ∧
 ((¬f 17 → ¬f 81 → ¬(16 ∉ w) → False)) ∧
 (((16 ∉ w) → c 8 4 → ¬c 9 5 → False)) ∧
 (((16 ∉ w) → c 8 5 → ¬c 9 6 → False)) ∧
 (((16 ∉ w) → c 8 6 → ¬c 9 7 → False)) ∧
 ((c 9 5 → ¬c 10 5 → False)) ∧
 ((c 9 6 → ¬c 10 6 → False)) ∧
 ((c 9 7 → ¬c 10 7 → False)) ∧
 ((c 10 5 → ¬c 11 5 → False)) ∧
 ((c 10 6 → ¬c 11 6 → False)) ∧
 ((c 10 7 → ¬c 11 7 → False)) ∧
 ((c 11 5 → ¬c 12 5 → False)) ∧
 ((c 11 6 → ¬c 12 6 → False)) ∧
 ((c 11 7 → ¬c 12 7 → False)) ∧
 ((c 12 5 → ¬c 13 5 → False)) ∧
 ((c 12 6 → ¬c 13 6 → False)) ∧
 ((c 12 7 → ¬c 13 7 → False)) ∧
 ((c 13 5 → ¬c 14 5 → False)) ∧
 ((c 13 6 → ¬c 14 6 → False)) ∧
 ((c 13 7 → ¬c 14 7 → False)) ∧
 ((¬f 29 → ¬f 93 → ¬(28 ∉ w) → False)) ∧
 ((c 14 6 → ¬c 15 6 → False)) ∧
 (((28 ∉ w) → c 14 5 → ¬c 15 6 → False)) ∧
 ((c 14 7 → ¬c 15 7 → False)) ∧
 (((28 ∉ w) → c 14 6 → ¬c 15 7 → False)) ∧
 ((c 15 6 → ¬c 16 6 → False)) ∧
 ((c 15 7 → ¬c 16 7 → False)) ∧
 ((c 16 6 → ¬c 17 6 → False)) ∧
 ((c 16 7 → ¬c 17 7 → False)) ∧
 ((c 17 6 → ¬c 18 6 → False)) ∧
 ((c 17 7 → ¬c 18 7 → False)) ∧
 ((c 18 6 → ¬c 19 6 → False)) ∧
 ((c 18 7 → ¬c 19 7 → False)) ∧
 ((c 19 6 → ¬c 20 6 → False)) ∧
 ((c 19 7 → ¬c 20 7 → False)) ∧
 ((c 20 6 → ¬c 21 6 → False)) ∧
 ((c 20 7 → ¬c 21 7 → False)) ∧
 ((c 21 6 → ¬c 22 6 → False)) ∧
 ((c 21 7 → ¬c 22 7 → False)) ∧
 ((¬f 45 → ¬f 109 → ¬(44 ∉ w) → False)) ∧
 ((c 22 7 → ¬c 23 7 → False)) ∧
 (((44 ∉ w) → c 22 6 → ¬c 23 7 → False)) ∧
 ((c 23 7 → ¬c 24 7 → False)) ∧
 ((¬f 50 → ¬f 114 → ¬(49 ∉ w) → False)) ∧
 ((c 24 7 → ¬c 25 7 → False)) ∧
 (((49 ∉ w) → c 24 7 → ¬c 25 8 → False)) ∧
 ((¬f 51 → ¬f 115 → ¬(50 ∉ w) → False)) ∧
 ((c 25 8 → ¬c 26 8 → False)) ∧
 (((50 ∉ w) → c 25 7 → ¬c 26 8 → False)) ∧
 (((50 ∉ w) → c 25 8 → ¬c 26 9 → False)) ∧
 ((¬f 53 → ¬f 117 → ¬(52 ∉ w) → False)) ∧
 ((c 26 9 → ¬c 27 9 → False)) ∧
 (((52 ∉ w) → c 26 8 → ¬c 27 9 → False)) ∧
 (((52 ∉ w) → c 26 9 → ¬c 27 10 → False)) ∧
 ((c 27 9 → ¬c 28 9 → False)) ∧
 ((c 27 10 → ¬c 28 10 → False)) ∧
 ((¬f 57 → ¬f 121 → ¬(56 ∉ w) → False)) ∧
 ((c 28 10 → ¬c 29 10 → False)) ∧
 (((56 ∉ w) → c 28 9 → ¬c 29 10 → False)) ∧
 ((c 29 10 → ¬c 30 10 → False)) ∧
 ((c 30 10 → ¬c 31 10 → False)) ∧
 ((c 31 10 → ¬c 32 10 → False)) ∧
 (c 32 10 → False) := by
  intro z w d h
  let f:= fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge:= h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d:= h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False:= by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩:= ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩:= hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq:= si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩:= ha
    obtain ⟨v,bv,sv⟩:= hb
    obtain ⟨t,ct,st⟩:= hc
    have u1:= next a (by simp) u au su
    have v1:= next b (by simp) v bv sv
    have t1:= next c (by simp) t ct st
    have uv : u ≠ v:= by intro e; subst v; omega
    have ut : u ≠ t:= by intro e; subst t; omega
    have vt : v ≠ t:= by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w:= by
    intro mem
    obtain ⟨i,t⟩:= (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x:= by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg:= h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat):= [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat):= (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat):= adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay:= budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False:= by
    have q:= pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne:= Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1:= by
      have t:= cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have q:= tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e:= ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j:= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0:= by
      have t:= cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w:= by
      intro m
      obtain ⟨j,e⟩:= (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q:= strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e:= ok.2.2
    simp [trim] at q
    simp at e
    omega
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1):= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : track.take 32 = (List.range 64).filter odd:= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val:= by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val:= by decide +kernel
    let col:= fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i):= by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v:= flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)):= by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0):= run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False:= by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩:= ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d:= by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩:= a
    obtain ⟨j,xj,sj⟩:= b
    have ei : (z i).2.val = x:= by omega
    have ej : (z j).2.val = x:= by omega
    have ne : (z i).1 ≠ (z j).1:= by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False:= by
    have inc : [0,12,48,7,x,y,r] ⊆ d:= by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact doubleAt _ ok.1 a u
      · exact doubleAt _ ok.2.1 b v
      · exact doubleAt _ ok.2.2.1 e q
    have len : 7 ≤ d.length:= List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (off : ¬ f (x.val+65)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1 ≠ (z 0).1:= fun e => side (mainSide.trans e.symm)
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+65 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_neg sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) (nm : ¬f (m.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have sideSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) (nm : ¬f (m.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  let near:= fun x y : Nat => ((x-1)/64 ≠ (y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ ((x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true)
  have square (a b c e : Nat) (ok : a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧ e ≤ 128 ∧
      (a-1)%64 ≠ (e-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧ near a b ∧ near a c ∧ near b e ∧ near c e)
      (ha : f a) (hb : f b) (hc : f c) (he : f e) : False:= by
    obtain ⟨ba,bb,bc,be,ae,bd,ab,ac,bt,ct⟩:= ok
    simp only [f,if_pos ba,if_pos bb,if_pos bc,if_pos be] at ha hb hc he
    obtain ⟨i,ei,si⟩:= ha
    obtain ⟨j,ej,sj⟩:= hb
    obtain ⟨k,ek,sk⟩:= hc
    obtain ⟨l,el,sl⟩:= he
    have step (x y : Nat) (i j : Fin 52) (q : near x y) (xi : (z i).2.val=(x-1)%64) (xj : (z j).2.val=(y-1)%64)
        (ui : (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(x-1)/64)
        (uj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases q with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans xj.symm))⟩
        intro t; rw [t] at ui; exact ne (ui.symm.trans uj)
      left
      refine ⟨?_,by rw [xi,xj]; exact r⟩
      have eq:= ui.trans (e.trans uj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    have t1:= step a b i j ab ei ej si sj
    have t2:= step a c i k ac ei ek si sk
    have t3:= step b e j l bt ej el sj sl
    have t4:= step c e k l ct ek el sk sl
    have d1 : i ≠ l:= by intro eq; subst l; omega
    have d2 : j ≠ k:= by intro eq; subst k; omega
    omega
  have p50 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False):= by
    intro n2 n3 n5 n9 n17 n33 n129
    have n1:= basePin 0 (by simp) (by decide)
    have r:= n1
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n129 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n129 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (0 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p144 : (f 3 → f 7 → f 11 → False):= fun t3 t7 t11 => upper 3 1 7 11 (by decide) t3 (basePin 0 (by simp) (by decide)) t7 t11
  have p318 : (f 6 → f 14 → f 22 → False):= fun t6 t14 t22 => upper 6 8 14 22 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t22
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p359 : (f 3 → f 7 → f 23 → False):= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have p362 : (f 7 → f 15 → f 23 → False):= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p449 : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
    intro n4 n6 n7 n16 n24 n40 n136
    have n8:= basePin 7 (by simp) (by decide)
    have r:= n8
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n136 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n136 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (7 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p537 : (f 10 → f 12 → f 14 → f 42 → False):= fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p544 : (f 10 → f 12 → f 42 → f 74 → False):= fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p583 : (f 11 → f 12 → f 15 → f 43 → False):= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p586 : (f 3 → f 11 → f 12 → f 43 → False):= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have p684 : (f 136 → f 140 → False):= exclude 7 11 (by decide +kernel)
  have p699 : (f 14 → f 29 → False):= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False):= fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False):= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have p727 : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
    intro n5 n9 n14 n15 n29 n45 n141
    have n13:= basePin 12 (by simp) (by decide)
    have r:= n13
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n141 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n141 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p731 : (f 14 → f 78 → False):= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have p738 : (f 129 → f 141 → False):= exclude 0 12 (by decide +kernel)
  have p858 : (f 12 → f 15 → f 16 → False):= fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have p868 : (f 12 → f 14 → f 16 → False):= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have p1144 : (f 140 → f 148 → False):= exclude 11 19 (by decide +kernel)
  have p1151 : (f 21 → f 22 → f 23 → f 53 → False):= fun t21 t22 t23 t53 => upper 21 22 23 53 (by decide) t21 t22 t23 t53
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1325 : (f 148 → f 151 → False):= exclude 19 22 (by decide +kernel)
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1587 : (f 12 → f 20 → f 26 → f 28 → False):= fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False):= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1638 : (f 29 → f 30 → f 61 → False):= fun t29 t30 t61 => upper 29 13 30 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t61
  have p1689 : (f 22 → f 29 → f 30 → f 32 → False):= fun t22 t29 t30 t32 => upper 30 22 29 32 (by decide) t30 t22 t29 t32
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False):= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1811 : (f 30 → f 31 → f 32 → f 96 → False):= fun t30 t31 t32 t96 => upper 32 30 31 96 (by decide) t32 t30 t31 t96
  have p1815 : (f 28 → f 31 → f 32 → f 96 → False):= fun t28 t31 t32 t96 => upper 32 28 31 96 (by decide) t32 t28 t31 t96
  have p1825 : (f 28 → f 30 → f 32 → f 96 → False):= fun t28 t30 t32 t96 => upper 32 28 30 96 (by decide) t32 t28 t30 t96
  have p1831 : (f 30 → f 32 → f 64 → f 96 → False):= fun t30 t32 t64 t96 => upper 32 30 64 96 (by decide) t32 t30 t64 t96
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1859 : (f 148 → f 160 → False):= exclude 19 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1984 : (f 34 → f 38 → f 42 → f 46 → False):= square 34 38 42 46 (by unfold near; decide)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n100 n164 => lowFive 35 3 33 34 39 43 51 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n44
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have p2126 : (f 136 → f 164 → False):= exclude 7 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False):= exclude 21 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2273 : (f 160 → f 166 → False):= exclude 31 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2329 : (f 140 → f 167 → False):= exclude 11 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2369 : (f 36 → f 40 → f 48 → False):= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have p2371 : (f 36 → f 40 → f 56 → False):= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2592 : (f 43 → f 47 → f 59 → f 63 → False):= square 43 47 59 63 (by unfold near; decide)
  have p2600 : (f 140 → f 171 → False):= exclude 11 42 (by decide +kernel)
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False):= fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2640 : (f 12 → f 42 → f 44 → f 108 → False):= fun t12 t42 t44 t108 => upper 44 12 42 108 (by decide) t44 t12 t42 t108
  have p2757 : (f 38 → f 42 → f 45 → f 46 → False):= fun t38 t42 t45 t46 => upper 46 38 42 45 (by decide) t46 t38 t42 t45
  have p2767 : (f 38 → f 42 → f 46 → f 48 → False):= fun t38 t42 t46 t48 => upper 46 38 42 48 (by decide) t46 t38 t42 t48
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2778 : (f 14 → f 38 → f 42 → f 46 → False):= fun t14 t38 t42 t46 => upper 46 14 38 42 (by decide) t46 t14 t38 t42
  have p2779 : (f 38 → f 42 → f 46 → f 110 → False):= fun t38 t42 t46 t110 => upper 46 38 42 110 (by decide) t46 t38 t42 t110
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2851 : (f 39 → f 47 → f 63 → f 111 → False):= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have p2935 : (f 140 → f 176 → False):= exclude 11 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2957 : (f 50 → f 51 → False):= fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False):= fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False):= fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False):= fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False):= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False):= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2994 : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False):= by
    intro n17 n33 n50 n51 n53 n57 n177
    have n49:= basePin 48 (by simp) (by decide)
    have r:= n49
    change ∃ i, (z i).2.val=48 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n177 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n177 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (48 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (48 ^^^ q.val) = true →
            q.val=16 ∨ q.val=32 ∨ q.val=49 ∨ q.val=50 ∨ q.val=52 ∨ q.val=56:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3005 : (f 129 → f 177 → False):= exclude 0 48 (by decide +kernel)
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False):= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False):= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False):= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False):= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False):= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False):= square 55 56 63 64 (by unfold near; decide)
  have p3472 : (f 55 → f 56 → f 64 → f 120 → False):= fun t55 t56 t64 t120 => upper 56 55 64 120 (by decide) t56 t55 t64 t120
  have p3482 : (f 54 → f 56 → f 64 → f 120 → False):= fun t54 t56 t64 t120 => upper 56 54 64 120 (by decide) t56 t54 t64 t120
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have p3509 : (f 140 → f 184 → False):= exclude 11 55 (by decide +kernel)
  have p3514 : (f 150 → f 184 → False):= exclude 21 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False):= exclude 35 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3709 : (f 43 → f 59 → f 63 → f 123 → False):= fun t43 t59 t63 t123 => upper 59 43 63 123 (by decide) t59 t43 t63 t123
  have p3710 : (f 27 → f 59 → f 63 → f 123 → False):= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3775 : (f 52 → f 58 → f 60 → f 124 → False):= fun t52 t58 t60 t124 => upper 60 52 58 124 (by decide) t60 t52 t58 t124
  have p3787 : (f 28 → f 52 → f 60 → f 124 → False):= fun t28 t52 t60 t124 => upper 60 28 52 124 (by decide) t60 t28 t52 t124
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have p4011 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have p4013 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 30 54 58 60 63 46 (by decide +kernel) n63 n127 n191 n31 n55 n59 n61 n64
  have p4020 : (f 136 → f 191 → False):= exclude 7 62 (by decide +kernel)
  have p4022 : (f 140 → f 191 → False):= exclude 11 62 (by decide +kernel)
  have p4032 : (f 160 → f 191 → False):= exclude 31 62 (by decide +kernel)
  have p4034 : (f 164 → f 191 → False):= exclude 35 62 (by decide +kernel)
  have p4040 : (f 176 → f 191 → False):= exclude 47 62 (by decide +kernel)
  have p4049 : (f 56 → f 62 → f 63 → f 64 → False):= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False):= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False):= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False):= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4614 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False):= fun n10 n66 n73 n74 n76 n78 n106 => sideFive 9 1 8 11 13 41 25 (by decide +kernel) n74 n10 n66 n73 n76 n78 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False):= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4729 : (f 78 → f 93 → False):= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have p4739 : (f 79 → f 93 → False):= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4757 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
    intro n69 n73 n78 n79 n93 n109
    have n77:= alt 12 (by simp) (by decide)
    have r:= n77
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False):= fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5358 : (¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False):= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False):= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5952 : (¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6120 : (f 75 → f 107 → f 111 → f 123 → False):= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6134 : (f 107 → f 108 → f 111 → f 112 → False):= square 107 108 111 112 (by unfold near; decide)
  have p6135 : (f 107 → f 108 → f 123 → f 124 → False):= square 107 108 123 124 (by unfold near; decide)
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6183 : (f 109 → f 110 → f 111 → False):= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False):= fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False):= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False):= fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False):= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False):= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False):= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6273 : (f 103 → f 107 → f 111 → f 112 → False):= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False):= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False):= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6276 : (f 47 → f 107 → f 111 → f 112 → False):= fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False):= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6279 : (f 47 → f 103 → f 111 → f 112 → False):= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False):= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have p6366 : (f 97 → f 114 → False):= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False):= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False):= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False):= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False):= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False):= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False):= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False):= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False):= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False):= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6657 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False):= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False):= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6770 : (f 58 → f 122 → f 124 → f 126 → False):= fun t58 t122 t124 t126 => upper 122 58 124 126 (by decide) t122 t58 t124 t126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False):= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6839 : (f 116 → f 122 → f 123 → f 124 → False):= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6949 : (f 94 → f 118 → f 122 → f 126 → False):= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have p6951 : (f 94 → f 110 → f 122 → f 126 → False):= fun t94 t110 t122 t126 => upper 126 94 110 122 (by decide) t126 t94 t110 t122
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6963 : (¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n110 n118 n122 n125 n126 n128 => sideFive 61 45 53 57 60 63 29 (by decide +kernel) n126 n62 n110 n118 n122 n125 n128
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7022 : (f 120 → f 124 → f 126 → f 128 → False):= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have p8981 : (f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False):= triple 11 31 35 (by decide +kernel)
  have p8987 : (f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False):= triple 11 31 42 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False):= triple 11 31 47 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9057 : (f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False):= triple 11 35 47 (by decide +kernel)
  have p9216 : (f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False):= triple 11 47 55 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False):= triple 11 47 59 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14807 : (f 32 → f 36 → f 56 → f 96 → f 100 → f 120 → False):= triple 31 35 55 (by decide +kernel)
  have p17195 : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17197 : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17308 : (¬f 38 → f 97 → ¬f 102 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p17343 : (¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False):= pair 38 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have p18111 : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have p18155 : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18199 : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18518 : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have p18606 : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have p18627 : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have p18650 : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have p18671 : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have p18692 : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have p18713 : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have p18715 : c 32 10 → False:= tooMany
  exact ⟨p50,p144,p318,p321,p359,p362,p365,p449,p537,p540,p542,p544,p583,p585,p586,p588,p589,p621,p668,p669,p684,p699,p709,p720,p727,p731,p738,p858,p868,p878,p879,p884,p985,p997,p1035,p1057,p1126,p1127,p1144,p1151,p1245,p1247,p1304,p1325,p1543,p1573,p1574,p1577,p1583,p1584,p1587,p1593,p1638,p1689,p1703,p1705,p1754,p1757,p1773,p1811,p1815,p1825,p1831,p1848,p1855,p1859,p1953,p1957,p1958,p1984,p2011,p2016,p2110,p2111,p2114,p2116,p2126,p2128,p2132,p2133,p2138,p2245,p2273,p2275,p2312,p2329,p2341,p2360,p2369,p2371,p2514,p2592,p2600,p2619,p2636,p2640,p2757,p2767,p2770,p2777,p2778,p2779,p2824,p2825,p2827,p2828,p2832,p2844,p2848,p2851,p2928,p2935,p2947,p2957,p2961,p2964,p2971,p2974,p2980,p2994,p3005,p3199,p3201,p3202,p3203,p3204,p3205,p3340,p3342,p3398,p3399,p3400,p3420,p3422,p3431,p3472,p3482,p3499,p3502,p3509,p3514,p3521,p3522,p3635,p3686,p3709,p3710,p3714,p3775,p3787,p4010,p4011,p4013,p4020,p4022,p4032,p4034,p4040,p4049,p4051,p4055,p4057,p4058,p4060,p4068,p4076,p4614,p4615,p4635,p4663,p4720,p4729,p4739,p4757,p4770,p4771,p4776,p4964,p4970,p4985,p5002,p5032,p5271,p5358,p5393,p5497,p5500,p5504,p5512,p5513,p5514,p5517,p5519,p5540,p5545,p5546,p5547,p5637,p5647,p5653,p5656,p5659,p5811,p5812,p5813,p5814,p5904,p5905,p5906,p5949,p5950,p5951,p5952,p6087,p6120,p6129,p6131,p6132,p6134,p6135,p6143,p6153,p6159,p6162,p6165,p6168,p6183,p6227,p6241,p6244,p6247,p6248,p6268,p6269,p6270,p6273,p6274,p6275,p6276,p6277,p6278,p6279,p6281,p6346,p6347,p6348,p6352,p6366,p6376,p6382,p6385,p6516,p6517,p6518,p6522,p6523,p6524,p6529,p6598,p6599,p6600,p6631,p6634,p6636,p6657,p6768,p6769,p6770,p6801,p6802,p6807,p6808,p6839,p6873,p6874,p6876,p6877,p6949,p6951,p6958,p6962,p6963,p7001,p7003,p7022,p8981,p8987,p8991,p8998,p9057,p9216,p9219,p14803,p14807,p17195,p17197,p17224,p17240,p17255,p17269,p17282,p17306,p17308,p17310,p17312,p17314,p17324,p17343,p18043,p18045,p18064,p18068,p18085,p18091,p18111,p18127,p18135,p18155,p18169,p18176,p18179,p18190,p18197,p18199,p18200,p18202,p18211,p18221,p18223,p18225,p18241,p18243,p18245,p18262,p18264,p18266,p18283,p18285,p18287,p18304,p18306,p18308,p18325,p18327,p18329,p18337,p18348,p18349,p18350,p18351,p18369,p18371,p18390,p18392,p18411,p18413,p18432,p18434,p18453,p18455,p18474,p18476,p18495,p18497,p18505,p18518,p18519,p18539,p18547,p18560,p18563,p18568,p18583,p18584,p18586,p18589,p18606,p18607,p18609,p18627,p18629,p18631,p18650,p18651,p18671,p18692,p18713,p18715⟩
set_option maxHeartbeats 64000000 in
theorem replayCorrect :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  ∀ {f : Nat → Bool} {x y : Nat}, Sat f x → Sat f y → ∀ k : Nat, Sat f (merge x y k) := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  change ∀ {f : Nat → Bool} {x y : Nat}, Sat f x → Sat f y → ∀ k : Nat, Sat f (merge x y k)
  intro f x y a b k
  obtain ⟨i,h,e⟩:= a
  obtain ⟨j,g,d⟩:= b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
theorem replayRefute :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  ∀ {f : Nat → Bool}, Sat f 0 → False := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  change ∀ {f : Nat → Bool}, Sat f 0 → False
  intro f h
  obtain ⟨i,a,_⟩:= h
  simp at a
set_option maxHeartbeats 64000000 in
theorem replayGrow :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  ∀ {f : Nat → Prop} (x : Nat) {m : Nat}, (Reject f x → Holds f m) → Holds f (2^x ||| m) := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  change ∀ {f : Nat → Prop} (x : Nat) {m : Nat}, (Reject f x → Holds f m) → Holds f (2^x ||| m)
  intro f x m h
  by_cases a : Reject f x
  · obtain ⟨i,t,b⟩:= h a
    exact ⟨i,by simp [Nat.testBit_or,t],b⟩
  refine ⟨x,by simp [Nat.testBit_or],?_⟩
  unfold Reject at a
  split at a
  · rename_i e
    rw [e]
    exact @decide_eq_true (f (x/2)) (Classical.propDecidable _) (Classical.byContradiction a)
  · rename_i e
    have eq:= Bool.eq_false_iff.mpr e
    rw [eq]
    exact @decide_eq_false (f (x/2)) (Classical.propDecidable _) a
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem covered :
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  have correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k):= @replayCorrect f x y a b k
  have refute {f : Nat → Bool} (h : Sat f 0) : False:= @replayRefute f h
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  have grow {f : Nat → Prop} (x : Nat) {m : Nat} (h : Reject f x → Holds f m) : Holds f (2^x ||| m):= @replayGrow f x m h
  have R {f : Nat → Prop} {x y : Nat} (a : Holds f x) (b : Holds f y) (k : Nat) : Holds f (merge x y k):= @correct (fun n => @decide (f n) (Classical.propDecidable _)) x y a b k
  have finish {f : Nat → Prop} (h : Holds f 0) : False:= @refute (fun n => @decide (f n) (Classical.propDecidable _)) h
  have L2 (f : Nat → Prop) (a0 a1 : Nat) (h : Reject f a0 → Reject f a1 → False) : Holds f (2^a0 ||| (2^a1 ||| (0))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => False.elim (h u0 u1)))
  have L3 (f : Nat → Prop) (a0 a1 a2 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (0)))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => False.elim (h u0 u1 u2))))
  have L4 (f : Nat → Prop) (a0 a1 a2 a3 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (0))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => False.elim (h u0 u1 u2 u3)))))
  have L5 (f : Nat → Prop) (a0 a1 a2 a3 a4 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (0)))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => False.elim (h u0 u1 u2 u3 u4))))))
  have L6 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (0))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => False.elim (h u0 u1 u2 u3 u4 u5)))))))
  have L7 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (0)))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => False.elim (h u0 u1 u2 u3 u4 u5 u6))))))))
  have L8 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → Reject f a7 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (2^a7 ||| (0))))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => grow a7 (fun u7 => False.elim (h u0 u1 u2 u3 u4 u5 u6 u7)))))))))
  intro z w d h
  let f:= fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge:= h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d:= h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False:= by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩:= ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩:= hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq:= si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩:= ha
    obtain ⟨v,bv,sv⟩:= hb
    obtain ⟨t,ct,st⟩:= hc
    have u1:= next a (by simp) u au su
    have v1:= next b (by simp) v bv sv
    have t1:= next c (by simp) t ct st
    have uv : u ≠ v:= by intro e; subst v; omega
    have ut : u ≠ t:= by intro e; subst t; omega
    have vt : v ≠ t:= by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w:= by
    intro mem
    obtain ⟨i,t⟩:= (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x:= by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg:= h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat):= [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat):= (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat):= adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay:= budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False:= by
    have q:= pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne:= Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1:= by
      have t:= cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have q:= tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e:= ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j:= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0:= by
      have t:= cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w:= by
      intro m
      obtain ⟨j,e⟩:= (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q:= strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e:= ok.2.2
    simp [trim] at q
    simp at e
    omega
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1):= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : track.take 32 = (List.range 64).filter odd:= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val:= by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val:= by decide +kernel
    let col:= fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i):= by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v:= flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)):= by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0):= run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False:= by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩:= ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d:= by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩:= a
    obtain ⟨j,xj,sj⟩:= b
    have ei : (z i).2.val = x:= by omega
    have ej : (z j).2.val = x:= by omega
    have ne : (z i).1 ≠ (z j).1:= by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False:= by
    have inc : [0,12,48,7,x,y,r] ⊆ d:= by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact doubleAt _ ok.1 a u
      · exact doubleAt _ ok.2.1 b v
      · exact doubleAt _ ok.2.2.1 e q
    have len : 7 ≤ d.length:= List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have apart (x y : Nat) (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false:= by
    obtain ⟨i,j,ij,xi,xj,si⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
    obtain ⟨k,l,kl,yk,yl,sk⟩:= (h.2.2.2.2.2.2.2.2.1 y).mp hy
    apply Classical.byContradiction
    intro bad
    have near : adjacent x y = true:= by cases e : adjacent x y; exact (bad e).elim; rfl
    have ne : x ≠ y:= by intro eq; rw [eq] at near; simp [adjacent] at near
    have diff : i.val ≠ k.val:= by
      intro e
      have : i = k:= Fin.ext e
      subst k
      exact ne (xi.symm.trans yk)
    by_cases same : (z i).1 = (z k).1
    · have a:= (edge i k).mp (.inl ⟨same,by rw [xi,yk]; exact near⟩)
      have b:= (edge j l).mp (.inl ⟨by revert si sk same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xj,yl]; exact near⟩)
      have dk : j.val ≠ k.val:= by
        intro e
        have : j = k:= Fin.ext e
        subst k
        exact ne (xj.symm.trans yk)
      have dl : i.val ≠ l.val:= by
        intro e
        have : i = l:= Fin.ext e
        subst l
        exact ne (xi.symm.trans yl)
      omega
    have a:= (edge i l).mp (.inl ⟨by revert sk same; cases (z i).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xi,yl]; exact near⟩)
    have b:= (edge j k).mp (.inl ⟨by revert si same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> decide,by rw [xj,yk]; exact near⟩)
    omega
  have extras (m : Nat) (bound : m < 64) (none : ∀ x ∈ ([9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63] : List Nat), x ≠ m → x ∉ d) : False:= by
    have inc : d ⊆ [0,12,48,7,m]:= by
      intro x hx
      have lt : x < 64:= by
        obtain ⟨i,_,_,xi,_⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
        rw [← xi]; exact (z i).2.isLt
      have table : ∀ u : Fin 64, adjacent u.val 0 = false → adjacent u.val 12 = false → adjacent u.val 48 = false → adjacent u.val 7 = false →
          u.val ∈ [0,12,48,7] ∨ u.val ∈ [9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]:= by decide +kernel
      rcases table ⟨x,lt⟩ (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) with old|new
      · exact List.mem_append_left [m] old
      by_cases e : x = m
      · simp [e]
      exact (none _ new e hx).elim
    have len : d.length ≤ 5:= List.Nodup.length_le_of_subset h.2.2.2.2.1 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 6 ≤ 5) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have cross0 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have cross1 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have lowFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (off : ¬ f (x.val+65)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1 ≠ (z 0).1:= fun e => side (mainSide.trans e.symm)
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+65 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_neg sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) (nm : ¬f (m.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have sideSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) (nm : ¬f (m.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  let near:= fun x y : Nat => ((x-1)/64 ≠ (y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ ((x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true)
  have square (a b c e : Nat) (ok : a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧ e ≤ 128 ∧
      (a-1)%64 ≠ (e-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧ near a b ∧ near a c ∧ near b e ∧ near c e)
      (ha : f a) (hb : f b) (hc : f c) (he : f e) : False:= by
    obtain ⟨ba,bb,bc,be,ae,bd,ab,ac,bt,ct⟩:= ok
    simp only [f,if_pos ba,if_pos bb,if_pos bc,if_pos be] at ha hb hc he
    obtain ⟨i,ei,si⟩:= ha
    obtain ⟨j,ej,sj⟩:= hb
    obtain ⟨k,ek,sk⟩:= hc
    obtain ⟨l,el,sl⟩:= he
    have step (x y : Nat) (i j : Fin 52) (q : near x y) (xi : (z i).2.val=(x-1)%64) (xj : (z j).2.val=(y-1)%64)
        (ui : (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(x-1)/64)
        (uj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases q with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans xj.symm))⟩
        intro t; rw [t] at ui; exact ne (ui.symm.trans uj)
      left
      refine ⟨?_,by rw [xi,xj]; exact r⟩
      have eq:= ui.trans (e.trans uj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    have t1:= step a b i j ab ei ej si sj
    have t2:= step a c i k ac ei ek si sk
    have t3:= step b e j l bt ej el sj sl
    have t4:= step c e k l ct ek el sk sl
    have d1 : i ≠ l:= by intro eq; subst l; omega
    have d2 : j ≠ k:= by intro eq; subst k; omega
    omega
  obtain ⟨p50,p144,p318,p321,p359,p362,p365,p449,p537,p540,p542,p544,p583,p585,p586,p588,p589,p621,p668,p669,p684,p699,p709,p720,p727,p731,p738,p858,p868,p878,p879,p884,p985,p997,p1035,p1057,p1126,p1127,p1144,p1151,p1245,p1247,p1304,p1325,p1543,p1573,p1574,p1577,p1583,p1584,p1587,p1593,p1638,p1689,p1703,p1705,p1754,p1757,p1773,p1811,p1815,p1825,p1831,p1848,p1855,p1859,p1953,p1957,p1958,p1984,p2011,p2016,p2110,p2111,p2114,p2116,p2126,p2128,p2132,p2133,p2138,p2245,p2273,p2275,p2312,p2329,p2341,p2360,p2369,p2371,p2514,p2592,p2600,p2619,p2636,p2640,p2757,p2767,p2770,p2777,p2778,p2779,p2824,p2825,p2827,p2828,p2832,p2844,p2848,p2851,p2928,p2935,p2947,p2957,p2961,p2964,p2971,p2974,p2980,p2994,p3005,p3199,p3201,p3202,p3203,p3204,p3205,p3340,p3342,p3398,p3399,p3400,p3420,p3422,p3431,p3472,p3482,p3499,p3502,p3509,p3514,p3521,p3522,p3635,p3686,p3709,p3710,p3714,p3775,p3787,p4010,p4011,p4013,p4020,p4022,p4032,p4034,p4040,p4049,p4051,p4055,p4057,p4058,p4060,p4068,p4076,p4614,p4615,p4635,p4663,p4720,p4729,p4739,p4757,p4770,p4771,p4776,p4964,p4970,p4985,p5002,p5032,p5271,p5358,p5393,p5497,p5500,p5504,p5512,p5513,p5514,p5517,p5519,p5540,p5545,p5546,p5547,p5637,p5647,p5653,p5656,p5659,p5811,p5812,p5813,p5814,p5904,p5905,p5906,p5949,p5950,p5951,p5952,p6087,p6120,p6129,p6131,p6132,p6134,p6135,p6143,p6153,p6159,p6162,p6165,p6168,p6183,p6227,p6241,p6244,p6247,p6248,p6268,p6269,p6270,p6273,p6274,p6275,p6276,p6277,p6278,p6279,p6281,p6346,p6347,p6348,p6352,p6366,p6376,p6382,p6385,p6516,p6517,p6518,p6522,p6523,p6524,p6529,p6598,p6599,p6600,p6631,p6634,p6636,p6657,p6768,p6769,p6770,p6801,p6802,p6807,p6808,p6839,p6873,p6874,p6876,p6877,p6949,p6951,p6958,p6962,p6963,p7001,p7003,p7022,p8981,p8987,p8991,p8998,p9057,p9216,p9219,p14803,p14807,p17195,p17197,p17224,p17240,p17255,p17269,p17282,p17306,p17308,p17310,p17312,p17314,p17324,p17343,p18043,p18045,p18064,p18068,p18085,p18091,p18111,p18127,p18135,p18155,p18169,p18176,p18179,p18190,p18197,p18199,p18200,p18202,p18211,p18221,p18223,p18225,p18241,p18243,p18245,p18262,p18264,p18266,p18283,p18285,p18287,p18304,p18306,p18308,p18325,p18327,p18329,p18337,p18348,p18349,p18350,p18351,p18369,p18371,p18390,p18392,p18411,p18413,p18432,p18434,p18453,p18455,p18474,p18476,p18495,p18497,p18505,p18518,p18519,p18539,p18547,p18560,p18563,p18568,p18583,p18584,p18586,p18589,p18606,p18607,p18609,p18627,p18629,p18631,p18650,p18651,p18671,p18692,p18713,p18715⟩ := sharedRootFacts z w d h
  let g := f
  have resultA : ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
    have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
    have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
    have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
    have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
    have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
    have p398 : (f 7 → f 71 → False):= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
    have p416 : (f 4 → f 7 → False):= fun t4 t7 => upper 8 4 7 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t7 (alt 7 (by simp) (by decide))
    have p431 : (f 6 → f 24 → False):= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
    have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
    have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
    have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
    have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
    have p671 : (¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n10 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 9 10 15 27 43 3 (by decide +kernel) n12 n76 n140 n10 n11 n16 n28 n44
    have p734 : (f 15 → f 79 → False):= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
    have p737 : (f 45 → f 109 → False):= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
    have p813 : (f 7 → f 11 → f 15 → False):= fun t7 t11 t15 => upper 15 7 11 13 (by decide) t15 t7 t11 (basePin 12 (by simp) (by decide))
    have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
    have p995 : (f 2 → f 18 → f 22 → f 26 → False):= fun t2 t18 t22 t26 => upper 18 2 22 26 (by decide) t18 t2 t22 t26
    have p1055 : (f 3 → f 19 → f 23 → f 27 → False):= fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
    have p1056 : (f 19 → f 23 → f 27 → f 51 → False):= fun t19 t23 t27 t51 => upper 19 23 27 51 (by decide) t19 t23 t27 t51
    have p1149 : (f 21 → f 22 → f 23 → f 29 → False):= fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
    have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
    have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
    have p1321 : (f 140 → f 151 → False):= exclude 11 22 (by decide +kernel)
    have p1329 : (f 22 → f 23 → f 24 → False):= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
    have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
    have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
    have p1343 : (f 20 → f 22 → f 24 → False):= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
    have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
    have p1349 : (f 22 → f 24 → f 56 → False):= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
    have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
    have p1355 : (f 20 → f 24 → f 56 → False):= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
    have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
    have p1566 : (f 151 → f 155 → False):= exclude 22 26 (by decide +kernel)
    have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
    have p1570 : (f 12 → f 26 → f 27 → f 28 → False):= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
    have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
    have p1588 : (f 20 → f 26 → f 28 → f 60 → False):= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
    have p1590 : (f 12 → f 26 → f 28 → f 60 → False):= fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
    have p1724 : (¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False):= fun n14 n22 n26 n29 n30 n62 n94 n158 => lowFive 29 13 21 25 28 61 31 (by decide +kernel) n30 n94 n158 n14 n22 n26 n29 n62
    have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
    have p1733 : (f 129 → f 158 → False):= exclude 0 29 (by decide +kernel)
    have p1780 : (f 23 → f 31 → f 63 → f 95 → False):= fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
    have p1790 : (f 31 → f 32 → f 95 → f 96 → False):= square 31 32 95 96 (by unfold near; decide)
    have p1821 : (f 31 → f 32 → f 64 → f 96 → False):= fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
    have p1837 : (f 28 → f 32 → f 64 → f 96 → False):= fun t28 t32 t64 t96 => upper 32 28 64 96 (by decide) t32 t28 t64 t96
    have p1840 : (f 24 → f 32 → f 64 → f 96 → False):= fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
    have p2175 : (¬f 5 → ¬f 33 → f 37 → ¬f 39 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
    have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n38 n45 n53 n101 n165 => lowFive 36 4 32 37 44 52 38 (by decide +kernel) n37 n101 n165 n5 n33 n38 n45 n53
    have p2198 : (f 141 → f 165 → False):= exclude 12 36 (by decide +kernel)
    have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n54 n102 n166 => lowFive 37 5 33 36 39 53 45 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n54
    have p2261 : (f 136 → f 166 → False):= exclude 7 37 (by decide +kernel)
    have p2263 : (f 140 → f 166 → False):= exclude 11 37 (by decide +kernel)
    have p2267 : (f 148 → f 166 → False):= exclude 19 37 (by decide +kernel)
    have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
    have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
    have p2409 : (f 41 → f 42 → f 43 → f 57 → False):= fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
    have p2532 : (f 140 → f 170 → False):= exclude 11 41 (by decide +kernel)
    have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
    have p2545 : (f 166 → f 170 → False):= exclude 37 41 (by decide +kernel)
    have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n59 n107 n171 => lowFive 42 10 34 40 43 58 46 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n59
    have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
    have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
    have p2704 : (f 45 → f 47 → f 61 → False):= fun t45 t47 t61 => upper 45 13 47 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t47 t61
    have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
    have p2834 : (f 39 → f 43 → f 45 → f 47 → False):= fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
    have p2862 : (f 47 → f 48 → f 111 → f 112 → False):= square 47 48 111 112 (by unfold near; decide)
    have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
    have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
    have p3200 : (f 20 → f 52 → f 56 → f 60 → False):= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
    have p3217 : (f 52 → f 56 → f 116 → f 120 → False):= square 52 56 116 120 (by unfold near; decide)
    have p3272 : (f 21 → f 37 → f 53 → False):= fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
    have p3361 : (f 54 → f 56 → f 118 → f 120 → False):= square 54 56 118 120 (by unfold near; decide)
    have p3488 : (f 52 → f 56 → f 64 → f 120 → False):= fun t52 t56 t64 t120 => upper 56 52 64 120 (by decide) t56 t52 t64 t120
    have p3702 : (f 27 → f 43 → f 57 → f 59 → False):= fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
    have p3765 : (f 52 → f 59 → f 60 → f 124 → False):= fun t52 t59 t60 t124 => upper 60 52 59 124 (by decide) t60 t52 t59 t124
    have p3781 : (f 52 → f 60 → f 64 → f 124 → False):= fun t52 t60 t64 t124 => upper 60 52 64 124 (by decide) t60 t52 t64 t124
    have p3784 : (f 28 → f 60 → f 64 → f 124 → False):= fun t28 t60 t64 t124 => upper 60 28 64 124 (by decide) t60 t28 t64 t124
    have p3847 : (f 53 → f 61 → f 63 → f 125 → False):= fun t53 t61 t63 t125 => upper 61 53 63 125 (by decide) t61 t53 t63 t125
    have p3850 : (f 29 → f 61 → f 63 → f 125 → False):= fun t29 t61 t63 t125 => upper 61 29 63 125 (by decide) t61 t29 t63 t125
    have p3915 : (f 30 → f 61 → f 62 → f 126 → False):= fun t30 t61 t62 t126 => upper 62 30 61 126 (by decide) t62 t30 t61 t126
    have p3990 : (f 47 → f 59 → f 61 → f 63 → False):= fun t47 t59 t61 t63 => upper 63 47 59 61 (by decide) t63 t47 t59 t61
    have p4027 : (f 150 → f 191 → False):= exclude 21 62 (by decide +kernel)
    have p4035 : (f 166 → f 191 → False):= exclude 37 62 (by decide +kernel)
    have p4059 : (f 56 → f 63 → f 64 → f 128 → False):= fun t56 t63 t64 t128 => upper 64 56 63 128 (by decide) t64 t56 t63 t128
    have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
    have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
    have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
    have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
    have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
    have p4319 : (¬f 4 → ¬f 66 → ¬f 67 → f 68 → ¬f 76 → ¬f 84 → ¬f 100 → False):= fun n4 n66 n67 n68 n76 n84 n100 => sideFive 3 1 2 11 19 35 7 (by decide +kernel) n68 n4 n66 n67 n76 n84 n100
    have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
    have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
    have p4486 : (f 68 → f 71 → False):= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
    have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
    have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
    have p4508 : (f 68 → f 104 → False):= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
    have p4519 : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
      intro n68 n70 n71 n80 n88 n104
      have n72:= alt 7 (by simp) (by decide)
      have r:= n72
      change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
      obtain ⟨i,xi,si⟩:= r
      have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
      have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
      have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
      have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
          z j = ((z 0).1, (7 : Fin 64)):= by
        rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
        · rw [xi] at near
          have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
          have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
              q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
          rcases table _ near with t|t|t|t|t|t
          · exact (n68 ⟨j,t,sj⟩).elim
          · exact (n70 ⟨j,t,sj⟩).elim
          · exact (n71 ⟨j,t,sj⟩).elim
          · exact (n80 ⟨j,t,sj⟩).elim
          · exact (n88 ⟨j,t,sj⟩).elim
          · exact (n104 ⟨j,t,sj⟩).elim

        have eq : (z j).1=(z 0).1:= by
          revert side diff
          cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
        exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
      have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
      have bad : i.val-1=i.val+1:= congrArg Fin.val eq
      omega
    have p4598 : (f 10 → f 74 → f 76 → f 90 → False):= fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
    have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
    have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
    have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
    have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
    have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
    have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
    have p4734 : (f 73 → f 79 → False):= fun t73 t79 => upper 77 13 73 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t73 t79
    have p4773 : (f 70 → f 78 → f 94 → False):= fun t70 t78 t94 => upper 78 70 77 94 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t94
    have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
    have p4828 : (f 71 → f 79 → f 95 → False):= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
    have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
    have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
    have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
    have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
    have p5005 : (f 19 → f 83 → f 84 → f 87 → False):= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
    have p5008 : (f 19 → f 83 → f 84 → f 91 → False):= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
    have p5047 : (f 68 → f 82 → f 83 → f 84 → False):= fun t68 t82 t83 t84 => upper 84 68 82 83 (by decide) t84 t68 t82 t83
    have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
    have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
    have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
    have p5163 : (f 70 → f 82 → f 86 → f 94 → False):= fun t70 t82 t86 t94 => upper 86 70 82 94 (by decide) t86 t70 t82 t94
    have p5177 : (¬f 22 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n82 n85 n86 n88 n94 n118 => sideFive 21 17 20 23 29 53 5 (by decide +kernel) n86 n22 n82 n85 n88 n94 n118
    have p5209 : (f 83 → f 87 → f 95 → f 119 → False):= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
    have p5210 : (f 23 → f 83 → f 87 → f 95 → False):= fun t23 t83 t87 t95 => upper 87 23 83 95 (by decide) t87 t23 t83 t95
    have p5211 : (f 71 → f 83 → f 87 → f 119 → False):= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
    have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
    have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
    have p5357 : (¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n89 n90 n92 n94 n122 => sideFive 25 9 24 27 29 57 17 (by decide +kernel) n90 n26 n74 n89 n92 n94 n122
    have p5381 : (f 89 → f 91 → f 95 → f 123 → False):= fun t89 t91 t95 t123 => upper 91 89 95 123 (by decide) t91 t89 t95 t123
    have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
    have p5390 : (f 83 → f 91 → f 95 → f 123 → False):= fun t83 t91 t95 t123 => upper 91 83 95 123 (by decide) t91 t83 t95 t123
    have p5394 : (f 27 → f 91 → f 95 → f 123 → False):= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
    have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
    have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
    have p5471 : (f 85 → f 93 → f 95 → False):= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
    have p5474 : (f 93 → f 95 → f 125 → False):= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
    have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
    have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
    have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
    have p5548 : (f 31 → f 91 → f 95 → f 96 → False):= fun t31 t91 t95 t96 => upper 95 31 91 96 (by decide) t95 t31 t91 t96
    have p5549 : (f 79 → f 87 → f 95 → f 96 → False):= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
    have p5551 : (f 31 → f 87 → f 95 → f 96 → False):= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
    have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
    have p5553 : (f 31 → f 79 → f 95 → f 96 → False):= fun t31 t79 t95 t96 => upper 95 31 79 96 (by decide) t95 t31 t79 t96
    have p5575 : (¬f 31 → ¬f 79 → ¬f 87 → ¬f 91 → ¬f 93 → f 95 → ¬f 127 → False):= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
    have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
    have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
    have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
    have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
    have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
    have p5897 : (f 70 → f 102 → f 110 → f 118 → False):= fun t70 t102 t110 t118 => upper 102 70 110 118 (by decide) t102 t70 t110 t118
    have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
    have p5946 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
    have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
    have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
    have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
    have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
    have p5987 : (f 104 → f 112 → f 120 → False):= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
    have p6077 : (f 42 → f 74 → f 106 → f 110 → False):= fun t42 t74 t106 t110 => upper 106 42 74 110 (by decide) t106 t42 t74 t110
    have p6081 : (f 42 → f 74 → f 106 → f 122 → False):= fun t42 t74 t106 t122 => upper 106 42 74 122 (by decide) t106 t42 t74 t122
    have p6088 : (¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n74 n98 n105 n106 n108 n110 n122 => sideSix 41 9 33 40 43 45 57 (by decide +kernel) n106 n74 n98 n105 n108 n110 n122
    have p6192 : (f 109 → f 110 → f 125 → False):= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
    have p6202 : (f 109 → f 111 → f 125 → False):= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
    have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False):= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
    have p6272 : (f 47 → f 109 → f 111 → f 112 → False):= fun t47 t109 t111 t112 => upper 111 47 109 112 (by decide) t111 t47 t109 t112
    have p6293 : (f 103 → f 107 → f 111 → f 127 → False):= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
    have p6303 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 127 → False):= fun n47 n79 n103 n107 n109 n111 n127 => sideFive 46 14 38 42 44 62 47 (by decide +kernel) n111 n47 n79 n103 n107 n109 n127
    have p6319 : (f 48 → f 108 → f 111 → f 112 → False):= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
    have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
    have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
    have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
    have p6617 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → False):= fun n54 n86 n102 n114 n117 n118 n120 => sideFive 53 21 37 49 52 55 61 (by decide +kernel) n118 n54 n86 n102 n114 n117 n120
    have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
    have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
    have p6662 : (¬f 55 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → ¬f 127 → False):= fun n55 n103 n115 n117 n119 n120 n127 => sideFive 54 38 50 52 55 62 22 (by decide +kernel) n119 n55 n103 n115 n117 n120 n127
    have p6665 : (f 116 → f 118 → f 119 → f 120 → False):= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
    have p6669 : (f 56 → f 118 → f 119 → f 120 → False):= fun t56 t118 t119 t120 => upper 120 56 118 119 (by decide) t120 t56 t118 t119
    have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
    have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
    have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
    have p6706 : (¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
    have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False):= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
    have p6915 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 127 → False):= fun n61 n93 n109 n117 n121 n125 n127 => sideFive 60 28 44 52 56 62 61 (by decide +kernel) n125 n61 n93 n109 n117 n121 n127
    have p6930 : (f 94 → f 122 → f 125 → f 126 → False):= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
    have p6933 : (f 94 → f 118 → f 125 → f 126 → False):= fun t94 t118 t125 t126 => upper 126 94 118 125 (by decide) t126 t94 t118 t125
    have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
    have p6954 : (f 94 → f 110 → f 118 → f 126 → False):= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
    have p6960 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
    have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
    have p7007 : (f 124 → f 126 → f 127 → f 128 → False):= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
    have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
    have p8702 : (f 12 → f 20 → f 43 → f 76 → f 84 → f 107 → False):= triple 11 19 42 (by decide +kernel)
    have p8789 : (f 12 → f 23 → f 32 → f 76 → f 87 → f 96 → False):= triple 11 22 31 (by decide +kernel)
    have p8983 : (f 12 → f 32 → f 38 → f 76 → f 96 → f 102 → False):= triple 11 31 37 (by decide +kernel)
    have p8984 : (f 12 → f 32 → f 39 → f 76 → f 96 → f 103 → False):= triple 11 31 38 (by decide +kernel)
    have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
    have p9110 : (f 12 → f 39 → f 43 → f 76 → f 103 → f 107 → False):= triple 11 38 42 (by decide +kernel)
    have p9629 : (f 18 → f 32 → f 61 → f 82 → f 96 → f 125 → False):= triple 17 31 60 (by decide +kernel)
    have p10784 : (f 20 → f 32 → f 60 → f 84 → f 96 → f 124 → False):= triple 19 31 59 (by decide +kernel)
    have p13111 : (f 26 → f 32 → f 56 → f 90 → f 96 → f 120 → False):= triple 25 31 55 (by decide +kernel)
    have p14812 : (f 32 → f 36 → f 62 → f 96 → f 100 → f 126 → False):= triple 31 35 61 (by decide +kernel)
    have p14846 : (f 32 → f 38 → f 56 → f 96 → f 102 → f 120 → False):= triple 31 37 55 (by decide +kernel)
    have p14851 : (f 32 → f 38 → f 62 → f 96 → f 102 → f 126 → False):= triple 31 37 61 (by decide +kernel)
    have p14868 : (f 32 → f 39 → f 61 → f 96 → f 103 → f 125 → False):= triple 31 38 60 (by decide +kernel)
    have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False):= triple 31 41 47 (by decide +kernel)
    have p14897 : (f 32 → f 42 → f 56 → f 96 → f 106 → f 120 → False):= triple 31 41 55 (by decide +kernel)
    have p14902 : (f 32 → f 42 → f 62 → f 96 → f 106 → f 126 → False):= triple 31 41 61 (by decide +kernel)
    have p14939 : (f 32 → f 46 → f 56 → f 96 → f 110 → f 120 → False):= triple 31 45 55 (by decide +kernel)
    have p14951 : (f 32 → f 47 → f 56 → f 96 → f 111 → f 120 → False):= triple 31 46 55 (by decide +kernel)
    have p14962 : (f 32 → f 48 → f 56 → f 96 → f 112 → f 120 → False):= triple 31 47 55 (by decide +kernel)
    have p14964 : (f 32 → f 48 → f 59 → f 96 → f 112 → f 123 → False):= triple 31 47 58 (by decide +kernel)
    have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False):= triple 31 47 59 (by decide +kernel)
    have p14967 : (f 32 → f 48 → f 62 → f 96 → f 112 → f 126 → False):= triple 31 47 61 (by decide +kernel)
    have p14997 : (f 32 → f 56 → f 58 → f 96 → f 120 → f 122 → False):= triple 31 55 57 (by decide +kernel)
    have p14998 : (f 32 → f 56 → f 59 → f 96 → f 120 → f 123 → False):= triple 31 55 58 (by decide +kernel)
    have p14999 : (f 32 → f 56 → f 60 → f 96 → f 120 → f 124 → False):= triple 31 55 59 (by decide +kernel)
    have p15000 : (f 32 → f 56 → f 61 → f 96 → f 120 → f 125 → False):= triple 31 55 60 (by decide +kernel)
    have p15001 : (f 32 → f 56 → f 62 → f 96 → f 120 → f 126 → False):= triple 31 55 61 (by decide +kernel)
    have p16017 : (f 38 → f 48 → f 56 → f 102 → f 112 → f 120 → False):= triple 37 47 55 (by decide +kernel)
    have p16426 : (f 42 → f 48 → f 56 → f 106 → f 112 → f 120 → False):= triple 41 47 55 (by decide +kernel)
    have p16429 : (f 42 → f 48 → f 60 → f 106 → f 112 → f 124 → False):= triple 41 47 59 (by decide +kernel)
    have p17074 : (f 5 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=4 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17076 : (f 69 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=4 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17139 : (f 9 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=8 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17141 : (f 73 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=8 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17171 : (¬f 12 → ¬f 76 → f 97 → False):= by
      intro lo hi hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
    have p17316 : (¬f 48 → f 97 → ¬f 112 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
    have p601053 : (¬f 4 → ¬f 32 → ¬f 40 → f 56 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 120 → f 124 → f 126 → ¬f 127 → False):= by
      intro h4 h32 h40 h56 h63 h64 h66 h67 h80 h88 h92 h96 h97 h112 h114 h120 h124 h126 h127
      have h55 : ¬f 55:= fun tmp => p3431 tmp h56 h63 h64
      have h62 : ¬f 62:= fun tmp => p4049 h56 tmp h63 h64
      have h48 : ¬f 48:= fun tmp => p4057 tmp h56 h63 h64
      have h128 : ¬f 128:= fun tmp => p4059 h56 h63 h64 tmp
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5618 h32 h80 h88 h92 tmp h96 h128)
      have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h93 : ¬f 93:= fun tmp => p5454 tmp h94 h95
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h86 : ¬f 86:= fun tmp => p5517 tmp h94 h96 h126
      have h78 : ¬f 78:= fun tmp => p5519 tmp h94 h96 h126
      have h30 : ¬f 30:= fun tmp => p5521 tmp h94 h96 h126
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h24 : ¬f 24:= fun tmp => p1349 h22 tmp h56
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v21:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
      have v246:= L2 F 13 141 p344
      have v167:= L3 F 15 47 79 p365
      have v134:= L2 F 15 143 p398
      have v124:= L3 F 21 25 85 (fun u0 u1 u2 => p542 u0 u1 h26 u2)
      have v155:= L3 F 21 85 149 (fun u0 u1 u2 => p554 u0 h26 u1 u2)
      have v111:= L4 F 23 25 55 87 p588
      have v264:= L4 F 23 25 55 151 p589
      have v110:= L7 F 20 22 25 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 h4 u0 u1 u2 u3 u4 u5 u6)
      have v397:= L2 F 37 41 (fun u0 u1 => p985 u0 u1 h22 h26)
      have v141:= L2 F 37 165 (fun u0 u1 => p997 u0 h22 h26 u1)
      have v170:= L4 F 39 47 55 167 p1057
      have v396:= L4 F 12 36 108 300 (fun u0 u1 u2 u3 => p1245 u0 u1 h22 h24 h30 u2 h86 u3)
      have v113:= L3 F 25 55 57 (fun u0 u1 u2 => p1570 u0 h26 u1 u2)
      have v13:= L4 F 69 73 77 85 p1953
      have v44:= L4 F 71 73 79 87 p2011
      have v242:= L6 F 68 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 h4 u0 u1 h40 u2 u3 u4 u5)
      have v48:= L6 F 70 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 h4 u0 u1 h40 u2 u3 u4 u5)
      have v260:= L6 F 68 70 73 88 200 328 (fun u0 u1 u2 u3 u4 u5 => p2114 h4 u0 u1 u2 h40 u3 u4 u5)
      have v77:= L2 F 281 329 p2128
      have v41:= L7 F 12 68 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 u6 => p2245 u0 u1 u2 h40 u3 u4 u5 u6)
      have v144:= L2 F 329 333 p2275
      have v249:= L6 F 14 70 79 94 206 334 (fun u0 u1 u2 u3 u4 u5 => p2312 u0 u1 u2 h40 u3 h55 u4 u5)
      have v70:= L2 F 329 335 p2341
      have v43:= L4 F 25 85 87 89 p2619
      have v19:= L4 F 25 73 85 89 p2636
      have v291:= L4 F 25 85 89 217 p2640
      have v337:= L4 F 77 85 93 221 p2779
      have v22:= L3 F 41 73 105 (fun u0 u1 u2 => p3202 u0 u1 u2 h56)
      have v163:= L3 F 73 105 233 (fun u0 u1 u2 => p3203 u0 u1 h56 u2)
      have v181:= L3 F 41 105 233 (fun u0 u1 u2 => p3204 u0 u1 h56 u2)
      have v15:= L2 F 77 109 (fun u0 u1 => p3340 h22 u0 u1 h56)
      have v45:= L2 F 109 237 (fun u0 u1 => p3342 h22 u0 h56 u1)
      have v4:= L3 F 104 108 368 (fun u0 u1 u2 => p3499 h24 h40 u0 u1 h55 h56 h120 u2)
      have v367:= L2 F 281 369 p3509
      have v60:= L2 F 301 369 p3514
      have v16:= L2 F 329 369 p3521
      have v56:= L2 F 333 369 p3522
      have v31:= L3 F 137 153 169 p4307
      have v84:= L3 F 137 153 201 p4308
      have v114:= L2 F 137 141 p4496
      have v333:= L2 F 141 209 p4502
      have v11:= L2 F 137 209 p4508
      have v154:= L3 F 20 149 212 (fun u0 u1 u2 => p4611 u0 h66 h73 u1 h78 h90 u2)
      have v175:= L4 F 151 153 183 215 p4635
      have v273:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
      have v85:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v7:= L2 F 158 218 (fun u0 u1 => p4757 h69 h73 h78 u0 h93 u1)
      have v311:= L2 F 151 159 (fun u0 u1 => p4825 u0 u1 h95)
      have v38:= L2 F 159 223 (fun u0 u1 => p4831 u0 h95 u1)
      have v140:= L2 F 36 165 (fun u0 u1 => p4985 u0 h66 h81 u1 h86 h90 h114)
      have v169:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v27:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v317:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v300:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v252:= L3 F 47 167 175 (fun u0 u1 u2 => p5210 u0 u1 u2 h95)
      have v274:= L3 F 55 151 183 (fun u0 u1 u2 => p5393 u0 u1 u2 h95)
      have v171:= L2 F 175 183 (fun u0 u1 => p5545 u0 u1 h95 h96)
      have v373:= L2 F 159 183 (fun u0 u1 => p5546 u0 u1 h95 h96)
      have v61:= L2 F 159 175 (fun u0 u1 => p5549 u0 u1 h95 h96)
      have v387:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
      have v82:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
      have v386:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
      have v205:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
      have v25:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
      have v209:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
      have v204:= L3 F 205 221 237 (fun u0 u1 u2 => p5910 u0 u1 u2 h126)
      have v68:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
      have v42:= L2 F 207 209 (fun u0 u1 => p5966 u0 u1 h112)
      have v18:= L2 F 205 209 (fun u0 u1 => p5976 u0 u1 h112)
      have v8:= L2 F 201 209 (fun u0 u1 => p5982 u0 u1 h112)
      have v208:= L4 F 85 149 213 221 p6077
      have v81:= L4 F 85 149 213 245 p6081
      have v247:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v174:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v318:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v65:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v103:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v47:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v1:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v200:= L3 F 219 221 223 p6183
      have v99:= L3 F 219 223 251 p6202
      have v347:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v53:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v26:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v116:= L2 F 93 221 (fun u0 u1 => p6248 u0 u1 h112 h126)
      have v50:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v37:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v287:= L3 F 95 219 223 (fun u0 u1 u2 => p6272 u0 u1 u2 h112)
      have v379:= L3 F 159 215 223 (fun u0 u1 u2 => p6275 u0 u1 u2 h112)
      have v97:= L3 F 159 207 223 (fun u0 u1 u2 => p6278 u0 u1 u2 h112)
      have v23:= L3 F 208 216 220 (fun u0 u1 u2 => p6346 h48 h80 u0 u1 u2 h112 h128)
      have v36:= L3 F 208 216 222 (fun u0 u1 u2 => p6347 h48 h80 u0 u1 u2 h112 h128)
      have v40:= L3 F 208 220 222 (fun u0 u1 u2 => p6348 h48 h80 u0 u1 u2 h112 h128)
      have v46:= L3 F 216 220 222 (fun u0 u1 u2 => p6349 h48 h80 u0 u1 u2 h112 h128)
      have v392:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v161:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
      have v394:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
      have v121:= L4 F 104 168 200 233 (fun u0 u1 u2 u3 => p6529 u0 u1 u2 h114 h115 u3 h120)
      have v138:= L3 F 108 204 237 (fun u0 u1 u2 => p6617 u0 h86 u1 h114 h117 u2 h120)
      have v316:= L2 F 206 239 (fun u0 u1 => p6662 h55 u0 h115 h117 u1 h120 h127)
      have v248:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v177:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v71:= L4 F 220 236 244 250 (fun u0 u1 u2 u3 => p6963 h62 u0 u1 u2 u3 h126 h128)
      have v33:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v9:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v30:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v29:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v2:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v6:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v10:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v39:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v20:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v52:= R v154 v155 10
      have v58:= R v396 v397 18
      have v28:= R v242 v13 34
      have v12:= R v140 v141 18
      have v34:= R v9 v27 84
      have v55:= R v2 (R v387 (R v386 v11 104) 68) 100
      have v0:= R v39 (R (R v39 (R (R v247 v248 122) v103 108) 106) v53 110) 106
      have v54:= R v2 (R v48 v44 35) 36
      have v49:= R (R v55 v181 116) v22 36
      have v14:= R v2 (R (R v82 v8 104) v84 68) 100
      have v24:= R v23 (R v36 (R (R v7 v38 79) v200 109) 111) 110
      have v3:= R (R v2 v161 100) v163 36
      have v35:= R v2 (R v55 v47 108) 100
      have v64:= R v29 (R v30 (R v169 v170 19) 23) 27
      have v5:= R (R (R v6 (R (R v6 (R v209 v18 104) 102) v26 110) 102) v15 38) v45 118
      have v51:= R v4 v16 184
      have v66:= R v7 v347 109
      have v57:= R v23 v1 108
      have v17:= R (R v23 v26 110) v18 104
      have v59:= R (R v41 v116 46) v26 102
      have v62:= R (R v35 v22 36) v3 116
      have v32:= R (R (R (R v0 (R v24 (R (R (R v85 (R (R v0 v52 42) (R (R (R v46 v53 110) (R (R v71 (R (R v7 v99 109) v38 79) 125) v81 122) 111) (R v0 (R v52 v208 106) 42) 110) 106) 74) v11 68) (R v138 v45 54) 118) 104) 42) (R (R v30 (R (R (R (R v6 v17 102) (R v0 (R (R v14 (R (R (R v0 (R (R v14 (R (R (R (R v36 v1 108) (R (R (R v28 (R (R v46 (R (R (R v41 v337 46) v21 6) v15 54) 110) v144 166) 164) v18 102) v8 100) 104) v19 44) v13 34) 36) v1 108) 42) (R v24 (R (R (R (R (R v10 (R (R (R v20 (R v7 v50 109) 107) v54 43) v51 164) 39) v5 54) v8 100) v61 79) (R (R v7 v97 79) v37 109) 103) 104) 111) v19 44) 36) v1 108) 42) 38) (R (R v35 (R (R v9 (R (R v27 v12 82) v31 68) 84) v22 20) 36) v3 116) 52) v1 108) 87) (R (R (R (R (R (R v14 (R (R (R v0 (R (R v6 (R v28 (R (R (R v4 (R v57 (R (R (R (R v59 v15 54) v21 6) v13 34) v56 166) 110) 184) v8 104) v15 54) 100) 38) v17 102) 42) v1 108) (R v51 v5 54) 164) 36) v1 108) (R (R (R v9 (R (R (R v9 v317 84) (R v64 v252 87) 83) v31 68) 84) v49 20) v3 116) 52) (R v0 (R v14 v19 36) 42) 44) v1 108) (R (R v0 (R (R v20 (R (R v174 v175 75) v177 123) 107) (R (R v14 (R (R (R (R v6 (R (R (R (R v4 (R v9 (R (R v27 v31 68) v3 116) 84) 52) (R v4 v49 52) 20) (R (R (R (R (R (R (R (R v57 (R (R (R (R (R v10 v54 39) v42 103) v8 100) (R v34 v3 116) 52) v11 68) 104) v58 20) v59 110) v16 164) v60 150) v56 166) v15 54) v21 6) 184) v13 34) 38) v17 102) v5 54) v12 82) 36) v43 44) 43) 42) v1 108) 91) 23) 12) v17 102) v1 108
      have v63:= R (R v33 (R v0 (R (R (R v20 (R (R v318 (R (R v7 v379 79) v50 109) 111) v65 108) 107) (R (R (R (R v110 v111 11) v113 28) v43 44) v124 10) 43) (R (R (R v273 v274 91) v264 11) v311 79) 75) 42) 12) v32 76
      have v67:= R (R v58 (R v4 v60 184) 150) v62 52
      exact finish (R (R (R (R (R (R (R v33 (R v0 (R (R (R (R v7 (R (R (R v10 (R (R (R (R v33 (R v0 (R v24 (R v40 (R (R (R (R (R v20 (R v2 (R (R (R (R (R (R v6 (R v205 (R v25 v204 110) 118) 102) (R (R (R v34 v67 20) v246 6) (R v6 (R (R v25 v114 70) v11 104) 102) 68) 70) v5 54) (R (R v121 (R (R (R v4 (R v48 v16 164) 184) v394 52) v392 100) 84) v3 52) 116) (R v2 (R v10 (R v0 (R (R v260 (R (R (R (R v249 (R v29 (R (R (R v10 v68 103) (R (R v30 v171 87) v167 23) 39) v134 71) 91) 7) v63 27) v70 167) v77 140) 164) v13 34) 42) 39) 36) 38) v44 35) 36) 43) v287 47) v47 100) v65 107) v291 44) 111) 108) 42) 12) v32 76) v12 82) v5 54) 39) v316 119) (R (R v40 v37 111) v42 104) 103) 109) v66 110) (R (R (R (R (R v6 (R v25 v18 104) 102) (R v2 (R (R (R (R v34 (R (R v4 (R (R v0 (R v2 v28 36) 42) v16 164) 184) v3 52) 116) (R v67 v5 54) 20) v19 44) v21 6) 36) 38) v8 100) v11 68) v333 70) 104) v66 110) 42) 12) v32 76) v12 82) v5 54) (R (R (R v29 (R (R v63 (R (R v4 (R (R (R v9 v300 84) v62 20) v3 116) 52) v367 184) 140) v64 83) 27) v61 87) v373 91) 79) v5 54) v12 82)
    have p602209 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 28 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 48 → f 62 → ¬f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False):= by
      intro h4 h5 h9 h12 h17 h28 h32 h33 h35 h36 h39 h40 h42 h43 h44 h48 h62 h63 h64 h76 h80 h88 h90 h92 h96 h97 h104 h112 h116 h120 h124 h127 h128
      have h16 : ¬f 16:= fun tmp => p878 h12 tmp h32
      have h31 : ¬f 31:= fun tmp => p1821 tmp h32 h64 h96
      have h24 : ¬f 24:= fun tmp => p1840 tmp h32 h64 h96
      have h56 : ¬f 56:= fun tmp => p4068 h32 tmp h62 h64
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h119 : f 119:= Classical.byContradiction (fun tmp => p6701 h56 h88 h104 h116 tmp h120 h128)
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h103 : ¬f 103:= fun tmp => p6631 tmp h119 h120 h127
      have h87 : ¬f 87:= fun tmp => p6632 tmp h119 h120 h127
      have h55 : ¬f 55:= fun tmp => p6633 tmp h119 h120 h127
      have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h7 : ¬f 7:= fun tmp => p365 tmp h23 h39
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v339:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v53:= L3 F 13 29 45 p318
      have v55:= L3 F 13 45 77 p321
      have v343:= L2 F 12 272 (fun u0 u1 => p449 h4 u0 h7 h16 h24 h40 u1)
      have v238:= L2 F 21 29 (fun u0 u1 => p537 u0 h12 u1 h42)
      have v189:= L2 F 5 21 (fun u0 u1 => p540 u0 u1 h12 h42)
      have v299:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
      have v342:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
      have v18:= L2 F 23 55 (fun u0 u1 => p588 u0 h12 u1 h43)
      have v29:= L2 F 20 280 (fun u0 u1 => p668 h4 u0 h12 h16 h28 h44 h76 u1)
      have v5:= L2 F 22 280 (fun u0 u1 => p669 h4 u0 h12 h16 h28 h44 h76 u1)
      have v344:= L2 F 273 281 p684
      have v301:= L2 F 29 59 p699
      have v272:= L2 F 31 59 p709
      have v128:= L2 F 59 91 p720
      have v278:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v62:= L2 F 31 159 p734
      have v328:= L3 F 39 41 55 (fun u0 u1 u2 => p1035 u0 u1 h23 u2)
      have v96:= L3 F 7 39 55 (fun u0 u1 u2 => p1055 u0 u1 h23 u2)
      have v98:= L3 F 39 55 103 (fun u0 u1 u2 => p1056 u0 h23 u1 u2)
      have v233:= L3 F 39 55 167 (fun u0 u1 u2 => p1057 u0 h23 u1 u2)
      have v51:= L3 F 43 45 59 (fun u0 u1 u2 => p1149 u0 u1 h23 u2)
      have v49:= L3 F 43 45 107 (fun u0 u1 u2 => p1151 u0 u1 h23 u2)
      have v17:= L2 F 38 302 (fun u0 u1 => p1304 h7 u0 h23 h24 h31 h55 h87 u1)
      have v12:= L2 F 42 302 (fun u0 u1 => p1305 h7 u0 h23 h24 h31 h55 h87 u1)
      have v14:= L2 F 281 303 p1321
      have v323:= L2 F 69 101 (fun u0 u1 => p1957 u0 h36 h42 u1)
      have v325:= L2 F 5 69 (fun u0 u1 => p1958 u0 u1 h36 h42)
      have v87:= L3 F 68 200 328 (fun u0 u1 u2 => p2114 h4 u0 h35 h36 h40 h44 u1 u2)
      have v126:= L2 F 281 329 p2128
      have v276:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
      have v277:= L2 F 283 331 p2198
      have v11:= L2 F 94 334 (fun u0 u1 => p2312 h7 h35 h39 h40 u0 h55 h103 u1)
      have v10:= L2 F 74 334 (fun u0 u1 => p2314 h7 h35 u0 h39 h40 h55 h103 u1)
      have v13:= L2 F 281 335 p2329
      have v270:= L2 F 83 115 (fun u0 u1 => p2409 u0 h42 h43 u1)
      have v267:= L5 F 22 82 118 214 342 (fun u0 u1 u2 u3 u4 => p2584 u0 h35 u1 h43 h44 u2 u3 u4)
      have v110:= L2 F 281 343 p2600
      have v47:= L2 F 91 95 (fun u0 u1 => p2834 h39 h43 u0 u1)
      have v226:= L2 F 101 103 p2957
      have v224:= L2 F 101 107 p2961
      have v222:= L2 F 101 115 p2964
      have v170:= L2 F 103 107 p2971
      have v285:= L2 F 103 115 p2974
      have v168:= L2 F 107 115 p2980
      have v281:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
      have v340:= L2 F 259 355 p3005
      have v248:= L3 F 43 75 107 p3272
      have v268:= L3 F 55 115 119 (fun u0 u1 u2 => p3702 u0 h43 u1 u2)
      have v330:= L3 F 137 169 201 p4310
      have v177:= L2 F 157 159 p4720
      have v30:= L2 F 157 187 p4729
      have v28:= L2 F 159 187 p4739
      have v249:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
      have v232:= L3 F 38 167 182 (fun u0 u1 u2 => p5032 u0 h67 h81 u1 h87 u2 h115)
      have v329:= L4 F 40 136 166 169 (fun u0 u1 u2 u3 => p5081 u0 u1 u2 u3 h88 h92 h116)
      have v252:= L2 F 187 189 (fun u0 u1 => p5497 h90 u0 u1 h96)
      have v68:= L2 F 173 189 (fun u0 u1 => p5512 u0 h90 u1 h96)
      have v250:= L2 F 157 189 (fun u0 u1 => p5513 u0 h90 u1 h96)
      have v78:= L2 F 183 191 (fun u0 u1 => p5547 u0 u1 h96 h127)
      have v73:= L2 F 188 190 (fun u0 u1 => p5624 h80 h88 h92 u0 u1 h96 h128)
      have v90:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v214:= L3 F 219 221 251 p6192
      have v212:= L3 F 219 223 251 p6202
      have v338:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
      have v283:= L2 F 95 223 (fun u0 u1 => p6281 u0 u1 h112 h127)
      have v333:= L2 F 216 222 (fun u0 u1 => p6347 h48 h80 h104 u0 u1 h112 h128)
      have v211:= L2 F 220 222 (fun u0 u1 => p6348 h48 h80 h104 u0 u1 h112 h128)
      have v80:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
      have v335:= L4 F 190 222 246 250 (fun u0 u1 u2 u3 => p7003 h63 u0 u1 u2 u3 h127 h128)
      have v241:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v59:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v19:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v289:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v290:= L2 F 517 1322 p18045
      have v293:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v294:= L3 F 519 1323 1344 p18068
      have v291:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v292:= L2 F 1367 1386 p18111
      have v317:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v315:= L2 F 1409 1428 p18155
      have v37:= L3 F 28 156 540 p18169
      have v15:= L2 F 1429 1448 p18176
      have v16:= L3 F 541 1429 1450 p18179
      have v38:= L3 F 30 158 542 p18190
      have v81:= L2 F 1449 1468 p18197
      have v83:= L2 F 1451 1470 p18199
      have v82:= L3 F 543 1449 1470 p18200
      have v84:= L3 F 543 1451 1472 p18202
      have v93:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v99:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v103:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v94:= L2 F 1491 1510 p18241
      have v100:= L2 F 1493 1512 p18243
      have v104:= L2 F 1495 1514 p18245
      have v312:= L2 F 1511 1530 p18262
      have v112:= L2 F 1513 1532 p18264
      have v116:= L2 F 1515 1534 p18266
      have v140:= L2 F 1531 1550 p18283
      have v113:= L2 F 1533 1552 p18285
      have v117:= L2 F 1535 1554 p18287
      have v141:= L2 F 1551 1570 p18304
      have v0:= L2 F 1553 1572 p18306
      have v142:= L2 F 1555 1574 p18308
      have v145:= L2 F 1571 1590 p18325
      have v20:= L2 F 1573 1592 p18327
      have v143:= L2 F 1575 1594 p18329
      have v35:= L3 F 58 186 570 p18337
      have v151:= L2 F 1593 1612 p18348
      have v146:= L3 F 571 1591 1612 p18349
      have v160:= L2 F 1595 1614 p18350
      have v152:= L3 F 571 1593 1614 p18351
      have v161:= L2 F 1613 1632 p18369
      have v171:= L2 F 1615 1634 p18371
      have v162:= L2 F 1633 1652 p18390
      have v172:= L2 F 1635 1654 p18392
      have v326:= L2 F 1653 1672 p18411
      have v331:= L2 F 1655 1674 p18413
      have v327:= L2 F 1673 1692 p18432
      have v332:= L2 F 1675 1694 p18434
      have v198:= L2 F 1693 1712 p18453
      have v196:= L2 F 1695 1714 p18455
      have v199:= L2 F 1713 1732 p18474
      have v197:= L2 F 1715 1734 p18476
      have v200:= L2 F 1733 1752 p18495
      have v202:= L2 F 1735 1754 p18497
      have v227:= L3 F 90 218 602 p18505
      have v203:= L2 F 1755 1774 p18518
      have v201:= L3 F 603 1753 1774 p18519
      have v25:= L2 F 1775 1794 p18539
      have v9:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v40:= L2 F 1795 1814 p18560
      have v44:= L3 F 613 1795 1816 p18563
      have v8:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v318:= L2 F 1817 1836 p18583
      have v216:= L3 F 615 1815 1836 p18584
      have v319:= L3 F 615 1817 1838 p18586
      have v7:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v320:= L2 F 1839 1858 p18606
      have v31:= L3 F 619 1837 1858 p18607
      have v321:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v32:= L2 F 1859 1878 p18627
      have v34:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v33:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have v27:= R v32 (R v34 v33 313) 939
      have v39:= R (R (R (R v8 (R v7 (R v34 (R v216 (R v31 (R v32 v33 939) 929) 918) 313) 309) 307) v222 57) v224 53) v226 51
      have v45:= R v44 v319 908
      have v43:= R v15 v81 724
      have v42:= R v93 v94 745
      have v2:= R v99 v100 746
      have v1:= R v112 v113 766
      have v4:= R v20 v151 796
      have v21:= R v171 v172 817
      have v22:= R v331 v332 837
      have v23:= R v196 v197 857
      have v24:= R v202 v203 877
      have v6:= R v37 (R v16 v83 725) 270
      have v3:= R v38 (R v15 v82 724) 271
      have v41:= R (R v312 (R v140 v141 775) 765) (R v35 (R v145 v146 795) 285) 785
      have v26:= R v40 (R (R v40 (R (R (R v7 (R v8 (R v9 (R v45 v321 919) 306) 307) 309) (R (R v7 (R v9 (R (R v44 v318 908) v31 918) 306) 309) (R v27 v285 57) 929) 51) v39 50) 907) (R (R (R (R (R v8 (R v9 (R v45 v320 919) 306) 307) v27 929) v168 57) v170 51) v39 50) 53) 907
      have v36:= R v2 (R (R v161 v162 816) (R v1 (R (R v326 v327 836) (R v0 (R (R v198 v199 856) (R (R v35 (R v20 v152 796) 285) (R (R v227 (R v200 v201 876) 301) v128 45) 29) 866) 786) 846) 776) 826) 756
      exact finish (R (R v19 (R (R (R v5 v18 11) (R (R (R (R (R (R v12 (R v17 (R (R v10 (R (R v333 (R v11 v283 47) 111) (R (R (R (R v241 (R (R (R v87 (R (R (R (R v281 (R v339 v340 129) 177) v323 50) v325 2) (R (R v267 v268 59) v270 41) 57) 34) v90 107) (R v329 v330 68) 100) 84) v96 3) v98 51) v248 53) 108) 37) (R v17 v328 19) 20) 19) 21) v110 171) v13 167) v126 164) v14 151) v18 11) 140) (R v19 (R v232 v233 19) 27) 83) 27) (R (R (R (R v73 (R (R (R v5 (R v29 (R (R (R (R (R (R (R (R (R v289 v290 258) (R v293 v294 259) 661) (R v291 v292 683) 672) v317 693) v315 704) v342 3) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v38 (R v37 (R v16 v84 725) 270) 271) (R v3 (R (R (R (R (R (R (R (R (R (R (R v43 (R v3 (R v42 (R v41 v272 29) 755) 15) 734) v2 735) v1 756) v0 776) v4 786) (R v6 v30 78) 93) v2 735) v1 756) v0 776) v4 786) (R v36 v30 93) 806) 735) 78) (R v103 v104 747) 736) (R v116 v117 767) 757) (R v142 v143 787) 777) v160 797) v21 807) v22 827) v23 847) v24 867) v25 887) v26 897) (R (R (R (R (R (R (R (R v43 (R v6 (R v3 (R v42 (R (R v41 v28 93) v301 29) 755) 79) 14) 734) v2 735) v1 756) v0 776) v4 786) (R v6 v36 735) 806) v177 78) v28 93) 79) v21 807) v22 827) v23 847) v24 867) v25 887) v26 897) 714) v189 2) (R v5 v299 11) 15) 10) 11) (R v29 v238 10) 14) (R (R (R v249 v250 78) v252 93) (R (R (R (R (R v343 v344 136) (R (R v59 (R v12 (R v11 (R v10 (R (R (R (R (R (R v278 (R v276 v277 165) 141) v47 45) v49 53) v51 29) v53 14) v55 38) 37) 47) 21) 22) v62 15) 6) v13 167) v14 151) v68 86) 79) 140) 94) (R (R v335 (R (R v211 v212 111) v214 110) 125) v338 111) 109) v78 95) v80 123) 91)
    have p600874 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → ¬f 76 → ¬f 80 → ¬f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 120 → f 124 → f 126 → ¬f 128 → False):= by
      intro h4 h12 h15 h16 h24 h30 h32 h38 h40 h42 h44 h56 h60 h76 h80 h86 h88 h92 h95 h96 h97 h109 h120 h124 h126 h128
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5624 h80 h88 h92 tmp h95 h96 h128)
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h6 : ¬f 6:= fun tmp => p321 tmp h22 h38
      have h93 : ¬f 93:= fun tmp => p5500 tmp h94 h96 h126
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h78 : ¬f 78:= fun tmp => p5519 tmp h94 h96 h126
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h10 : ¬f 10:= fun tmp => p542 tmp h12 h26 h42
      have h28 : ¬f 28:= fun tmp => p1584 h12 h26 tmp h32
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h140 : f 140:= Classical.byContradiction (fun tmp => p668 h4 h10 h12 h16 h28 h44 h76 tmp)
      have h136 : ¬f 136:= fun tmp => p684 tmp h140
      have h148 : ¬f 148:= fun tmp => p1144 h140 tmp
      have h150 : ¬f 150:= fun tmp => p1263 h140 tmp
      have h160 : ¬f 160:= fun tmp => p1855 h140 tmp
      have h164 : ¬f 164:= fun tmp => p2128 h140 tmp
      have h166 : ¬f 166:= fun tmp => p2263 h140 tmp
      have h176 : ¬f 176:= fun tmp => p2935 h140 tmp
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h7 : f 7:= Classical.byContradiction (fun tmp => p449 h4 h6 tmp h16 h24 h40 h136)
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h71 : ¬f 71:= fun tmp => p398 h7 tmp
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v222:= L2 F 47 79 (fun u0 u1 => p365 h7 u0 u1)
      have v274:= L2 F 59 91 p720
      have v120:= L2 F 37 41 (fun u0 u1 => p985 u0 u1 h22 h26)
      have v181:= L2 F 5 37 (fun u0 u1 => p995 u0 u1 h22 h26)
      have v119:= L4 F 36 41 104 168 (fun u0 u1 u2 u3 => p1126 h4 u0 u1 h24 h28 u2 u3 h148)
      have v186:= L2 F 36 108 (fun u0 u1 => p1245 h6 u0 h22 h24 h30 u1 h86 h150)
      have v141:= L3 F 47 63 127 (fun u0 u1 u2 => p1757 u0 u1 h32 u2)
      have v158:= L2 F 62 128 (fun u0 u1 => p1848 h16 h24 h28 h30 u0 h32 u1 h160)
      have v9:= L2 F 69 73 (fun u0 u1 => p1953 u0 u1 h38 h42)
      have v172:= L2 F 69 93 (fun u0 u1 => p1984 u0 h38 h42 u1)
      have v40:= L4 F 71 73 79 87 p2011
      have v87:= L4 F 7 71 73 87 p2016
      have v227:= L4 F 68 73 104 200 (fun u0 u1 u2 u3 => p2110 h4 u0 u1 h40 h44 u2 u3 h164)
      have v37:= L4 F 68 70 73 200 (fun u0 u1 u2 u3 => p2114 h4 u0 u1 u2 h40 h44 u3 h164)
      have v269:= L4 F 68 70 73 104 (fun u0 u1 u2 u3 => p2116 h4 u0 u1 u2 h40 h44 u3 h164)
      have v90:= L4 F 68 92 108 204 (fun u0 u1 u2 u3 => p2245 h6 u0 h38 h40 u1 u2 u3 h166)
      have v1:= L2 F 93 97 (fun u0 u1 => p2767 h38 h42 u0 u1)
      have v185:= L2 F 29 93 (fun u0 u1 => p2778 u0 h38 h42 u1)
      have v109:= L4 F 79 87 95 97 p2824
      have v107:= L4 F 87 95 97 223 p2827
      have v153:= L4 F 79 95 97 223 p2830
      have v15:= L4 F 92 97 128 224 (fun u0 u1 u2 u3 => p2922 h16 h40 h44 u0 u1 u2 u3 h176)
      have v28:= L4 F 92 94 97 224 (fun u0 u1 u2 u3 => p2926 h16 h40 h44 u0 u1 u2 u3 h176)
      have v136:= L2 F 101 103 p2957
      have v134:= L2 F 101 107 p2961
      have v132:= L2 F 101 115 p2964
      have v101:= L2 F 103 107 p2971
      have v219:= L2 F 103 115 p2974
      have v99:= L2 F 107 115 p2980
      have v14:= L3 F 97 127 129 (fun u0 u1 u2 => p4060 h32 u0 u1 u2)
      have v300:= L2 F 137 209 p4508
      have v303:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
      have v299:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
      have v213:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5946 u0 h71 h99 h101 u1 u2 u3)
      have v80:= L4 F 78 207 208 238 (fun u0 u1 u2 u3 => p5949 u0 h71 h99 h101 u1 u2 u3)
      have v81:= L2 F 207 209 (fun u0 u1 => p5968 u0 u1 h120)
      have v0:= L2 F 209 225 (fun u0 u1 => p5987 u0 u1 h120)
      have v71:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v18:= L3 F 215 217 225 (fun u0 u1 u2 => p6143 u0 u1 u2 h124)
      have v3:= L3 F 201 217 225 (fun u0 u1 u2 => p6162 u0 u1 u2 h124)
      have v218:= L3 F 93 221 225 (fun u0 u1 u2 => p6248 u0 u1 u2 h126)
      have v72:= L4 F 215 223 225 255 p6274
      have v92:= L4 F 207 223 225 255 p6277
      have v215:= L4 F 207 215 223 255 p6293
      have v217:= L5 F 96 208 216 220 225 (fun u0 u1 u2 u3 u4 => p6346 u0 h80 u1 u2 u3 u4 h128)
      have v21:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v237:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v10:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v79:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v36:= L2 F 109 237 (fun u0 u1 => p6600 u0 u1 h120 h126)
      have v214:= L3 F 207 239 255 (fun u0 u1 u2 => p6631 u0 u1 h120 u2)
      have v103:= L3 F 175 239 255 (fun u0 u1 u2 => p6632 u0 u1 h120 u2)
      have v224:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
      have v6:= L3 F 208 232 236 (fun u0 u1 u2 => p6700 h56 h88 u0 u1 u2 h120 h128)
      have v208:= L3 F 208 232 238 (fun u0 u1 u2 => p6701 h56 h88 u0 u1 u2 h120 h128)
      have v23:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
      have v161:= L3 F 216 232 244 (fun u0 u1 u2 => p6873 h60 h92 u0 u1 u2 h124 h128)
      have v88:= L2 F 237 245 (fun u0 u1 => p6949 h94 u0 u1 h126)
      have v249:= L5 F 126 222 238 246 255 (fun u0 u1 u2 u3 u4 => p7001 u0 h95 u1 u2 u3 u4 h128)
      have v121:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v34:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v7:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v4:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v2:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v8:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
      have v12:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
      have v225:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v226:= L2 F 517 1322 p18045
      have v230:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v231:= L3 F 519 1323 1344 p18068
      have v228:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v229:= L2 F 1367 1386 p18111
      have v252:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v254:= L2 F 1409 1428 p18155
      have v321:= L2 F 28 540 (fun u0 u1 => p18169 u0 h78 u1)
      have v319:= L3 F 541 1429 1450 p18179
      have v317:= L2 F 1451 1470 p18199
      have v315:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v313:= L2 F 1493 1512 p18243
      have v311:= L2 F 1513 1532 p18264
      have v309:= L2 F 1533 1552 p18285
      have v307:= L2 F 1553 1572 p18306
      have v305:= L2 F 1573 1592 p18327
      have v273:= L2 F 58 570 (fun u0 u1 => p18337 u0 h93 u1)
      have v297:= L2 F 1593 1612 p18348
      have v295:= L3 F 571 1593 1614 p18351
      have v292:= L2 F 1613 1632 p18369
      have v47:= L2 F 1615 1634 p18371
      have v290:= L2 F 1633 1652 p18390
      have v49:= L2 F 1635 1654 p18392
      have v288:= L2 F 1653 1672 p18411
      have v51:= L2 F 1655 1674 p18413
      have v286:= L2 F 1673 1692 p18432
      have v53:= L2 F 1675 1694 p18434
      have v284:= L2 F 1693 1712 p18453
      have v55:= L2 F 1695 1714 p18455
      have v282:= L2 F 1713 1732 p18474
      have v57:= L2 F 1715 1734 p18476
      have v280:= L2 F 1733 1752 p18495
      have v59:= L2 F 1735 1754 p18497
      have v275:= L2 F 90 602 (fun u0 u1 => p18505 u0 h109 u1)
      have v61:= L2 F 1755 1774 p18518
      have v279:= L3 F 603 1753 1774 p18519
      have v63:= L2 F 1775 1794 p18539
      have v19:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v38:= L2 F 1795 1814 p18560
      have v44:= L3 F 613 1795 1816 p18563
      have v17:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v255:= L2 F 1817 1836 p18583
      have v126:= L3 F 615 1815 1836 p18584
      have v256:= L3 F 615 1817 1838 p18586
      have v16:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v257:= L2 F 1839 1858 p18606
      have v29:= L3 F 619 1837 1858 p18607
      have v258:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v31:= L2 F 1859 1878 p18627
      have v33:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v32:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have v24:= R v217 v218 110
      have v27:= R v31 (R v33 v32 313) 939
      have v41:= R (R (R (R v17 (R v16 (R v33 (R v126 (R v29 (R v31 v32 939) 929) 918) 313) 309) 307) v132 57) v134 53) v136 51
      have v22:= R v303 (R v299 v300 104) 68
      have v39:= R v213 v214 119
      have v25:= R v4 v39 103
      have v43:= R (R v34 v222 23) v103 87
      have v26:= R v15 (R v28 (R (R (R (R v12 v25 127) v107 111) v109 39) v14 63) 47) 64
      have v13:= R v4 (R v25 v92 111) 103
      have v42:= R (R v121 (R v119 v120 18) 20) v237 84
      have v11:= R v7 (R (R v7 v22 100) v3 108) 100
      have v45:= R v44 v256 908
      have v5:= R v8 (R (R v8 v15 48) v1 46) 48
      have v35:= R v7 (R v227 v9 34) 36
      have v20:= R (R (R v90 v9 34) v36 54) v79 102
      have v30:= R v5 (R (R v11 (R (R v5 (R (R (R v6 (R v11 v20 36) 118) v0 104) v10 116) 112) (R (R (R (R v24 (R (R (R v2 (R v158 (R (R v34 (R (R v4 (R (R v4 (R v80 v81 104) 103) v224 119) 103) (R v37 v40 35) 39) 87) v141 23) 31) 43) v3 100) v18 107) 108) v1 48) v172 34) v0 104) 46) 36) v10 116) 112
      exact finish (R (R (R v8 (R (R (R v12 (R v5 (R v13 (R (R v2 (R (R v2 (R (R v71 v72 111) v23 123) 107) v18 108) 107) (R (R (R v11 (R (R v269 v40 35) v9 34) 36) v42 116) (R v13 (R (R (R v208 v0 104) v43 119) v10 116) 39) 52) 43) 39) 112) 127) (R v5 (R (R (R (R v5 (R (R v35 (R (R (R v6 v21 116) (R (R v7 (R v22 v21 116) 100) v20 36) 118) v3 108) 100) v0 104) 112) v30 52) (R (R (R v24 (R v35 v3 100) 108) v0 104) v1 48) 46) v30 52) 112) 63) (R (R (R (R v8 (R v12 (R (R v15 v14 64) v1 46) 63) 48) (R v28 (R (R (R (R (R v2 v26 43) v13 112) (R v4 (R v39 v215 111) 103) 107) v1 46) (R (R (R v2 (R (R v249 v43 119) v23 123) 107) v153 111) v26 43) 39) 47) 127) v1 46) v14 63) 64) 48) (R (R (R v6 v0 104) (R v11 (R (R v161 (R v6 v88 118) 122) (R (R v20 (R (R (R (R v186 (R (R v37 (R v2 (R (R (R (R (R (R (R (R v225 v226 258) (R v230 v231 259) 661) (R v228 v229 683) 672) v252 693) v254 704) v87 3) (R (R (R (R (R (R (R (R (R (R (R v321 (R v319 (R v317 (R v315 (R v313 (R v311 (R v309 (R v307 (R v305 (R v297 (R (R v292 (R v290 (R v288 (R v286 (R v284 (R v282 (R v280 (R (R v275 (R v273 v274 29) 45) v279 301) 876) 866) 856) 846) 836) 826) 816) v295 285) 806) 796) 786) 776) 766) 756) 746) 735) 725) 270) v47 807) v49 817) v51 827) v53 837) v55 847) v57 857) v59 867) v61 877) v63 887) (R v38 (R (R v38 (R (R (R v16 (R v17 (R v19 (R v45 v258 919) 306) 307) 309) (R (R v16 (R v19 (R (R v44 v255 908) v29 918) 306) 309) (R v27 v219 57) 929) 51) v41 50) 907) (R (R (R (R (R v17 (R v19 (R v45 v257 919) 306) 307) v27 929) v99 57) v101 51) v41 50) 53) 907) 897) 714) v181 2) 43) 35) v185 14) 18) v3 100) v18 107) v9 34) 46) v36 54) 108) 36) 118) v0 104) 112) (R v42 v10 52) 116)
    have p602762 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False):= by
      intro h4 h12 h16 h32 h34 h35 h36 h40 h42 h43 h44 h52 h64 h76 h92 h97 h104 h112 h116 h120 h124 h126 h127
      have h164 : f 164:= Classical.byContradiction (fun tmp => p2116 h4 h34 h35 h36 h40 h44 h52 tmp)
      have h140 : ¬f 140:= fun tmp => p2128 tmp h164
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7007 h124 h126 h127 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v192:= L2 F 21 29 (fun u0 u1 => p537 u0 h12 u1 h42)
      have v20:= L2 F 5 21 (fun u0 u1 => p540 u0 u1 h12 h42)
      have v188:= L2 F 21 53 (fun u0 u1 => p542 u0 h12 u1 h42)
      have v233:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
      have v272:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
      have v222:= L2 F 23 55 (fun u0 u1 => p588 u0 h12 u1 h43)
      have v1:= L2 F 20 56 (fun u0 u1 => p668 h4 u0 h12 h16 u1 h44 h76 h140)
      have v0:= L2 F 22 56 (fun u0 u1 => p669 h4 u0 h12 h16 u1 h44 h76 h140)
      have v238:= L2 F 29 59 p699
      have v210:= L2 F 31 59 p709
      have v83:= L2 F 59 91 p720
      have v274:= L2 F 55 57 (fun u0 u1 => p1574 h12 u0 u1 h32)
      have v262:= L2 F 53 57 (fun u0 u1 => p1584 h12 u0 u1 h32)
      have v183:= L2 F 101 103 p2957
      have v181:= L2 F 101 107 p2961
      have v179:= L2 F 101 115 p2964
      have v123:= L2 F 103 107 p2971
      have v214:= L2 F 103 115 p2974
      have v121:= L2 F 107 115 p2980
      have v143:= L2 F 57 121 (fun u0 u1 => p3784 u0 u1 h64 h124)
      have v141:= L2 F 97 121 (fun u0 u1 => p4076 h32 u0 u1 h64)
      have v128:= L2 F 157 159 p4720
      have v33:= L2 F 157 187 p4729
      have v30:= L2 F 159 187 p4739
      have v65:= L2 F 159 161 (fun u0 u1 => p4864 u0 u1 h112)
      have v67:= L2 F 157 161 (fun u0 u1 => p4874 u0 u1 h112)
      have v268:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v266:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
      have v265:= L4 F 96 160 220 222 (fun u0 u1 u2 u3 => p6348 u0 u1 h104 u2 u3 h112 h128)
      have v147:= L2 F 181 245 (fun u0 u1 => p6769 u0 u1 h124 h126)
      have v276:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
      have v275:= L3 F 120 244 246 (fun u0 u1 u2 => p6877 u0 h92 h116 u1 u2 h124 h128)
      have v150:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v148:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v220:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v221:= L2 F 517 1322 p18045
      have v226:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v227:= L3 F 519 1323 1344 p18068
      have v223:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v224:= L2 F 1367 1386 p18111
      have v250:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v252:= L2 F 1409 1428 p18155
      have v40:= L3 F 28 156 540 p18169
      have v26:= L2 F 1429 1448 p18176
      have v27:= L3 F 541 1429 1450 p18179
      have v41:= L3 F 30 158 542 p18190
      have v68:= L2 F 1449 1468 p18197
      have v70:= L2 F 1451 1470 p18199
      have v69:= L3 F 543 1449 1470 p18200
      have v71:= L3 F 543 1451 1472 p18202
      have v72:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v74:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v76:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v73:= L2 F 1491 1510 p18241
      have v75:= L2 F 1493 1512 p18243
      have v77:= L2 F 1495 1514 p18245
      have v47:= L2 F 1511 1530 p18262
      have v78:= L2 F 1513 1532 p18264
      have v80:= L2 F 1515 1534 p18266
      have v97:= L2 F 1531 1550 p18283
      have v79:= L2 F 1533 1552 p18285
      have v81:= L2 F 1535 1554 p18287
      have v98:= L2 F 1551 1570 p18304
      have v2:= L2 F 1553 1572 p18306
      have v89:= L2 F 1555 1574 p18308
      have v100:= L2 F 1571 1590 p18325
      have v28:= L2 F 1573 1592 p18327
      have v90:= L2 F 1575 1594 p18329
      have v38:= L3 F 58 186 570 p18337
      have v104:= L2 F 1593 1612 p18348
      have v101:= L3 F 571 1591 1612 p18349
      have v25:= L2 F 1595 1614 p18350
      have v105:= L3 F 571 1593 1614 p18351
      have v112:= L2 F 1613 1632 p18369
      have v117:= L2 F 1615 1634 p18371
      have v113:= L2 F 1633 1652 p18390
      have v118:= L2 F 1635 1654 p18392
      have v263:= L2 F 1653 1672 p18411
      have v132:= L2 F 1655 1674 p18413
      have v264:= L2 F 1673 1692 p18432
      have v133:= L2 F 1675 1694 p18434
      have v269:= L2 F 1693 1712 p18453
      have v156:= L2 F 1695 1714 p18455
      have v270:= L2 F 1713 1732 p18474
      have v157:= L2 F 1715 1734 p18476
      have v163:= L2 F 1733 1752 p18495
      have v160:= L2 F 1735 1754 p18497
      have v184:= L3 F 90 218 602 p18505
      have v161:= L2 F 1755 1774 p18518
      have v164:= L3 F 603 1753 1774 p18519
      have v9:= L2 F 1775 1794 p18539
      have v16:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v43:= L2 F 1795 1814 p18560
      have v45:= L3 F 613 1795 1816 p18563
      have v15:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v255:= L2 F 1817 1836 p18583
      have v173:= L3 F 615 1815 1836 p18584
      have v256:= L3 F 615 1817 1838 p18586
      have v14:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v257:= L2 F 1839 1858 p18606
      have v34:= L3 F 619 1837 1858 p18607
      have v258:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v35:= L2 F 1859 1878 p18627
      have v37:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v36:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have v32:= R v35 (R v37 v36 313) 939
      have v42:= R (R (R (R v15 (R v14 (R v37 (R v173 (R v34 (R v35 v36 939) 929) 918) 313) 309) 307) v179 57) v181 53) v183 51
      have v46:= R v45 v256 908
      have v44:= R v26 v68 724
      have v31:= R v72 v73 745
      have v4:= R v74 v75 746
      have v22:= R v76 v77 747
      have v3:= R v78 v79 766
      have v23:= R v80 v81 767
      have v24:= R v89 v90 787
      have v12:= R v28 v104 796
      have v5:= R v117 v118 817
      have v6:= R v132 v133 837
      have v7:= R v156 v157 857
      have v8:= R v160 v161 877
      have v13:= R v40 (R v27 v70 725) 270
      have v11:= R v41 (R v26 v69 724) 271
      have v18:= R v41 (R v40 (R v27 v71 725) 270) 271
      have v29:= R (R v47 (R v97 v98 775) 765) (R v38 (R v100 v101 795) 285) 785
      have v19:= R v0 v233 11
      have v21:= R v1 v192 10
      have v17:= R (R (R (R (R (R v220 v221 258) (R v226 v227 259) 661) (R v223 v224 683) 672) v250 693) v252 704) v272 3
      have v10:= R v43 (R (R v43 (R (R (R v14 (R v15 (R v16 (R v46 v258 919) 306) 307) 309) (R (R v14 (R v16 (R (R v45 v255 908) v34 918) 306) 309) (R v32 v214 57) 929) 51) v42 50) 907) (R (R (R (R (R v15 (R v16 (R v46 v257 919) 306) 307) v32 929) v121 57) v123 51) v42 50) 53) 907
      have v39:= R v4 (R (R v112 v113 816) (R v3 (R (R v263 v264 836) (R v2 (R (R v269 v270 856) (R (R v38 (R v28 v105 796) 285) (R (R v184 (R v163 v164 876) 301) v83 45) 29) 866) 786) 846) 776) 826) 756
      exact finish (R (R (R v150 (R v148 (R (R (R v275 v276 123) (R (R (R (R (R (R v0 (R v1 (R (R (R v17 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v18 (R v11 (R (R (R (R (R (R (R (R (R (R (R v44 (R v11 (R v31 (R v29 v210 29) 755) 15) 734) v4 735) v3 756) v2 776) v12 786) (R v13 v33 78) 93) v4 735) v3 756) v2 776) v12 786) (R v39 v33 93) 806) 735) 78) v22 736) v23 757) v24 777) v25 797) v5 807) v6 827) v7 847) v8 867) v9 887) v10 897) (R (R (R (R (R (R (R (R v44 (R v13 (R v11 (R v31 (R (R v29 v30 93) v238 29) 755) 79) 14) 734) v4 735) v3 756) v2 776) v12 786) (R v13 v39 735) 806) v128 78) v30 93) 79) v5 807) v6 827) v7 847) v8 867) v9 887) v10 897) 714) v20 2) v19 15) 10) 11) v21 14) (R (R v265 v266 111) v268 110) 109) (R (R (R (R (R (R (R (R (R (R (R (R (R (R v1 (R v0 (R (R (R v17 v18 714) v19 15) v20 2) 11) 10) v21 14) v22 736) v23 757) v24 777) v25 797) v5 807) v6 827) v7 847) v8 867) v9 887) v10 897) v65 79) v67 78) 80) v141 48) v143 28) 60) v147 122) 91) 90) (R (R v0 v222 11) v274 28) 27) (R (R v1 v188 10) v262 28) 26)
    have p600800 : (¬f 4 → ¬f 32 → f 63 → ¬f 66 → ¬f 67 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 114 → f 120 → f 124 → f 126 → False):= by
      intro h4 h32 h63 h66 h67 h79 h80 h88 h92 h96 h97 h104 h112 h114 h120 h124 h126
      have h78 : ¬f 78:= fun tmp => p4720 tmp h79
      have h73 : ¬f 73:= fun tmp => p4734 tmp h79
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7022 h120 h124 h126 tmp
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5618 h32 h80 h88 h92 tmp h96 h128)
      have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
      have h75 : ¬f 75:= fun tmp => p4825 tmp h79 h95
      have h71 : ¬f 71:= fun tmp => p4828 tmp h79 h95
      have h111 : ¬f 111:= fun tmp => p4831 h79 h95 tmp
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h86 : ¬f 86:= fun tmp => p5517 tmp h94 h96 h126
      have h91 : ¬f 91:= fun tmp => p5546 h79 tmp h95 h96
      have h87 : ¬f 87:= fun tmp => p5549 h79 tmp h95 h96
      have h127 : ¬f 127:= fun tmp => p5552 h79 h95 h96 tmp
      have h31 : ¬f 31:= fun tmp => p5553 tmp h79 h95 h96
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h27 : f 27:= Classical.byContradiction (fun tmp => p17282 tmp h91 h97)
      have h24 : ¬f 24:= fun tmp => p1329 h22 h23 tmp
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v188:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
      have v38:= L2 F 15 79 (fun u0 u1 => p365 u0 h23 u1)
      have v107:= L3 F 21 25 85 (fun u0 u1 u2 => p542 u0 u1 h26 u2)
      have v133:= L3 F 21 85 149 (fun u0 u1 u2 => p554 u0 h26 u1 u2)
      have v212:= L3 F 23 25 87 (fun u0 u1 u2 => p588 u0 u1 h27 u2)
      have v211:= L7 F 20 22 25 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 h4 u0 u1 u2 u3 u4 u5 u6)
      have v128:= L2 F 37 165 (fun u0 u1 => p997 u0 h22 h26 u1)
      have v13:= L2 F 39 41 (fun u0 u1 => p1035 u0 u1 h23 h27)
      have v142:= L2 F 39 167 (fun u0 u1 => p1057 u0 h23 h27 u1)
      have v29:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
      have v35:= L4 F 14 38 110 302 (fun u0 u1 u2 u3 => p1304 u0 u1 h23 h24 h31 u2 h87 u3)
      have v153:= L2 F 281 303 p1321
      have v138:= L2 F 297 303 p1325
      have v218:= L2 F 41 57 (fun u0 u1 => p1569 u0 h26 h27 u1)
      have v90:= L2 F 25 57 (fun u0 u1 => p1570 u0 h26 h27 u1)
      have v201:= L3 F 25 41 57 (fun u0 u1 u2 => p1577 u0 u1 h27 u2)
      have v129:= L3 F 41 57 121 (fun u0 u1 u2 => p1588 u0 h26 u1 u2)
      have v14:= L4 F 69 73 77 85 p1953
      have v42:= L7 F 68 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2110 h4 u0 u1 u2 u3 u4 u5 u6)
      have v30:= L2 F 297 329 p2132
      have v187:= L8 F 12 68 77 80 92 108 204 332 p2245
      have v250:= L2 F 329 333 p2275
      have v94:= L3 F 73 77 81 p2360
      have v114:= L3 F 73 81 97 p2369
      have v101:= L3 F 73 81 113 p2371
      have v103:= L4 F 25 85 87 89 p2619
      have v45:= L4 F 73 85 89 97 p2631
      have v123:= L4 F 73 85 89 121 p2635
      have v144:= L4 F 77 85 93 97 p2767
      have v148:= L4 F 85 93 97 221 p2770
      have v63:= L4 F 41 73 105 113 p3202
      have v86:= L4 F 41 73 105 121 p3205
      have v61:= L3 F 105 113 233 (fun u0 u1 u2 => p3217 u0 u1 u2 h120)
      have v135:= L3 F 77 109 113 (fun u0 u1 u2 => p3340 h22 u0 u1 u2)
      have v69:= L2 F 111 113 (fun u0 u1 => p3399 h23 u0 u1 h63)
      have v24:= L2 F 79 111 (fun u0 u1 => p3420 h23 u0 u1 h63)
      have v23:= L2 F 111 239 (fun u0 u1 => p3422 h23 u0 h63 u1)
      have v44:= L2 F 119 247 (fun u0 u1 => p3710 h27 u0 h63 u1)
      have v5:= L3 F 137 153 169 p4307
      have v10:= L3 F 137 153 201 p4308
      have v132:= L3 F 20 149 212 (fun u0 u1 u2 => p4611 u0 h66 h73 u1 h78 h90 u2)
      have v32:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v127:= L2 F 36 165 (fun u0 u1 => p4985 u0 h66 h81 u1 h86 h90 h114)
      have v141:= L2 F 38 167 (fun u0 u1 => p5032 u0 h67 h81 u1 h87 h91 h115)
      have v180:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v39:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v229:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v183:= L4 F 72 136 201 216 (fun u0 u1 u2 u3 => p5812 u0 u1 h98 h99 u2 h104 u3)
      have v83:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v168:= L4 F 136 201 216 232 (fun u0 u1 u2 u3 => p5814 u0 h98 h99 u1 h104 u2 u3)
      have v37:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5906 u0 h98 h101 u1 h104 u2 u3)
      have v54:= L2 F 78 207 (fun u0 u1 => p5950 u0 h71 h99 h101 u1 h104 h111)
      have v51:= L2 F 207 238 (fun u0 u1 => p5952 h71 h99 h101 u0 h104 h111 u1)
      have v185:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v16:= L3 F 86 215 216 (fun u0 u1 u2 => p6131 u0 h75 h99 h105 u1 u2 h111)
      have v202:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v80:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v206:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v0:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v162:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v209:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v6:= L2 F 96 216 (fun u0 u1 => p6347 u0 h80 h104 u1 h111 h112 h128)
      have v169:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v8:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v12:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v19:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v213:= L3 F 110 206 239 (fun u0 u1 u2 => p6657 u0 h87 u1 h115 h117 u2 h127)
      have v91:= L3 F 112 232 236 (fun u0 u1 u2 => p6700 u0 h88 h104 u1 u2 h120 h128)
      have v22:= L3 F 112 232 238 (fun u0 u1 u2 => p6701 u0 h88 h104 u1 u2 h120 h128)
      have v186:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v43:= L3 F 118 214 247 (fun u0 u1 u2 => p6830 u0 h91 u1 h115 h121 u2 h127)
      have v170:= L4 F 120 216 232 244 (fun u0 u1 u2 u3 => p6873 u0 h92 u1 u2 u3 h124 h128)
      have v21:= L4 F 120 216 232 246 (fun u0 u1 u2 u3 => p6874 u0 h92 u1 u2 u3 h124 h128)
      have v92:= L2 F 237 245 (fun u0 u1 => p6949 h94 u0 u1 h126)
      have v189:= L6 F 25 41 87 153 169 215 p8702
      have v214:= L6 F 25 79 87 153 207 215 p9110
      have v249:= L4 F 25 97 121 153 (fun u0 u1 u2 u3 => p9219 u0 u1 u2 u3 h112 h124)
      have v256:= L4 F 77 97 113 205 (fun u0 u1 u2 u3 => p16017 u0 u1 u2 u3 h112 h120)
      have v264:= L4 F 85 97 113 213 (fun u0 u1 u2 u3 => p16426 u0 u1 u2 u3 h112 h120)
      have v110:= L4 F 85 97 121 213 (fun u0 u1 u2 u3 => p16429 u0 u1 u2 u3 h112 h124)
      have v175:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v1:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v9:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v7:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v18:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v27:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v203:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v34:= R v29 v13 19
      have v36:= R v127 v128 18
      have v4:= R v141 v142 19
      have v28:= R v1 v39 84
      have v11:= R v18 v54 103
      have v2:= R v27 (R (R v27 (R (R v185 v186 122) v80 108) 106) v162 110) 106
      have v3:= R v9 (R v183 v10 68) 100
      have v26:= R (R (R v18 v51 103) v24 39) v23 119
      have v33:= R v2 (R v132 v133 10) 42
      have v41:= R (R (R v9 (R (R v9 v83 100) v206 108) 100) (R (R v1 (R (R v180 v36 82) v5 68) 84) v63 20) 36) v61 116
      have v31:= R (R (R v9 v10 100) v42 36) v10 100
      have v46:= R v3 (R (R (R v1 (R v28 v5 68) 84) v86 20) v12 116) 36
      have v15:= R v7 (R (R v7 (R (R v7 v37 102) v209 110) 102) v19 118) 102
      have v25:= R (R (R (R (R (R (R v21 (R (R v43 (R v16 (R v22 (R v11 (R v213 v214 103) 39) 119) 43) 107) v44 59) 123) v46 60) v4 83) (R (R v22 v69 56) v23 119) 55) v0 108) v12 116) v41 56
      have v20:= R v11 (R v1 (R (R (R (R v29 (R v35 v138 151) 148) v13 19) v201 28) v38 7) 20) 39
      have v17:= R (R (R (R (R (R (R (R v21 (R v20 (R (R (R (R (R v28 (R v43 (R v16 v189 43) 107) 20) v5 68) v0 108) v4 83) v44 59) 84) 123) v0 108) v25 52) v26 55) (R v20 v8 84) 116) v26 55) v25 52) (R (R v6 v249 48) v0 108) 60
      have v40:= R v15 (R (R v3 (R (R v1 (R (R (R v39 v8 116) v4 83) v5 68) 84) (R (R (R v2 (R v6 (R (R (R v170 (R v91 v92 118) 122) v0 108) (R (R (R (R (R (R v42 v14 34) v94 40) (R (R v34 v218 28) v30 148) 164) v8 84) v12 52) v45 44) 116) 48) 42) (R (R v168 v169 116) v10 68) 100) (R (R v6 (R v2 (R (R v3 (R (R (R (R (R (R v15 (R (R (R v32 (R (R v31 (R v1 (R (R v34 v129 28) v30 148) 20) 164) v5 84) 68) v14 34) v33 74) 38) v110 106) (R (R v46 v4 83) v0 108) 52) v114 40) v17 12) v123 44) 36) v0 108) 42) 48) v0 108) 60) 20) 36) v0 108) 38
      exact finish (R (R v11 (R (R (R (R v175 (R v2 (R (R v203 (R v16 v202 108) 107) (R (R (R (R v211 v212 11) v90 28) v103 44) v107 10) 43) 42) 12) (R (R v3 (R v2 (R (R (R v6 (R (R (R v3 (R v40 (R (R (R v2 (R (R (R v15 (R (R (R (R v32 (R (R (R v187 v188 6) v135 54) (R v31 v250 164) 166) 68) v256 102) v14 34) v33 74) 38) (R v2 (R (R (R v7 (R v37 v19 118) 102) v144 38) v148 110) 42) 46) v264 106) 42) v17 12) (R v3 v101 36) 40) 56) 36) v0 108) (R v40 v41 56) 52) 48) v0 108) (R v6 v45 48) 44) 42) 36) v0 108) 76) (R (R (R (R v1 (R v229 v8 116) 84) (R (R v35 v38 7) v13 19) 20) v153 151) v24 55) 140) v4 83) 39) v36 82)
    have p600775 : (f 38 → ¬f 40 → ¬f 44 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False):= by
      intro h38 h40 h44 h79 h80 h88 h92 h96 h97 h104 h112 h120 h124 h126 h127
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h33 : ¬f 33:= fun tmp => p5659 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7022 h120 h124 h126 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h63 : f 63:= Classical.byContradiction (fun tmp => p17324 tmp h97 h127)
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v291:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v807:= L3 F 7 15 23 p144
      have v236:= L3 F 9 25 41 p212
      have v63:= L3 F 9 25 73 p213
      have v73:= L3 F 9 41 73 p215
      have v113:= L2 F 9 137 p232
      have v20:= L2 F 13 45 (fun u0 u1 => p321 u0 u1 h38)
      have v1650:= L2 F 13 141 p344
      have v2081:= L3 F 7 15 47 p359
      have v260:= L3 F 15 31 47 p362
      have v1537:= L3 F 15 47 79 p365
      have v271:= L2 F 15 143 p398
      have v1548:= L2 F 9 15 p416
      have v1988:= L2 F 13 49 p431
      have v1749:= L2 F 9 33 p435
      have v129:= L6 F 8 12 14 32 48 272 (fun u0 u1 u2 u3 u4 u5 => p449 u0 u1 u2 u3 u4 h40 u5)
      have v2098:= L4 F 21 25 29 85 p537
      have v254:= L4 F 5 21 25 85 p540
      have v55:= L4 F 21 25 53 85 p542
      have v285:= L4 F 21 25 85 149 p544
      have v311:= L4 F 21 53 85 149 p554
      have v1816:= L4 F 23 25 31 87 p583
      have v663:= L4 F 7 23 25 55 p585
      have v297:= L4 F 23 25 55 87 p588
      have v921:= L4 F 23 55 87 151 p610
      have v1167:= L4 F 23 25 151 153 p621
      have v57:= L7 F 8 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p668 u0 u1 u2 u3 u4 h44 u5 u6)
      have v75:= L7 F 8 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p669 u0 u1 u2 u3 u4 h44 u5 u6)
      have v1750:= L7 F 8 20 22 25 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 u0 u1 u2 u3 u4 h44 u5 u6)
      have v1748:= L7 F 20 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p671 u0 u1 u2 u3 u4 h44 u5 u6)
      have v951:= L2 F 273 281 p684
      have v294:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v2091:= L2 F 29 157 p731
      have v343:= L2 F 91 219 p737
      have v1752:= L2 F 259 283 p738
      have v1546:= L3 F 15 23 31 p813
      have v1814:= L3 F 25 31 33 p858
      have v2100:= L3 F 25 29 33 p868
      have v17:= L3 F 25 33 65 p878
      have v199:= L3 F 25 33 97 p879
      have v177:= L3 F 33 65 97 p884
      have v132:= L4 F 37 41 45 53 p985
      have v1722:= L4 F 37 41 53 165 p991
      have v2077:= L4 F 5 37 45 53 p995
      have v1736:= L4 F 37 45 53 165 p997
      have v141:= L4 F 39 41 47 55 p1035
      have v224:= L4 F 39 47 55 167 p1057
      have v227:= L8 F 8 36 41 48 56 104 168 296 p1126
      have v354:= L8 F 8 38 41 48 56 104 168 296 p1127
      have v1785:= L4 F 43 45 47 59 p1149
      have v96:= L8 F 12 36 45 48 60 108 172 300 p1245
      have v1410:= L8 F 12 42 45 48 60 108 172 300 p1247
      have v326:= L2 F 281 301 p1263
      have v1211:= L8 F 14 38 47 48 62 110 174 302 p1304
      have v655:= L3 F 41 47 49 p1333
      have v270:= L3 F 47 49 65 p1336
      have v148:= L3 F 41 45 49 p1343
      have v115:= L3 F 45 49 65 p1346
      have v526:= L3 F 45 49 113 p1349
      have v178:= L3 F 41 49 65 p1352
      have v373:= L3 F 41 49 113 p1355
      have v142:= L3 F 49 65 113 p1358
      have v1606:= L8 F 22 38 55 56 62 118 182 310 p1543
      have v1212:= L2 F 303 311 p1566
      have v1433:= L4 F 41 53 55 57 p1569
      have v320:= L4 F 25 53 55 57 p1570
      have v269:= L4 F 41 55 57 65 p1573
      have v66:= L4 F 25 55 57 65 p1574
      have v496:= L4 F 55 57 65 121 p1575
      have v1541:= L4 F 41 53 57 65 p1583
      have v146:= L4 F 25 53 57 65 p1584
      have v710:= L4 F 25 41 53 57 p1587
      have v714:= L4 F 41 53 57 121 p1588
      have v2150:= L4 F 25 53 57 121 p1590
      have v126:= L4 F 25 41 57 65 p1593
      have v665:= L3 F 59 61 123 p1638
      have v268:= L4 F 45 59 61 65 p1689
      have v144:= L4 F 45 53 61 65 p1703
      have v1363:= L4 F 53 61 65 125 p1705
      have v2046:= L8 F 28 44 52 58 61 124 188 316 p1724
      have v314:= L3 F 61 65 189 (fun u0 u1 u2 => p1731 u0 u1 u2 h96)
      have v1097:= L2 F 259 317 p1733
      have v67:= L3 F 55 63 65 (fun u0 u1 u2 => p1754 u0 u1 u2 h63)
      have v109:= L3 F 47 63 65 (fun u0 u1 u2 => p1757 u0 u1 u2 h63)
      have v216:= L3 F 47 55 63 (fun u0 u1 u2 => p1773 u0 u1 u2 h63)
      have v312:= L3 F 47 63 191 (fun u0 u1 u2 => p1780 u0 u1 h63 u2)
      have v2034:= L3 F 63 65 191 (fun u0 u1 u2 => p1790 u0 u1 u2 h96)
      have v1708:= L3 F 61 63 65 (fun u0 u1 u2 => p1811 u0 u1 u2 h96)
      have v1237:= L3 F 57 63 65 (fun u0 u1 u2 => p1815 u0 u1 u2 h96)
      have v1242:= L3 F 57 61 65 (fun u0 u1 u2 => p1825 u0 u1 u2 h96)
      have v194:= L3 F 61 65 129 (fun u0 u1 u2 => p1831 u0 u1 u2 h96)
      have v188:= L3 F 57 65 129 (fun u0 u1 u2 => p1837 u0 u1 u2 h96)
      have v195:= L3 F 49 65 129 (fun u0 u1 u2 => p1840 u0 u1 u2 h96)
      have v58:= L8 F 32 48 56 60 62 65 128 320 p1848
      have v145:= L2 F 281 321 p1855
      have v1382:= L2 F 297 321 p1859
      have v12:= L3 F 69 73 85 (fun u0 u1 u2 => p1953 u0 u1 h38 u2)
      have v190:= L3 F 69 85 93 (fun u0 u1 u2 => p1984 u0 h38 u1 u2)
      have v64:= L4 F 71 73 79 87 p2011
      have v124:= L6 F 8 68 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 u0 u1 u2 h40 h44 u3 u4 u5)
      have v844:= L6 F 8 70 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 u0 u1 u2 h40 h44 u3 u4 u5)
      have v110:= L6 F 8 68 70 73 200 328 (fun u0 u1 u2 u3 u4 u5 => p2114 u0 u1 u2 u3 h40 h44 u4 u5)
      have v1936:= L2 F 273 329 p2126
      have v46:= L2 F 281 329 p2128
      have v65:= L2 F 297 329 p2132
      have v281:= L2 F 301 329 p2133
      have v119:= L2 F 321 329 p2138
      have v577:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => p2175 h5 h33 u0 u1 u2 u3 h101 u4)
      have v1160:= L2 F 283 331 p2198
      have v97:= L6 F 12 68 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2245 u0 u1 h38 h40 u2 u3 u4 u5)
      have v1013:= L6 F 12 68 74 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2248 u0 u1 u2 h38 h40 u3 u4 u5)
      have v954:= L2 F 273 333 p2261
      have v122:= L2 F 281 333 p2263
      have v897:= L2 F 297 333 p2267
      have v767:= L2 F 301 333 p2268
      have v818:= L2 F 321 333 p2273
      have v40:= L2 F 329 333 p2275
      have v1728:= L7 F 14 70 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 u6 => p2312 u0 u1 u2 h40 u3 u4 u5 u6)
      have v961:= L2 F 329 335 p2341
      have v150:= L7 F 20 68 85 92 116 212 340 (fun u0 u1 u2 u3 u4 u5 u6 => p2514 u0 u1 u2 h44 u3 u4 u5 u6)
      have v446:= L2 F 281 341 p2532
      have v1787:= L2 F 329 341 p2544
      have v769:= L2 F 333 341 p2545
      have v280:= L3 F 87 95 119 (fun u0 u1 u2 => p2592 u0 u1 u2 h63)
      have v463:= L3 F 91 95 123 p2704
      have v131:= L3 F 85 91 93 (fun u0 u1 u2 => p2757 h38 u0 u1 u2)
      have v328:= L3 F 85 93 97 (fun u0 u1 u2 => p2767 h38 u0 u1 u2)
      have v1080:= L3 F 85 93 125 (fun u0 u1 u2 => p2777 h38 u0 u1 u2)
      have v191:= L3 F 29 85 93 (fun u0 u1 u2 => p2778 u0 h38 u1 u2)
      have v651:= L3 F 85 93 221 (fun u0 u1 u2 => p2779 h38 u0 u1 u2)
      have v121:= L3 F 87 95 97 (fun u0 u1 u2 => p2825 u0 u1 u2 h63)
      have v154:= L3 F 79 95 97 (fun u0 u1 u2 => p2828 u0 u1 u2 h63)
      have v153:= L3 F 95 97 223 (fun u0 u1 u2 => p2832 u0 u1 h63 u2)
      have v2051:= L3 F 79 87 95 (fun u0 u1 u2 => p2844 u0 u1 u2 h63)
      have v83:= L3 F 87 95 223 (fun u0 u1 u2 => p2848 u0 u1 h63 u2)
      have v1756:= L3 F 79 95 223 (fun u0 u1 u2 => p2851 u0 u1 h63 u2)
      have v276:= L3 F 95 97 223 (fun u0 u1 u2 => p2862 u0 u1 u2 h112)
      have v123:= L6 F 32 92 94 97 128 352 (fun u0 u1 u2 u3 u4 u5 => p2928 u0 h40 h44 u1 u2 u3 u4 u5)
      have v205:= L2 F 329 353 p2947
      have v139:= L4 F 73 105 113 121 p3199
      have v352:= L4 F 41 105 113 121 p3200
      have v242:= L4 F 105 113 121 233 p3201
      have v192:= L4 F 41 73 105 113 p3202
      have v292:= L4 F 41 105 113 233 p3204
      have v72:= L4 F 41 73 105 121 p3205
      have v1545:= L3 F 105 113 233 (fun u0 u1 u2 => p3217 u0 u1 u2 h120)
      have v159:= L3 F 45 109 113 (fun u0 u1 u2 => p3340 u0 h38 u1 u2)
      have v1947:= L3 F 109 113 237 (fun u0 u1 u2 => p3361 u0 u1 u2 h120)
      have v246:= L3 F 79 111 113 (fun u0 u1 u2 => p3398 u0 u1 u2 h63)
      have v149:= L3 F 47 111 113 (fun u0 u1 u2 => p3399 u0 u1 u2 h63)
      have v239:= L3 F 111 113 239 (fun u0 u1 u2 => p3400 u0 u1 h63 u2)
      have v296:= L3 F 47 111 239 (fun u0 u1 u2 => p3422 u0 u1 h63 u2)
      have v976:= L3 F 111 113 129 (fun u0 u1 u2 => p3472 u0 u1 u2 h120)
      have v978:= L3 F 109 113 129 (fun u0 u1 u2 => p3482 u0 u1 u2 h120)
      have v973:= L3 F 105 113 129 (fun u0 u1 u2 => p3488 u0 u1 u2 h120)
      have v237:= L7 F 48 104 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3502 u0 h40 u1 u2 u3 u4 u5 u6)
      have v514:= L2 F 301 369 p3514
      have v241:= L2 F 329 369 p3521
      have v2186:= L4 F 53 85 117 125 p3635
      have v2043:= L3 F 87 119 121 (fun u0 u1 u2 => p3686 u0 u1 u2 h63)
      have v85:= L3 F 87 119 247 (fun u0 u1 u2 => p3709 u0 u1 h63 u2)
      have v211:= L3 F 55 119 247 (fun u0 u1 u2 => p3710 u0 u1 h63 u2)
      have v1625:= L4 F 55 87 119 247 p3714
      have v305:= L3 F 105 119 121 (fun u0 u1 u2 => p3765 u0 u1 u2 h124)
      have v763:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
      have v940:= L3 F 105 121 129 (fun u0 u1 u2 => p3781 u0 u1 u2 h124)
      have v304:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
      have v1022:= L3 F 107 123 251 (fun u0 u1 u2 => p3847 u0 u1 h63 u2)
      have v1020:= L3 F 59 123 251 (fun u0 u1 u2 => p3850 u0 u1 h63 u2)
      have v1706:= L3 F 61 123 125 (fun u0 u1 u2 => p3915 u0 u1 u2 h126)
      have v1799:= L3 F 95 119 123 (fun u0 u1 u2 => p3990 u0 u1 u2 h63)
      have v37:= L6 F 62 94 110 118 128 382 (fun u0 u1 u2 u3 u4 u5 => p4010 u0 u1 u2 u3 h63 u4 h127 u5)
      have v346:= L6 F 62 94 110 122 128 382 (fun u0 u1 u2 u3 u4 u5 => p4011 u0 u1 u2 u3 h63 u4 h127 u5)
      have v151:= L6 F 62 110 118 122 128 382 (fun u0 u1 u2 u3 u4 u5 => p4013 u0 u1 u2 u3 h63 u4 h127 u5)
      have v950:= L2 F 273 383 p4020
      have v235:= L2 F 281 383 p4022
      have v1597:= L2 F 301 383 p4027
      have v702:= L2 F 321 383 p4032
      have v171:= L2 F 329 383 p4034
      have v175:= L2 F 333 383 p4035
      have v309:= L2 F 353 383 p4040
      have v293:= L3 F 65 125 129 (fun u0 u1 u2 => p4051 u0 u1 h63 u2)
      have v193:= L3 F 65 121 129 (fun u0 u1 u2 => p4055 u0 u1 h63 u2)
      have v185:= L3 F 97 113 129 (fun u0 u1 u2 => p4057 u0 u1 h63 u2)
      have v84:= L3 F 65 113 129 (fun u0 u1 u2 => p4058 u0 u1 h63 u2)
      have v98:= L3 F 65 97 129 (fun u0 u1 u2 => p4060 u0 u1 h63 u2)
      have v38:= L3 F 137 153 169 p4307
      have v137:= L3 F 137 153 201 p4308
      have v138:= L3 F 137 169 201 p4310
      have v2143:= L5 F 8 137 152 168 200 (fun u0 u1 u2 u3 u4 => p4319 u0 h66 h67 u1 u2 u3 u4)
      have v440:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => p4418 u0 h66 h69 u1 u2 u3 u4)
      have v1557:= L3 F 143 175 207 p4442
      have v272:= L2 F 137 143 p4486
      have v1651:= L3 F 136 140 142 (fun u0 u1 u2 => p4519 u0 u1 u2 h80 h88 h104)
      have v1383:= L4 F 21 149 153 181 p4598
      have v172:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
      have v1621:= L5 F 20 149 152 156 212 (fun u0 u1 u2 u3 u4 => p4614 u0 h66 h73 u1 u2 u3 u4)
      have v728:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
      have v225:= L4 F 151 153 183 215 p4635
      have v2233:= L4 F 23 151 153 183 p4636
      have v923:= L4 F 23 151 153 215 p4637
      have v757:= L4 F 22 151 182 214 (fun u0 u1 u2 u3 => p4658 u0 h67 h73 u1 h79 u2 u3)
      have v86:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v117:= L5 F 24 136 150 153 216 (fun u0 u1 u2 u3 u4 => p4707 u0 u1 u2 u3 h80 h92 u4)
      have v487:= L2 F 157 187 p4729
      have v49:= L3 F 156 186 218 (fun u0 u1 u2 => p4757 h69 h73 u0 h79 u1 u2)
      have v705:= L3 F 149 157 189 p4770
      have v706:= L3 F 149 157 221 p4771
      have v443:= L3 F 141 157 189 p4773
      have v313:= L3 F 157 189 221 p4776
      have v362:= L4 F 165 169 173 181 p4964
      have v1230:= L4 F 37 165 169 181 p4970
      have v1735:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
      have v1721:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
      have v259:= L4 F 167 169 175 183 p5002
      have v1578:= L4 F 39 167 169 175 p5005
      have v2232:= L4 F 39 167 169 183 p5008
      have v223:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v252:= L4 F 137 165 167 169 p5047
      have v180:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v89:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v174:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v441:= L4 F 141 165 173 189 p5163
      have v1941:= L6 F 44 164 170 173 188 236 (fun u0 u1 u2 u3 u4 u5 => p5177 u0 u1 u2 u3 h88 u4 u5)
      have v298:= L4 F 167 175 191 239 p5209
      have v2108:= L4 F 47 167 175 191 p5210
      have v1656:= L4 F 143 167 175 239 p5211
      have v564:= L6 F 46 142 166 175 190 238 (fun u0 u1 u2 u3 u4 u5 => p5219 u0 u1 u2 u3 h88 u4 u5)
      have v483:= L4 F 179 181 183 187 p5271
      have v703:= L4 F 149 165 181 189 p5344
      have v238:= L6 F 52 148 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5357 u0 u1 u2 u3 h92 u4 u5)
      have v286:= L6 F 52 164 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5358 u0 u1 u2 u3 h92 u4 u5)
      have v287:= L4 F 179 183 191 247 p5381
      have v585:= L4 F 151 167 183 191 p5389
      have v302:= L4 F 167 183 191 247 p5390
      have v758:= L4 F 55 151 183 191 p5393
      have v1623:= L4 F 55 183 191 247 p5394
      have v1881:= L4 F 151 167 183 247 p5395
      have v423:= L3 F 187 189 191 p5454
      have v1961:= L3 F 171 187 191 p5471
      have v1477:= L3 F 187 191 251 p5474
      have v1741:= L3 F 181 187 189 (fun u0 u1 u2 => p5497 u0 u1 u2 h96)
      have v1373:= L3 F 173 187 189 (fun u0 u1 u2 => p5498 u0 u1 u2 h96)
      have v197:= L2 F 187 189 (fun u0 u1 => p5500 u0 u1 h96 h126)
      have v485:= L3 F 181 187 189 (fun u0 u1 u2 => p5504 u0 u1 u2 h126)
      have v1739:= L3 F 157 181 189 (fun u0 u1 u2 => p5513 u0 u1 u2 h96)
      have v21:= L2 F 181 189 (fun u0 u1 => p5514 u0 u1 h96 h126)
      have v136:= L2 F 173 189 (fun u0 u1 => p5517 u0 u1 h96 h126)
      have v90:= L2 F 157 189 (fun u0 u1 => p5519 u0 u1 h96 h126)
      have v53:= L2 F 61 189 (fun u0 u1 => p5521 u0 u1 h96 h126)
      have v130:= L3 F 183 187 191 (fun u0 u1 u2 => p5540 u0 u1 u2 h96)
      have v532:= L3 F 175 187 191 (fun u0 u1 u2 => p5541 u0 u1 u2 h96)
      have v71:= L3 F 175 183 191 (fun u0 u1 u2 => p5545 u0 u1 u2 h96)
      have v1309:= L3 F 63 183 191 (fun u0 u1 u2 => p5548 u0 u1 u2 h96)
      have v1386:= L3 F 63 175 191 (fun u0 u1 u2 => p5551 u0 u1 u2 h96)
      have v152:= L5 F 62 174 182 186 191 (fun u0 u1 u2 u3 u4 => p5575 u0 h79 u1 u2 u3 u4 h127)
      have v206:= L3 F 65 189 191 (fun u0 u1 u2 => p5587 u0 u1 u2 h96)
      have v10:= L2 F 64 188 (fun u0 u1 => p5618 u0 h80 h88 h92 u1 h96 h128)
      have v28:= L2 F 64 190 (fun u0 u1 => p5619 u0 h80 h88 h92 u1 h96 h128)
      have v16:= L2 F 188 190 (fun u0 u1 => p5624 h80 h88 h92 u0 u1 h96 h128)
      have v230:= L4 F 72 136 201 232 (fun u0 u1 u2 u3 => p5811 u0 u1 h98 h99 u2 h104 u3)
      have v1717:= L4 F 72 136 201 216 (fun u0 u1 u2 u3 => p5812 u0 u1 h98 h99 u2 h104 u3)
      have v222:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v332:= L4 F 136 201 216 232 (fun u0 u1 u2 u3 => p5814 u0 h98 h99 u1 h104 u2 u3)
      have v1648:= L4 F 141 205 221 237 p5897
      have v321:= L4 F 78 142 207 238 (fun u0 u1 u2 u3 => p5949 u0 u1 h99 h101 u2 h104 u3)
      have v1221:= L4 F 78 142 207 222 (fun u0 u1 u2 u3 => p5950 u0 u1 h99 h101 u2 h104 u3)
      have v2078:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5951 u0 h99 h101 u1 h104 u2 u3)
      have v628:= L4 F 85 149 213 221 p6077
      have v2107:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v1561:= L5 F 148 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6088 u0 h98 h105 u1 u2 u3 u4)
      have v1864:= L4 F 151 215 223 247 p6120
      have v419:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v275:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v325:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v1202:= L3 F 215 217 223 (fun u0 u1 u2 => p6134 u0 u1 u2 h112)
      have v210:= L3 F 215 217 247 (fun u0 u1 u2 => p6135 u0 u1 u2 h124)
      have v42:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v189:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v1641:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
      have v31:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v1:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v1611:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
      have v93:= L3 F 219 221 223 p6183
      have v290:= L3 F 219 223 251 p6202
      have v342:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
      have v41:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v1312:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v1069:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v70:= L2 F 157 221 (fun u0 u1 => p6247 u0 u1 h112 h126)
      have v79:= L2 F 93 221 (fun u0 u1 => p6248 u0 u1 h112 h126)
      have v256:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v163:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v964:= L3 F 95 219 223 (fun u0 u1 u2 => p6272 u0 u1 u2 h112)
      have v1216:= L3 F 207 215 223 (fun u0 u1 u2 => p6273 u0 u1 u2 h112)
      have v2045:= L3 F 95 215 223 (fun u0 u1 u2 => p6276 u0 u1 u2 h112)
      have v1758:= L3 F 95 207 223 (fun u0 u1 u2 => p6279 u0 u1 u2 h112)
      have v289:= L5 F 94 206 214 218 223 (fun u0 u1 u2 u3 u4 => p6303 u0 h79 u1 u2 u3 u4 h127)
      have v925:= L3 F 97 217 223 (fun u0 u1 u2 => p6319 u0 u1 u2 h112)
      have v19:= L3 F 96 216 220 (fun u0 u1 u2 => p6346 u0 h80 h104 u1 u2 h112 h128)
      have v44:= L3 F 96 216 222 (fun u0 u1 u2 => p6347 u0 h80 h104 u1 u2 h112 h128)
      have v29:= L3 F 96 220 222 (fun u0 u1 u2 => p6348 u0 h80 h104 u1 u2 h112 h128)
      have v1861:= L4 F 96 216 220 222 (fun u0 u1 u2 u3 => p6349 u0 h80 u1 u2 u3 h112 h128)
      have v250:= L3 F 216 220 222 (fun u0 u1 u2 => p6352 h80 h104 u0 u1 u2 h112 h128)
      have v54:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v25:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v5:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v425:= L3 F 169 201 233 (fun u0 u1 u2 => p6519 u0 u1 u2 h120)
      have v924:= L3 F 105 169 233 (fun u0 u1 u2 => p6521 u0 u1 u2 h120)
      have v1919:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v187:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v81:= L2 F 173 237 (fun u0 u1 => p6599 u0 u1 h120 h126)
      have v24:= L2 F 109 237 (fun u0 u1 => p6600 u0 u1 h120 h126)
      have v660:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
      have v1180:= L3 F 111 175 239 (fun u0 u1 u2 => p6636 u0 u1 u2 h120)
      have v99:= L4 F 110 174 206 239 (fun u0 u1 u2 u3 => p6657 u0 u1 u2 h115 h117 u3 h127)
      have v1479:= L3 F 233 237 239 (fun u0 u1 u2 => p6665 u0 u1 u2 h120)
      have v357:= L3 F 113 237 239 (fun u0 u1 u2 => p6669 u0 u1 u2 h120)
      have v14:= L3 F 112 232 236 (fun u0 u1 u2 => p6700 u0 h88 h104 u1 u2 h120 h128)
      have v23:= L3 F 112 232 238 (fun u0 u1 u2 => p6701 u0 h88 h104 u1 u2 h120 h128)
      have v282:= L3 F 112 236 238 (fun u0 u1 u2 => p6702 u0 h88 h104 u1 u2 h120 h128)
      have v334:= L3 F 232 236 238 (fun u0 u1 u2 => p6706 h88 h104 u0 u1 u2 h120 h128)
      have v340:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v27:= L2 F 181 245 (fun u0 u1 => p6769 u0 u1 h124 h126)
      have v761:= L2 F 117 245 (fun u0 u1 => p6770 u0 u1 h124 h126)
      have v226:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v266:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
      have v100:= L4 F 118 182 214 247 (fun u0 u1 u2 u3 => p6830 u0 u1 u2 h115 h121 u3 h127)
      have v1475:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
      have v26:= L4 F 120 216 232 244 (fun u0 u1 u2 u3 => p6873 u0 h92 u1 u2 u3 h124 h128)
      have v77:= L4 F 120 216 232 246 (fun u0 u1 u2 u3 => p6874 u0 h92 u1 u2 u3 h124 h128)
      have v1943:= L4 F 120 216 244 246 (fun u0 u1 u2 u3 => p6876 u0 h92 u1 u2 u3 h124 h128)
      have v50:= L4 F 120 232 244 246 (fun u0 u1 u2 u3 => p6877 u0 h92 u1 u2 u3 h124 h128)
      have v186:= L4 F 122 186 218 251 (fun u0 u1 u2 u3 => p6915 u0 u1 u2 h117 h121 u3 h127)
      have v1821:= L3 F 189 245 251 (fun u0 u1 u2 => p6930 u0 u1 u2 h126)
      have v933:= L3 F 189 237 251 (fun u0 u1 u2 => p6933 u0 u1 u2 h126)
      have v203:= L3 F 221 237 245 (fun u0 u1 u2 => p6948 u0 u1 u2 h126)
      have v76:= L3 F 189 237 245 (fun u0 u1 u2 => p6949 u0 u1 u2 h126)
      have v299:= L3 F 189 221 245 (fun u0 u1 u2 => p6951 u0 u1 u2 h126)
      have v166:= L3 F 189 221 237 (fun u0 u1 u2 => p6954 u0 u1 u2 h126)
      have v1931:= L5 F 124 188 220 236 244 (fun u0 u1 u2 u3 u4 => p6958 u0 u1 u2 u3 u4 h126 h128)
      have v233:= L5 F 124 188 220 236 250 (fun u0 u1 u2 u3 u4 => p6960 u0 u1 u2 u3 u4 h126 h128)
      have v288:= L5 F 124 188 220 244 250 (fun u0 u1 u2 u3 u4 => p6961 u0 u1 u2 u3 u4 h126 h128)
      have v1474:= L5 F 124 188 236 244 250 (fun u0 u1 u2 u3 u4 => p6962 u0 u1 u2 u3 u4 h126 h128)
      have v2159:= L5 F 25 41 65 153 169 (fun u0 u1 u2 u3 u4 => p8693 u0 u1 u2 u3 u4 h96)
      have v344:= L5 F 25 47 65 153 175 (fun u0 u1 u2 u3 u4 => p8789 u0 u1 u2 u3 u4 h96)
      have v135:= L5 F 25 65 73 153 201 (fun u0 u1 u2 u3 u4 => p8981 u0 u1 u2 u3 h96 u4)
      have v653:= L4 F 25 65 153 205 (fun u0 u1 u2 u3 => p8983 u0 u1 h38 u2 h96 u3)
      have v1362:= L5 F 25 65 79 153 207 (fun u0 u1 u2 u3 u4 => p8984 u0 u1 u2 u3 h96 u4)
      have v1368:= L5 F 25 65 87 153 215 (fun u0 u1 u2 u3 u4 => p8987 u0 u1 u2 u3 h96 u4)
      have v80:= L4 F 25 65 97 153 (fun u0 u1 u2 u3 => p8991 u0 u1 u2 u3 h96 h112)
      have v317:= L4 F 25 65 113 153 (fun u0 u1 u2 u3 => p8995 u0 u1 u2 u3 h96 h120)
      have v1218:= L4 F 25 65 121 153 (fun u0 u1 u2 u3 => p8998 u0 u1 u2 u3 h96 h124)
      have v1783:= L5 F 25 73 97 153 201 (fun u0 u1 u2 u3 u4 => p9057 u0 u1 u2 u3 u4 h112)
      have v1694:= L4 F 25 97 113 153 (fun u0 u1 u2 u3 => p9216 u0 u1 u2 u3 h112 h120)
      have v300:= L4 F 25 97 121 153 (fun u0 u1 u2 u3 => p9219 u0 u1 u2 u3 h112 h124)
      have v999:= L5 F 37 65 123 165 251 (fun u0 u1 u2 u3 u4 => p9629 u0 u1 u2 u3 h96 u4)
      have v492:= L4 F 41 65 121 169 (fun u0 u1 u2 u3 => p10784 u0 u1 u2 u3 h96 h124)
      have v367:= L4 F 53 65 113 181 (fun u0 u1 u2 u3 => p13111 u0 u1 u2 u3 h96 h120)
      have v886:= L4 F 65 73 97 201 (fun u0 u1 u2 u3 => p14803 u0 u1 u2 h96 u3 h112)
      have v324:= L4 F 65 73 113 201 (fun u0 u1 u2 u3 => p14807 u0 u1 u2 h96 u3 h120)
      have v1697:= L4 F 65 73 125 201 (fun u0 u1 u2 u3 => p14812 u0 u1 u2 h96 u3 h126)
      have v244:= L3 F 65 113 205 (fun u0 u1 u2 => p14846 u0 h38 u1 h96 u2 h120)
      have v857:= L3 F 65 125 205 (fun u0 u1 u2 => p14851 u0 h38 u1 h96 u2 h126)
      have v1018:= L5 F 65 79 123 207 251 (fun u0 u1 u2 u3 u4 => p14868 u0 u1 u2 h96 u3 u4)
      have v586:= L4 F 65 85 97 213 (fun u0 u1 u2 u3 => p14893 u0 u1 u2 h96 u3 h112)
      have v439:= L4 F 65 85 113 213 (fun u0 u1 u2 u3 => p14897 u0 u1 u2 h96 u3 h120)
      have v1692:= L4 F 65 85 125 213 (fun u0 u1 u2 u3 => p14902 u0 u1 u2 h96 u3 h126)
      have v426:= L4 F 65 93 113 221 (fun u0 u1 u2 u3 => p14939 u0 u1 u2 h96 u3 h120)
      have v1994:= L4 F 65 95 113 223 (fun u0 u1 u2 u3 => p14951 u0 u1 u2 h96 u3 h120)
      have v337:= L3 F 65 97 113 (fun u0 u1 u2 => p14962 u0 u1 u2 h96 h112 h120)
      have v849:= L4 F 65 97 119 247 (fun u0 u1 u2 u3 => p14964 u0 u1 u2 h96 h112 u3)
      have v737:= L3 F 65 97 121 (fun u0 u1 u2 => p14965 u0 u1 u2 h96 h112 h124)
      have v1491:= L3 F 65 97 125 (fun u0 u1 u2 => p14967 u0 u1 u2 h96 h112 h126)
      have v428:= L4 F 65 113 117 245 (fun u0 u1 u2 u3 => p14997 u0 u1 u2 h96 h120 u3)
      have v1949:= L4 F 65 113 119 247 (fun u0 u1 u2 u3 => p14998 u0 u1 u2 h96 h120 u3)
      have v1963:= L3 F 65 113 121 (fun u0 u1 u2 => p14999 u0 u1 u2 h96 h120 h124)
      have v234:= L4 F 65 113 123 251 (fun u0 u1 u2 u3 => p15000 u0 u1 u2 h96 h120 u3)
      have v107:= L3 F 65 113 125 (fun u0 u1 u2 => p15001 u0 u1 u2 h96 h120 h126)
      have v1908:= L3 F 97 113 205 (fun u0 u1 u2 => p16017 h38 u0 u1 u2 h112 h120)
      have v1915:= L4 F 85 97 113 213 (fun u0 u1 u2 u3 => p16426 u0 u1 u2 u3 h112 h120)
      have v735:= L4 F 85 97 121 213 (fun u0 u1 u2 u3 => p16429 u0 u1 u2 u3 h112 h124)
      have v2:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v3:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v7:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v11:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v6:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v8:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v15:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v33:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v301:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v13:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v1755:= L4 F 78 86 206 214 p17343
      have v198:= R v28 v71 95
      have v229:= R v1717 v137 68
      have v87:= R v19 v31 108
      have v221:= R v96 v132 18
      have v155:= R v89 v25 116
      have v39:= R v10 v21 94
      have v88:= R v19 v79 110
      have v295:= R (R v11 v1578 87) v224 23
      have v48:= R v10 v136 94
      have v91:= R v14 v81 118
      have v134:= R (R v16 v2034 95) v21 94
      have v310:= R v49 v163 109
      have v284:= R v57 (R v96 v326 150) 140
      have v69:= R v49 v130 93
      have v47:= R v28 (R v10 v423 94) 95
      have v36:= R v124 v12 34
      have v111:= R (R v49 v90 78) v197 93
      have v213:= R v124 (R v97 v40 166) 164
      have v258:= R v57 v55 10
      have v319:= R v258 v199 16
      have v133:= R v7 (R v6 (R v1735 v1736 18) 26) 22
      have v128:= R v16 v136 94
      have v331:= R v294 (R v291 v1752 129) 141
      have v108:= R (R v58 v84 64) v142 24
      have v303:= R v50 v27 122
      have v330:= R v33 v2078 103
      have v92:= R v49 v532 93
      have v156:= R v3 (R (R v354 v141 19) v655 24) 20
      have v101:= R v15 v222 100
      have v263:= R v3 v180 84
      have v181:= R v15 (R v222 v54 116) 100
      have v164:= R v3 v89 84
      have v274:= R v33 v1221 103
      have v322:= R v321 v1557 71
      have v243:= R v11 (R v223 v224 19) 23
      have v228:= R v15 (R v230 v425 116) 100
      have v9:= R (R (R (R v3 v228 84) v236 20) v63 36) v113 68
      have v0:= R v301 (R (R v301 (R (R v2107 v340 122) v189 108) 106) v1312 110) 106
      have v82:= R v33 (R (R v33 v322 103) v660 119) 103
      have v60:= R (R v332 v54 116) v137 68
      have v105:= R (R (R v15 (R v3 (R (R (R v230 v242 116) v139 36) v138 68) 84) 100) v352 20) v139 36
      have v18:= R v15 v229 100
      have v62:= R (R (R (R v33 (R v11 v322 87) 103) v239 119) v149 23) v246 39
      have v30:= R (R v11 v296 23) v1180 87
      have v214:= R v243 v298 87
      have v173:= R (R v227 v148 24) v132 18
      have v176:= R v10 v76 94
      have v125:= R v13 (R (R v419 v225 75) v226 123) 107
      have v265:= R v16 v111 94
      have v232:= R (R v330 v154 39) v153 111
      have v147:= R (R (R v332 v1919 116) v138 68) v31 108
      have v22:= R v15 (R v101 v31 108) 100
      have v56:= R v8 v243 27
      have v217:= R v129 v950 136
      have v273:= R (R (R v8 (R v2 v2233 76) 91) (R (R v13 v921 43) v923 107) 27) v1167 12
      have v170:= R v3 (R (R v8 v2232 91) v295 27) 84
      have v335:= R (R v6 (R v0 (R (R (R v172 v21 90) v90 78) v311 10) 42) 26) v21 90
      have v45:= R (R v49 v70 78) v41 109
      have v339:= R v15 v36 36
      have v32:= R v258 v146 28
      have v35:= R v0 v328 42
      have v43:= R v10 (R v44 (R v19 (R (R (R v49 v93 109) v313 78) v47 93) 110) 111) 94
      have v184:= R v29 v163 111
      have v283:= R (R (R (R v1750 (R v1748 v1749 16) 4) v297 11) v320 28) v55 10
      have v240:= R v221 v373 24
      have v255:= R (R v57 v2098 10) v2100 16
      have v116:= R (R v10 v111 94) v163 109
      have v161:= R (R v97 v20 6) v159 54
      have v140:= R (R v173 v710 28) v236 4
      have v278:= R (R v1931 v27 122) v21 94
      have v315:= R v26 v299 122
      have v251:= R (R v172 v703 90) v705 78
      have v167:= R v223 v298 87
      have v212:= R v14 v187 118
      have v261:= R (R (R (R v15 v137 100) v124 36) v137 100) v113 4
      have v160:= R (R v23 v149 56) v296 119
      have v120:= R v36 v65 164
      have v94:= R v19 v70 110
      have v220:= R (R v303 (R (R v286 (R v16 v287 95) 89) v27 122) 123) v21 94
      have v262:= R v10 v335 94
      have v249:= R v3 (R v164 v38 68) 84
      have v165:= R (R v249 v72 20) v5 116
      have v336:= R (R (R v15 (R v101 v1611 108) 100) v292 116) v192 36
      have v106:= R (R v22 v192 36) v1545 116
      have v257:= R v140 v120 148
      have v201:= R (R (R v43 v300 48) v1218 32) v1 108
      have v183:= R v26 (R v14 v76 118) 122
      have v200:= R (R (R (R (R v18 (R v125 (R (R (R v123 (R (R (R v28 (R (R (R v11 (R (R v0 (R v36 v205 164) 42) (R (R (R v37 v160 55) (R (R v77 v85 123) v2043 60) 59) v5 116) 52) 23) v1309 31) v198 87) 95) v9 4) v309 191) 176) v35 46) v121 47) 43) 36) v199 16) v60 100) v1 108) v80 32
      have v207:= R v6 (R (R v0 (R (R (R v3 v257 20) v25 84) v5 52) 42) v9 4) 26
      have v323:= R (R (R v18 (R (R (R (R (R v19 (R (R (R (R (R v19 (R v315 (R (R v18 (R (R v43 (R (R (R (R v19 (R v44 (R (R (R v125 (R (R (R (R v3 (R (R (R (R (R v125 (R (R v11 (R v82 (R v289 v1362 103) 39) 87) v1368 107) 43) v1 108) (R (R v58 (R (R (R (R v33 (R v15 (R v844 v64 35) 36) 39) (R v3 (R v310 (R (R (R v6 (R v7 v140 22) 26) v1373 86) (R (R v49 v1739 78) v1741 93) 90) 93) 20) 103) v119 164) v1382 148) 160) (R (R v28 v312 95) v109 32) 31) 23) v126 28) v178 24) 20) v25 84) v9 4) (R v44 v83 111) 47) 43) v313 78) v93 109) 111) 110) v17 16) v314 30) v135 100) 32) v200 48) 36) v1 108) 116) 110) v200 48) v201 60) v1 108) (R v315 v5 116) 52) 110) v200 48) v1 108) v201 60) (R (R (R (R (R v7 (R v183 v207 116) 22) v21 90) v136 86) v60 100) (R (R (R v43 v185 48) v317 32) v1 108) 56) 64) 36) v201 60) v1 108
      have v327:= R (R v43 v317 32) v1 108
      have v51:= R (R (R (R v19 (R (R v16 (R v69 v41 109) 95) v94 78) 110) v323 94) v1 108) (R (R v10 v80 32) v323 94) 48
      have v316:= R (R v26 (R v14 v176 118) 122) v1 108
      have v209:= R (R (R v8 (R (R (R v3 (R (R v89 (R (R v180 (R (R (R v19 (R v23 (R (R (R v14 (R v16 (R v1651 (R (R (R (R v440 v441 86) v443 78) v1648 102) v1650 6) 70) 94) 118) v1656 71) v167 95) 119) 110) (R (R v23 (R v28 v167 95) 119) v80 32) 48) v1 108) 82) v295 19) 83) v38 68) 84) (R (R (R v101 (R (R v26 (R (R v14 (R v176 (R (R v19 v203 110) v80 48) 32) 118) v1 108) 122) v72 60) 36) v5 116) v1 108) 20) v5 116) 27) v51 91) (R v327 v1694 48) 56
      have v102:= R v0 (R (R (R v10 (R (R (R v18 (R (R (R v0 (R (R (R v250 v45 110) (R (R v36 (R (R (R v123 (R (R v316 (R (R (R v7 v207 22) v21 90) v48 86) 116) v185 56) 64) v205 176) v199 16) 164) v153 47) 111) v300 60) 42) (R v229 v1783 36) 100) v63 4) 36) v1 108) v47 93) 94) v80 32) v328 46) 42
      have v103:= R v11 (R (R (R (R (R v44 v102 48) v1 108) (R (R v0 (R (R (R v18 (R (R (R (R v8 (R (R v43 (R v19 (R (R (R (R (R v36 (R (R (R v8 (R (R (R v58 (R (R v16 (R (R v92 v41 109) v70 78) 95) v314 94) 30) v17 16) v66 28) 27) (R (R (R v213 (R v3 (R (R v14 v25 116) v24 118) 84) 54) v178 20) v1988 6) 24) v119 160) 164) v651 46) v653 102) v135 100) v67 31) 110) 32) (R v327 v102 48) 56) 27) v51 91) v63 4) v12 34) 36) v102 48) v1 108) 42) (R (R v18 (R v43 (R v19 (R (R (R (R (R (R v16 (R (R (R (R v7 (R v26 v207 116) 22) v299 122) v21 90) v128 86) 94) v92 95) v94 78) v93 109) v135 100) v193 60) 110) 32) 36) v1 108) 64) 111) v102 48) (R v11 v209 87) 52) 87
      have v345:= R v28 (R v152 v47 93) 95
      have v347:= R (R v8 (R v103 (R (R (R (R (R (R (R (R v77 (R v23 (R (R v99 (R v100 (R (R v44 v1216 111) (R v345 v80 32) 48) 107) 103) v211 59) 119) 123) v160 55) v209 87) (R (R (R (R v18 v165 36) (R v56 v209 87) 83) v51 91) v1 108) 60) (R v103 (R (R (R (R (R v3 (R (R v164 (R v56 (R (R v28 v2108 95) v344 32) 87) 83) v38 68) 84) (R (R v101 v292 116) v192 36) 20) v5 116) v1 108) v51 91) 23) 56) v5 116) v1 108) v216 31) 23) 27) v51 91
      have v74:= R (R v103 (R (R (R (R (R v8 (R v103 (R v345 v216 31) 23) 27) v51 91) (R (R (R (R (R v18 (R (R v103 (R (R v8 (R (R (R (R v0 (R v156 v120 148) 42) v9 4) v347 52) v66 28) 27) v51 91) 23) v135 100) 36) v1 108) (R (R v155 v2159 20) v38 68) 84) v56 83) v51 91) 32) (R (R v43 v102 48) v344 32) 87) v1 108) 23) v347 52
      have v169:= R v0 (R (R v6 v1383 90) v311 26) 42
      have v68:= R (R v11 v1386 87) v312 23
      have v157:= R (R (R v3 v155 84) v73 20) v113 68
      have v253:= R (R (R v263 (R v3 v38 84) 68) v72 20) v5 116
      have v168:= R v167 v585 91
      have v264:= R v0 (R (R v18 (R (R (R (R (R (R (R (R (R v6 (R v7 (R v86 (R (R (R v261 (R v3 (R (R v173 v714 28) v65 148) 20) 164) v38 84) v113 4) 68) 22) 26) v12 34) v262 74) v48 86) v39 90) v735 106) v737 32) (R (R v18 (R (R v0 (R (R v165 (R (R v253 (R v23 (R (R v3 (R (R v117 (R v86 (R (R (R v28 (R v16 (R v251 v586 106) 94) 32) v168 95) v169 10) 74) 75) v252 68) 84) v170 19) 119) 82) v72 20) 83) v5 116) 42) v74 12) 36) v1 108) 52) v74 12) 36) v1 108) 42
      have v95:= R (R (R v19 (R v44 (R (R v265 (R (R (R (R v19 (R v44 (R (R (R v0 (R v18 (R (R (R (R (R (R v8 (R (R (R v18 (R v11 (R v152 (R (R v47 (R (R (R v156 (R (R v155 v492 20) v38 68) 84) v496 28) v157 4) 32) v56 83) 93) 23) 36) v1 108) v68 31) 27) (R v120 v157 4) 148) v56 83) v92 87) v69 91) v60 100) 36) 42) (R (R v18 (R (R v0 (R (R v165 (R (R v253 (R v23 (R (R v3 (R (R v117 (R v86 (R (R (R (R v16 v251 94) v628 106) v169 10) v168 95) 74) 75) v252 68) 84) v170 19) 119) 82) v72 20) 83) v5 116) 42) v74 12) 36) v1 108) 52) v93 109) 111) 110) v94 78) v264 48) v1 108) 95) v93 109) 111) 110) v264 48) v1 108
      have v231:= R v123 (R v37 v309 191) 176
      have v333:= R (R (R (R v13 (R (R v100 (R v37 (R (R v11 v160 23) v71 87) 55) 91) v85 59) 43) v68 31) (R v37 v266 59) 107) v68 31
      have v202:= R (R (R v3 (R (R (R (R v23 v25 116) (R v89 (R v117 (R v168 v170 19) 75) 83) 119) v25 116) v38 68) 84) v74 12) v1 108
      have v182:= R (R (R v8 (R v11 (R v156 v269 28) 23) 27) v92 87) v69 91
      have v204:= R (R v18 (R v202 (R (R (R (R v0 (R v10 (R v316 (R (R (R (R (R (R (R v6 (R v7 (R v36 (R (R (R (R (R (R v96 (R v227 (R (R (R v282 (R v8 (R (R (R v99 (R (R v250 v116 111) v45 110) 103) v71 87) v30 55) 91) 119) v1433 27) v24 118) 28) 54) v281 150) v65 148) v132 18) v20 6) v148 24) 164) 22) 26) v25 84) v5 52) v53 30) v48 86) v39 90) v47 93) 116) 94) 42) v60 100) v95 60) v73 4) 20) 36) v1 108
      have v318:= R v204 (R (R (R v26 (R v14 (R (R v19 (R (R v23 (R (R (R (R v77 (R (R (R (R v14 (R (R (R v26 v176 122) v1 108) v95 60) 118) (R (R (R v231 (R (R (R (R v13 (R (R v275 (R (R v274 (R v8 (R (R (R v11 (R (R (R v164 (R (R (R (R (R (R v1606 v141 19) v216 31) (R v1211 v1212 151) 155) v141 19) v269 28) v270 24) 20) v271 7) v272 68) 23) v273 11) v56 83) 27) 71) v82 87) 75) v125 91) 107) v154 39) v276 111) v121 43) 47) v849 59) v177 16) 32) v35 46) v68 31) 123) v1 108) v95 60) v30 55) 119) v98 64) 48) v203 110) 118) 122) v1 108) v95 60) 32
      have v215:= R (R v0 (R v18 (R (R (R (R v28 (R v16 (R (R (R v183 (R (R v7 (R v6 (R (R (R (R v3 (R (R v173 v1541 28) v73 4) 20) (R v3 (R (R v124 v73 4) v65 164) 20) 148) v25 84) v5 52) 26) 22) v12 34) 116) v21 90) v128 86) 94) 32) (R (R (R v18 (R v0 (R v202 (R (R v204 (R v318 (R (R (R (R v19 (R (R (R v182 v120 148) v41 109) v94 78) 110) (R v318 (R (R v204 (R (R (R v18 (R v202 (R (R (R (R v0 (R (R (R (R (R v36 (R (R v123 (R (R (R v232 (R (R (R (R (R (R v152 (R v13 (R v275 v225 75) 107) 91) v82 87) v153 111) v154 39) v121 43) (R (R v13 v325 107) (R (R (R v1474 v1475 122) v1477 125) v1479 118) 123) 93) 119) v276 111) v121 43) 47) v205 176) 164) v1491 62) v98 64) v177 16) v35 46) 42) v60 100) v68 31) v73 4) 20) 36) v1 108) v206 94) 32) v5 52) 116) 48) v25 84) v5 52) 116) 32) v73 4) 20) 42) 36) v60 100) v1 108) 95) v95 60) v60 100) 36) 42) v1 108
      have v338:= R (R v215 (R (R (R (R (R (R (R v249 v336 20) v5 116) (R v26 (R v77 (R (R v3 (R (R (R v117 (R v86 (R v180 (R (R (R (R (R (R v133 (R v8 (R v10 (R v16 (R (R (R v757 v758 91) (R (R (R (R (R v1861 (R (R (R (R v231 v232 47) v177 16) v35 46) (R (R v330 v239 119) v246 39) 55) 48) v1864 111) v214 119) v67 31) v211 59) 107) (R v48 v84 32) 64) 95) 32) 27) 86) (R v172 v706 78) 110) v335 94) v169 10) v1881 91) v273 11) 82) 74) 75) v38 68) v27 90) 84) (R (R v26 v340 122) v1641 108) 106) 123) 122) 83) v336 20) (R (R v101 v139 36) v242 116) 60) v5 116) v74 12) 56) v1 108
      have v341:= R (R (R v18 (R v215 (R (R v0 (R (R (R (R (R (R (R (R v7 (R v86 (R v161 (R v261 v40 164) 166) 68) 22) v1908 102) v12 34) v262 74) v48 86) v35 46) v337 32) v1915 106) 42) v74 12) 56) 36) v1 108) v338 52
      have v4:= R (R (R v19 (R (R v265 (R v215 (R (R (R v43 (R v44 (R (R v18 (R (R (R (R v19 (R (R (R (R v0 (R (R (R (R (R (R v45 (R v11 (R (R (R (R (R v36 (R (R (R (R v37 (R (R (R (R v237 v149 55) v84 64) (R (R v7 (R (R v77 (R v1943 (R v1941 (R (R (R v3 (R v6 (R v1721 v1722 18) 26) 20) v27 90) v25 84) 82) 122) 116) v1947 118) 86) v1949 123) 54) (R (R (R (R (R v97 v79 46) v1069 102) v159 54) v20 6) v12 34) 22) 59) v241 184) v40 166) v171 191) 164) v157 4) v1961 85) v1963 60) v56 83) 23) 93) v92 87) v69 91) v206 94) v68 31) v338 52) 42) v62 55) v94 78) v41 109) 110) v142 24) v84 64) v324 100) 36) v1994 47) 111) 32) v341 48) v1 108) 56) 95) v41 109) 110) v1 108) v341 48
      have v208:= R v0 (R (R (R (R v97 (R v7 v20 22) 6) v81 86) v24 54) v12 34) 42
      have v59:= R v208 v187 102
      have v104:= R (R v50 (R v26 (R (R v13 (R v3 (R (R v333 (R (R (R (R (R v89 v924 116) (R v274 v272 71) 68) v2051 39) v83 111) (R (R v100 v85 59) v302 91) 83) 47) v5 116) 84) 43) v210 107) 108) 123) v5 116
      have v112:= R (R v151 (R v346 (R v13 (R (R (R (R v13 (R v325 v266 123) 107) (R (R (R v1755 v1756 39) v1758 103) v2045 107) 111) v280 43) v42 108) 107) 47) 59) (R v346 (R v151 v280 59) 47) 43
      have v267:= R (R v331 v254 2) v807 3
      have v308:= R (R (R (R (R v14 (R (R v23 (R (R v0 (R v22 (R (R v59 (R (R (R (R (R (R v2 (R v0 (R v10 (R (R (R (R (R v6 (R (R (R v150 (R v1561 v189 108) 106) v728 74) v55 10) 26) v76 122) v166 110) v90 78) v39 90) 94) 42) 12) v4 76) (R (R (R v7 (R (R v10 (R v28 (R (R (R v104 (R v6 (R v221 v148 24) 26) 20) v53 30) v39 90) 95) 94) v20 6) 22) v761 122) v763 60) 58) v767 150) v769 170) v175 191) 166) v12 34) 36) 42) v30 55) 119) v24 54) 118) v91 86) v5 116) (R (R v7 (R v14 (R v22 (R v59 (R (R v2 (R (R v0 (R (R (R (R v6 (R (R (R v23 (R (R (R (R (R v16 (R v112 (R (R (R (R (R v2 (R (R (R (R (R v0 (R (R v59 (R (R v97 (R v129 v954 136) 166) (R (R (R (R (R v58 (R (R v75 (R (R v57 (R v267 v268 29) 10) v255 14) 11) (R v151 (R v37 v463 47) 61) 45) 30) (R (R v75 v1546 11) v1548 4) 15) v122 140) v175 191) v818 160) 7) 166) v12 34) 42) v9 4) v24 54) v20 6) v17 16) 12) v4 76) v115 24) (R (R (R v50 v333 123) v1799 47) v305 60) 59) (R (R v2 (R (R v104 v126 20) v304 60) 12) v4 76) 28) 61) 95) v134 31) v21 94) v212 102) v30 55) 119) v175 191) v27 122) 90) v32 26) v122 140) v17 16) 42) v9 4) 12) v4 76) 166) 36) 118) 22) v91 86) 32) v5 116
      have v118:= R (R v2 (R (R v0 (R (R (R (R (R v33 (R (R v29 v45 110) v116 111) 103) v47 93) (R v6 (R v99 (R (R (R v110 (R v8 (R v283 v46 140) 27) 164) v198 91) v64 35) 87) 26) 39) v116 103) v39 90) 42) v9 4) 12) v4 76
      have v307:= R (R v0 (R (R (R (R (R v88 (R v29 (R (R v13 (R v22 (R v118 v31 100) 36) 43) v1202 107) 111) 108) v5 116) v35 48) v79 110) v190 34) 42) v30 55
      have v306:= R v7 (R (R (R (R v2 (R (R (R (R (R (R (R v3 (R v8 (R v6 (R v303 (R v220 (R (R (R v96 (R v37 v1597 191) 150) v85 59) v1230 18) 82) 123) 90) 91) 84) v1237 31) v146 26) v66 27) v126 20) v1242 30) v304 60) 12) v4 76) v5 116) v115 24) 22
      have v248:= R (R (R v2 (R (R v0 (R (R v37 (R v58 v702 160) 191) (R v37 (R (R (R v217 (R v57 (R v75 (R v267 (R (R v75 v1814 16) v1816 11) 15) 11) 10) 7) v235 140) v268 29) 191) 30) 42) v17 16) 12) v4 76) v115 24
      have v127:= R (R v22 (R (R v2 (R v0 (R v308 (R (R v23 (R v14 (R (R v307 (R (R v7 (R (R (R (R (R (R (R (R (R v88 (R v29 (R (R (R v13 (R (R (R (R (R (R (R v2 (R (R v0 (R v248 (R (R v50 (R (R v6 (R v32 (R (R v58 v145 160) v144 30) 140) 26) v27 90) 122) v85 123) 59) 42) v17 16) 12) v4 76) v115 24) (R (R v11 (R (R v82 (R v6 (R (R v32 (R v110 v46 164) 140) v64 35) 26) 39) v134 90) 87) v109 23) 31) (R (R (R v23 (R (R v14 (R (R v7 (R (R v308 (R v307 (R (R (R v29 (R v88 (R (R v13 (R (R (R v22 (R (R v2 (R v0 (R (R (R (R (R (R v3 (R v248 (R (R (R (R v8 (R v11 (R (R v174 v259 83) v133 82) 87) 91) v134 90) v109 23) v67 27) 31) 84) v72 20) v305 59) v9 4) v191 14) v131 45) 42) 12) v4 76) 36) v306 28) v83 47) 43) v42 107) 108) 111) v35 48) v79 110) 32) 46) v20 6) 22) v24 54) 118) v30 55) 119) v91 86) v5 116) 60) v306 28) v83 47) 43) v31 100) v42 107) 111) 108) v9 4) v35 48) v79 110) v190 34) v191 14) v131 45) v30 55) v20 6) 22) v17 16) 32) v24 54) 118) 119) v91 86) 46) 42) 12) v4 76) 36) v5 116
      have v218:= R (R (R v33 v321 103) (R (R v11 (R (R v564 v71 95) v259 83) 87) v1537 23) 39) v271 71
      have v329:= R v50 (R v26 (R (R v100 v210 107) v211 59) 108) 123
      have v279:= R v0 (R v10 (R (R (R v6 (R v7 (R (R (R v14 (R v23 (R v22 (R (R (R (R (R v22 (R v0 (R (R v14 (R (R (R (R (R v2 (R (R (R v213 v87 100) (R (R v2 (R (R v0 (R (R v14 (R v22 (R (R v208 (R (R (R (R v213 (R (R (R v26 v54 116) v31 108) (R v6 (R v2 (R v319 v2150 28) 12) 26) 60) 100) v122 140) v12 34) v76 122) 166) v24 54) 36) 118) v212 102) 42) v9 4) 12) v4 76) 48) v9 4) 12) v4 76) v212 102) v24 54) v166 110) 118) v12 34) 42) 36) (R (R v88 (R v29 (R (R (R v13 v118 43) v42 107) v87 100) 111) 108) v35 48) 46) v12 34) v30 55) v166 110) 36) 119) 118) (R (R v2 (R (R v0 (R (R (R v3 (R v15 v257 36) 20) v54 100) v25 84) 42) v9 4) 12) v4 76) 116) v20 6) 22) 26) v48 86) v39 90) 94) 42
      have v179:= R v279 v127 52
      have v34:= R v0 v339 42
      have v277:= R (R v2 (R (R (R (R (R v15 (R v228 v138 68) 100) (R (R v14 v59 118) v25 116) 36) (R v34 v40 164) 166) v147 100) v9 4) 12) v4 76
      have v162:= R (R (R v2 (R (R (R v0 (R v15 (R v34 (R (R (R (R (R v6 v278 90) v59 118) v32 26) v40 166) v46 140) 164) 36) 42) v9 4) v17 16) 12) v4 76) (R (R v181 (R v19 v886 48) 36) v31 108) 100
      have v114:= R v0 (R (R (R (R (R (R (R (R v2 (R (R (R v88 (R v29 (R (R (R (R v13 (R v34 (R (R (R (R (R (R v6 (R v8 (R (R (R v278 (R (R (R v288 (R (R (R (R v11 (R (R v7 (R (R v186 (R v289 (R (R (R (R (R (R v129 v1936 136) (R v1013 (R (R v577 (R v294 v1160 141) 165) v260 15) 37) 7) v1018 39) v1020 29) v1022 53) v20 6) 103) 61) v270 24) 22) v290 109) 23) v187 102) v81 86) v24 54) 125) (R v16 v71 95) 87) (R (R (R (R v238 (R v1621 v285 10) 74) v483 89) v485 94) v487 78) 93) 118) v21 94) v27 122) 91) 90) (R (R (R v75 v66 28) v297 11) v17 16) 27) v32 26) v40 166) v46 140) (R v29 v83 111) 47) 164) 43) v189 106) v31 100) v42 107) 111) 108) v9 4) v17 16) 12) v4 76) v35 48) v79 110) v1080 62) v190 34) v131 45) v191 14) 42
      have v52:= R (R v179 (R (R (R (R v3 (R v179 (R (R v2 (R (R (R v162 (R (R (R (R (R (R v16 (R v7 (R (R v6 v140 26) v21 90) 22) 94) v128 86) v182 95) (R (R v2 (R (R (R (R v34 (R (R (R v14 v54 116) (R v181 v59 36) 118) v31 108) 100) v65 164) v897 166) v9 4) 12) v4 76) 148) v70 78) v41 109) 110) (R (R v2 (R v179 (R (R (R v3 (R (R (R (R (R (R v15 (R v34 (R (R v0 (R (R (R v2 (R (R v34 (R (R (R v6 (R v58 v134 31) 90) v119 160) (R v15 (R (R v2 (R v0 (R (R v36 (R (R (R v150 v2186 58) v55 10) v1787 170) 164) v12 34) 42) 12) v4 76) 36) 26) 164) v17 16) 12) v4 76) v1692 106) 42) (R (R (R (R (R (R v112 (R v282 v30 119) 55) v208 118) v1706 61) v1708 31) v40 166) v171 191) 30) 164) 36) (R (R v181 v1697 36) v31 108) 100) v857 102) v9 4) v178 24) v126 28) 20) v277 84) v127 52) 32) 12) v4 76) 62) v9 4) 12) v4 76) 32) 20) v277 84) v127 52) v114 46) 32) v127 52
      have v245:= R (R v22 v54 116) v324 36
      have v219:= R (R (R (R v29 (R v233 (R (R v186 v290 109) v234 61) 125) 111) v45 110) v130 93) v337 48
      have v143:= R (R v52 (R (R (R (R v3 (R v10 (R v28 (R (R v174 (R (R v8 (R (R v334 (R v329 v76 122) 118) v214 119) 27) (R v28 (R v10 (R (R (R (R v69 (R (R (R (R v50 (R (R (R v334 (R v342 (R v99 v116 103) 111) 119) v1821 125) v76 118) 122) v343 45) v45 110) v302 123) 109) v198 87) v47 93) v90 78) 94) 95) 91) 83) (R (R v133 v136 86) v21 90) 82) 95) 94) 84) v106 20) v105 60) v62 55) 56) v5 116
      have v158:= R (R v2 (R v143 (R (R v8 (R (R (R (R v22 (R (R v0 (R v52 (R (R (R (R (R (R (R v6 (R (R v32 (R (R (R (R v108 (R (R (R (R (R v112 (R v16 (R v7 (R (R v104 (R (R v233 (R (R v150 v426 46) v428 58) 110) v81 118) 122) v234 125) 86) 95) 61) v144 22) v53 94) v439 106) (R (R v108 v1363 30) v67 31) 62) 30) v446 170) v235 191) v145 160) 140) v55 10) 26) (R v8 (R v329 v27 122) 27) 90) v12 34) v17 16) v62 55) v105 60) v106 20) 56) 42) v63 4) 36) v5 116) v67 31) v66 28) 27) (R (R v52 (R (R (R v13 (R (R v3 (R (R (R v2 (R v22 (R (R v0 (R v143 (R (R (R (R (R v6 (R (R v32 (R (R (R v110 (R (R (R v11 (R (R v108 (R (R (R v16 (R v7 (R v219 v81 118) 86) 95) v144 22) v53 94) 30) v109 31) 23) v82 87) v64 39) 35) v46 164) v145 160) 140) v146 28) 26) (R v143 (R v52 (R (R (R v2 (R (R v22 (R (R (R v3 (R (R (R (R (R (R (R (R v220 (R v16 (R (R v219 (R v104 (R v7 (R (R (R v217 v218 7) v20 6) v357 119) 22) 191) 118) v362 86) 95) 82) v21 94) v367 26) v27 122) v17 16) v142 24) v62 55) v105 60) 84) v106 20) v63 4) 36) v5 116) 12) v4 76) v107 62) 56) 32) 90) v12 34) v107 62) v17 16) 32) 42) v63 4) 36) 12) v4 76) v147 100) 84) v106 20) 43) (R (R v77 v226 123) v42 108) 107) v105 60) 56) v5 116) 91) 32) 12) v4 76
      have v247:= R v52 (R (R v7 (R (R (R (R (R (R v2 (R (R v10 (R v237 (R (R (R (R (R (R v6 (R (R v3 (R v0 (R v339 v147 100) 42) 84) v240 20) 26) v241 164) v514 150) v53 30) v20 6) v39 90) 184) 94) v9 4) 12) v4 76) v158 52) v62 55) v526 24) v159 54) 22) v48 86) 56
      have v61:= R v52 (R (R v2 (R (R (R (R v8 (R v247 (R (R (R (R (R v0 (R (R (R (R (R v15 (R v34 (R (R (R (R (R (R v108 (R v112 (R (R v75 (R (R v57 (R (R (R (R (R (R v2046 (R v291 v1097 129) 158) v254 2) v663 3) v665 29) v53 94) v161 22) 10) v32 26) 11) v255 14) 61) 30) v40 166) v46 140) v171 191) v119 160) v12 34) 164) 36) v244 102) v114 46) v245 100) v107 62) 42) v158 52) v17 16) v67 31) v66 28) 32) 27) (R v52 (R (R v247 (R (R v2 (R (R v0 (R (R (R (R (R v162 (R v15 (R v34 (R (R (R (R (R (R (R v7 v128 86) v161 22) v69 95) v40 166) v12 34) v70 78) v41 109) 164) 36) 110) v244 102) v114 46) v245 100) v107 62) 42) v9 4) 12) v4 76) 32) v158 52) 56) 91) v62 55) v9 4) 12) v4 76) 56
      have v78:= R (R v2 v9 12) v4 76
      have v196:= R (R v61 (R v0 (R (R v10 (R (R (R v6 (R (R v111 (R v7 (R (R (R (R v10 (R v61 (R v0 (R v279 (R (R (R v23 (R v14 (R v22 (R v183 (R (R (R (R (R (R (R v342 v343 45) (R v13 (R v118 v925 48) 43) 111) v31 100) v42 107) v12 34) v933 125) v30 55) 108) 36) 118) 119) v940 60) v5 116) 52) 42) 64) 94) (R (R (R (R (R v43 (R (R v29 (R (R v34 (R (R v15 (R (R (R (R (R v13 (R (R (R (R v33 (R v1728 v64 35) 39) (R (R (R v8 (R v3 v218 84) 91) v118 119) v240 20) 7) (R (R v2 (R v0 (R (R v10 (R v6 (R (R (R (R v13 (R (R (R v10 (R v49 v197 93) 94) (R v44 v256 111) 109) v42 108) 107) (R v319 v320 28) 48) v283 43) v90 78) 26) 94) v39 90) 42) 12) v4 76) 27) v12 34) 43) v281 150) v961 167) v46 140) v964 47) 36) v42 107) 164) v184 103) 111) v87 100) 108) v973 52) v185 48) v976 55) v978 54) 56) v20 6) v45 110) 22) 109) v53 30) 26) v47 93) v48 86) 94) v39 90) 42) 64) v78 4
      exact finish (R (R v61 (R (R v2 (R v0 (R v196 (R (R (R (R v16 (R (R (R v111 (R (R v6 (R (R (R v29 (R v32 (R v33 (R v15 (R (R (R v13 (R (R v110 v12 34) v64 35) 43) v46 164) v256 107) 36) 39) 140) 111) v87 100) v184 103) 26) v45 110) 109) v21 90) v197 93) 94) (R v61 (R v196 (R (R (R (R v61 (R v196 (R (R (R (R (R (R (R (R v2 (R (R (R v0 (R v23 (R v14 (R (R (R v7 (R (R (R v8 (R (R (R v50 (R v26 (R (R v13 (R (R v100 v1623 91) v1625 59) 43) v210 107) 108) 123) (R (R (R v6 (R (R (R (R (R v263 v2143 68) v174 84) (R (R v284 v132 18) v55 10) 20) v87 100) v133 82) 26) v203 110) v27 90) 122) v214 83) 27) (R v7 (R (R (R (R v22 (R v61 (R (R (R (R (R (R v2 (R (R (R v0 (R (R (R v11 (R v99 (R (R v29 (R (R v310 (R (R (R (R v7 (R (R v61 (R (R (R (R (R (R (R v2 (R (R (R v0 (R v6 (R (R v50 (R v288 (R (R v186 (R v238 (R v286 (R (R v284 v999 18) v285 10) 82) 74) 61) v287 89) 125) 123) v27 122) 90) 42) v78 4) v17 16) 12) v4 76) v293 62) v188 28) v193 60) v194 30) v195 24) 64) v206 94) 22) v130 93) (R (R v32 (R (R (R v2 (R v57 (R v129 v951 136) 140) 12) v4 76) (R (R (R (R (R v96 (R (R v7 (R (R v0 (R (R v59 (R v1410 (R (R v331 v1785 29) v131 45) 21) 46) v24 54) 42) v20 6) 22) v2077 2) 18) v260 15) v2081 3) v122 166) v326 150) 7) 140) v55 10) 26) v2091 14) 78) v184 109) 111) v45 110) 103) 23) v130 93) v71 87) 42) v78 4) v17 16) 12) v4 76) v98 48) v188 28) v194 30) v195 24) 64) 36) v30 55) v24 54) v20 6) 22) 91) v20 6) 22) v24 54) v91 86) 118) 119) 42) v78 4) v17 16) 12) v4 76) v98 48) v84 56) v188 28) v193 60) v194 30) v195 24) 32) 64) (R (R (R (R v34 (R (R v3 (R (R v162 (R (R v182 v70 78) v41 109) 110) v65 148) 20) v114 46) 164) v54 100) v25 84) v5 52) 116) v78 4) v293 62) 32) 64) 95) v98 48) v17 16) 32) 42) 12) v4 76) 64) v78 4)
    dsimp only
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p601053
    · exact p602209
    · exact p600874
    · exact p602762
    · exact p600800
    · exact p600775
  have resultB : ∀ m ∈ ([662247732249915130834586356385012797448] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
    have p13 : (f 2 → f 3 → False):= fun t2 t3 => upper 1 2 3 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t3 (alt 0 (by simp) (by decide))
    have p81 : (f 2 → f 10 → f 18 → False):= fun t2 t10 t18 => upper 2 1 10 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t18
    have p82 : (f 2 → f 10 → f 34 → False):= fun t2 t10 t34 => upper 2 1 10 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t34
    have p107 : (f 2 → ¬f 4 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 66 → ¬f 130 → False):= fun n2 n4 n6 n10 n18 n34 n66 n130 => lowFive 1 3 5 9 17 33 0 (by decide +kernel) n2 n66 n130 n4 n6 n10 n18 n34
    have p148 : (f 3 → f 11 → f 19 → False):= fun t3 t11 t19 => upper 3 1 11 19 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t19
    have p149 : (f 3 → f 11 → f 35 → False):= fun t3 t11 t35 => upper 3 1 11 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t35
    have p151 : (f 3 → f 19 → f 35 → False):= fun t3 t19 t35 => upper 3 1 19 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t19 t35
    have p315 : (f 2 → f 6 → f 22 → False):= fun t2 t6 t22 => upper 6 2 8 22 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t22
    have p319 : (f 6 → f 14 → f 38 → False):= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
    have p335 : (¬f 2 → ¬f 5 → f 6 → ¬f 14 → ¬f 22 → ¬f 38 → ¬f 70 → ¬f 134 → False):= fun n2 n5 n6 n14 n22 n38 n70 n134 => lowFive 5 1 4 13 21 37 7 (by decide +kernel) n6 n70 n134 n2 n5 n14 n22 n38
    have p360 : (f 3 → f 7 → f 39 → False):= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
    have p363 : (f 7 → f 15 → f 39 → False):= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
    have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
    have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
    have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
    have p441 : (f 16 → f 40 → False):= fun t16 t40 => upper 8 16 40 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t40 (alt 7 (by simp) (by decide))
    have p454 : (f 24 → f 88 → False):= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
    have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
    have p551 : (f 2 → f 10 → f 26 → f 42 → False):= fun t2 t10 t26 t42 => upper 10 2 26 42 (by decide) t10 t2 t26 t42
    have p556 : (¬f 2 → ¬f 9 → f 10 → ¬f 14 → ¬f 26 → ¬f 42 → ¬f 74 → ¬f 138 → False):= fun n2 n9 n10 n14 n26 n42 n74 n138 => lowFive 9 1 8 13 25 41 11 (by decide +kernel) n10 n74 n138 n2 n9 n14 n26 n42
    have p564 : (f 10 → f 12 → f 42 → f 44 → False):= square 10 12 42 44 (by unfold near; decide)
    have p572 : (f 129 → f 138 → False):= exclude 0 9 (by decide +kernel)
    have p581 : (f 3 → f 11 → f 12 → f 15 → False):= fun t3 t11 t12 t15 => upper 11 3 12 15 (by decide) t11 t3 t12 t15
    have p582 : (f 11 → f 12 → f 15 → f 27 → False):= fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
    have p584 : (f 11 → f 12 → f 15 → f 75 → False):= fun t11 t12 t15 t75 => upper 11 12 15 75 (by decide) t11 t12 t15 t75
    have p590 : (f 11 → f 12 → f 43 → f 75 → False):= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
    have p620 : (f 11 → f 12 → f 43 → f 44 → False):= square 11 12 43 44 (by unfold near; decide)
    have p672 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
    have p673 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
    have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
    have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
    have p700 : (f 14 → f 45 → False):= fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
    have p750 : (f 10 → f 14 → f 30 → False):= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
    have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
    have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False):= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
    have p862 : (f 15 → f 16 → f 32 → False):= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
    have p863 : (f 15 → f 16 → f 48 → False):= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
    have p872 : (f 14 → f 16 → f 32 → False):= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
    have p873 : (f 14 → f 16 → f 48 → False):= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
    have p986 : (f 2 → f 18 → f 20 → f 22 → False):= fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
    have p987 : (f 18 → f 20 → f 22 → f 50 → False):= fun t18 t20 t22 t50 => upper 18 20 22 50 (by decide) t18 t20 t22 t50
    have p988 : (f 18 → f 20 → f 22 → f 82 → False):= fun t18 t20 t22 t82 => upper 18 20 22 82 (by decide) t18 t20 t22 t82
    have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
    have p990 : (f 18 → f 20 → f 26 → f 50 → False):= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
    have p992 : (f 2 → f 18 → f 20 → f 50 → False):= fun t2 t18 t20 t50 => upper 18 2 20 50 (by decide) t18 t2 t20 t50
    have p1006 : (¬f 2 → ¬f 17 → f 18 → ¬f 22 → ¬f 26 → ¬f 50 → ¬f 82 → ¬f 146 → False):= fun n2 n17 n18 n22 n26 n50 n82 n146 => lowFive 17 1 16 21 25 49 19 (by decide +kernel) n18 n82 n146 n2 n17 n22 n26 n50
    have p1022 : (f 129 → f 146 → False):= exclude 0 17 (by decide +kernel)
    have p1024 : (f 134 → f 146 → False):= exclude 5 17 (by decide +kernel)
    have p1036 : (f 3 → f 19 → f 20 → f 23 → False):= fun t3 t19 t20 t23 => upper 19 3 20 23 (by decide) t19 t3 t20 t23
    have p1037 : (f 19 → f 20 → f 23 → f 51 → False):= fun t19 t20 t23 t51 => upper 19 20 23 51 (by decide) t19 t20 t23 t51
    have p1038 : (f 19 → f 20 → f 23 → f 83 → False):= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
    have p1039 : (f 3 → f 19 → f 20 → f 27 → False):= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
    have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
    have p1042 : (f 3 → f 19 → f 20 → f 51 → False):= fun t3 t19 t20 t51 => upper 19 3 20 51 (by decide) t19 t3 t20 t51
    have p1065 : (¬f 3 → ¬f 17 → f 19 → ¬f 23 → ¬f 27 → ¬f 51 → ¬f 83 → ¬f 147 → False):= fun n3 n17 n19 n23 n27 n51 n83 n147 => lowFive 18 2 16 22 26 50 19 (by decide +kernel) n19 n83 n147 n3 n17 n23 n27 n51
    have p1082 : (f 129 → f 147 → False):= exclude 0 18 (by decide +kernel)
    have p1129 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
    have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
    have p1132 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n52 n148 => lowSix 19 3 17 18 23 27 51 (by decide +kernel) n20 n148 n4 n18 n19 n24 n28 n52
    have p1139 : (f 130 → f 148 → False):= exclude 1 19 (by decide +kernel)
    have p1142 : (f 136 → f 148 → False):= exclude 7 19 (by decide +kernel)
    have p1250 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
    have p1261 : (f 136 → f 150 → False):= exclude 7 21 (by decide +kernel)
    have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
    have p1283 : (f 19 → f 21 → f 23 → f 31 → False):= fun t19 t21 t23 t31 => upper 23 19 21 31 (by decide) t23 t19 t21 t31
    have p1285 : (f 19 → f 21 → f 23 → f 55 → False):= fun t19 t21 t23 t55 => upper 23 19 21 55 (by decide) t23 t19 t21 t55
    have p1290 : (f 7 → f 21 → f 23 → f 55 → False):= fun t7 t21 t23 t55 => upper 23 7 21 55 (by decide) t23 t7 t21 t55
    have p1307 : (¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n19 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 18 20 23 30 54 6 (by decide +kernel) n23 n87 n151 n19 n21 n24 n31 n55
    have p1313 : (f 23 → f 31 → f 55 → f 63 → False):= square 23 31 55 63 (by unfold near; decide)
    have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
    have p1418 : (¬f 9 → ¬f 17 → f 25 → ¬f 27 → ¬f 29 → ¬f 57 → ¬f 89 → ¬f 153 → False):= fun n9 n17 n25 n27 n29 n57 n89 n153 => lowFive 24 8 16 26 28 56 25 (by decide +kernel) n25 n89 n153 n9 n17 n27 n29 n57
    have p1441 : (f 141 → f 153 → False):= exclude 12 24 (by decide +kernel)
    have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
    have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
    have p1504 : (f 148 → f 154 → False):= exclude 19 25 (by decide +kernel)
    have p1505 : (f 150 → f 154 → False):= exclude 21 25 (by decide +kernel)
    have p1549 : (f 27 → f 28 → f 31 → f 32 → False):= square 27 28 31 32 (by unfold near; decide)
    have p1552 : (f 27 → f 31 → f 59 → f 63 → False):= square 27 31 59 63 (by unfold near; decide)
    have p1560 : (f 140 → f 155 → False):= exclude 11 26 (by decide +kernel)
    have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
    have p1595 : (f 20 → f 28 → f 32 → f 92 → False):= fun t20 t28 t32 t92 => upper 28 20 32 92 (by decide) t28 t20 t32 t92
    have p1596 : (f 12 → f 28 → f 32 → f 60 → False):= fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
    have p1597 : (f 12 → f 28 → f 32 → f 92 → False):= fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
    have p1691 : (f 29 → f 30 → f 32 → f 62 → False):= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
    have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
    have p1710 : (f 14 → f 30 → f 32 → f 62 → False):= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
    have p1712 : (f 30 → f 32 → f 62 → f 94 → False):= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
    have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
    have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
    have p1719 : (f 14 → f 22 → f 30 → f 62 → False):= fun t14 t22 t30 t62 => upper 30 14 22 62 (by decide) t30 t14 t22 t62
    have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
    have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
    have p1750 : (f 29 → f 31 → f 32 → f 63 → False):= fun t29 t31 t32 t63 => upper 31 29 32 63 (by decide) t31 t29 t32 t63
    have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
    have p1755 : (f 27 → f 31 → f 32 → f 95 → False):= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
    have p1756 : (f 15 → f 23 → f 31 → f 32 → False):= fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
    have p1758 : (f 23 → f 31 → f 32 → f 95 → False):= fun t23 t31 t32 t95 => upper 31 23 32 95 (by decide) t31 t23 t32 t95
    have p1759 : (f 15 → f 31 → f 32 → f 63 → False):= fun t15 t31 t32 t63 => upper 31 15 32 63 (by decide) t31 t15 t32 t63
    have p1761 : (f 31 → f 32 → f 63 → f 95 → False):= fun t31 t32 t63 t95 => upper 31 32 63 95 (by decide) t31 t32 t63 t95
    have p1767 : (f 23 → f 29 → f 31 → f 63 → False):= fun t23 t29 t31 t63 => upper 31 23 29 63 (by decide) t31 t23 t29 t63
    have p1789 : (f 31 → f 32 → f 63 → f 64 → False):= square 31 32 63 64 (by unfold near; decide)
    have p1807 : (f 28 → f 30 → f 31 → f 32 → False):= fun t28 t30 t31 t32 => upper 32 28 30 31 (by decide) t32 t28 t30 t31
    have p1835 : (f 16 → f 28 → f 32 → f 64 → False):= fun t16 t28 t32 t64 => upper 32 16 28 64 (by decide) t32 t16 t28 t64
    have p1841 : (f 16 → f 32 → f 64 → f 96 → False):= fun t16 t32 t64 t96 => upper 32 16 64 96 (by decide) t32 t16 t64 t96
    have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
    have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
    have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
    have p1846 : (¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
    have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
    have p1853 : (f 136 → f 160 → False):= exclude 7 31 (by decide +kernel)
    have p1861 : (f 151 → f 160 → False):= exclude 22 31 (by decide +kernel)
    have p1862 : (f 154 → f 160 → False):= exclude 25 31 (by decide +kernel)
    have p1863 : (f 155 → f 160 → False):= exclude 26 31 (by decide +kernel)
    have p1954 : (f 34 → f 36 → f 38 → f 50 → False):= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
    have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
    have p1964 : (f 2 → f 34 → f 38 → f 42 → False):= fun t2 t34 t38 t42 => upper 34 2 38 42 (by decide) t34 t2 t38 t42
    have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
    have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
    have p2112 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n44 n52 n100 n164 => lowFive 35 3 33 34 43 51 39 (by decide +kernel) n36 n100 n164 n4 n34 n35 n44 n52
    have p2113 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n52 n100 n164 => lowFive 35 3 33 34 39 51 43 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n52
    have p2115 : (¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n34 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 33 34 39 43 51 3 (by decide +kernel) n36 n100 n164 n34 n35 n40 n44 n52
    have p2134 : (f 151 → f 164 → False):= exclude 22 35 (by decide +kernel)
    have p2136 : (f 155 → f 164 → False):= exclude 26 35 (by decide +kernel)
    have p2141 : (f 37 → f 38 → f 39 → f 45 → False):= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
    have p2142 : (f 37 → f 38 → f 39 → f 53 → False):= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
    have p2215 : (f 34 → f 37 → f 38 → f 46 → False):= fun t34 t37 t38 t46 => upper 38 34 37 46 (by decide) t38 t34 t37 t46
    have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
    have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n102 n166 => lowFive 37 5 33 36 39 45 53 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n46
    have p2269 : (f 151 → f 166 → False):= exclude 22 37 (by decide +kernel)
    have p2313 : (¬f 7 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
    have p2317 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n55 n167 => lowSix 38 6 34 36 39 46 54 (by decide +kernel) n39 n167 n7 n35 n37 n40 n47 n55
    have p2342 : (f 166 → f 167 → False):= exclude 37 38 (by decide +kernel)
    have p2346 : (f 38 → f 39 → f 40 → False):= fun t38 t39 t40 => upper 40 8 38 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t39
    have p2350 : (f 36 → f 39 → f 40 → False):= fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
    have p2355 : (f 39 → f 40 → f 56 → False):= fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
    have p2363 : (f 38 → f 40 → f 48 → False):= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
    have p2365 : (f 38 → f 40 → f 56 → False):= fun t38 t40 t56 => upper 40 8 38 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t56
    have p2374 : (f 40 → f 48 → f 56 → False):= fun t40 t48 t56 => upper 40 8 48 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t48 t56
    have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
    have p2510 : (f 10 → f 34 → f 42 → f 58 → False):= fun t10 t34 t42 t58 => upper 42 10 34 58 (by decide) t42 t10 t34 t58
    have p2519 : (¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n34 n41 n42 n44 n46 n58 n106 n170 => lowFive 41 33 40 43 45 57 9 (by decide +kernel) n42 n106 n170 n34 n41 n44 n46 n58
    have p2542 : (f 160 → f 170 → False):= exclude 31 41 (by decide +kernel)
    have p2560 : (f 43 → f 44 → f 59 → f 107 → False):= fun t43 t44 t59 t107 => upper 43 44 59 107 (by decide) t43 t44 t59 t107
    have p2566 : (f 35 → f 41 → f 43 → f 59 → False):= fun t35 t41 t43 t59 => upper 43 35 41 59 (by decide) t43 t35 t41 t59
    have p2578 : (f 11 → f 35 → f 43 → f 59 → False):= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
    have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
    have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
    have p2608 : (f 155 → f 171 → False):= exclude 26 42 (by decide +kernel)
    have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
    have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
    have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
    have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
    have p2633 : (f 12 → f 42 → f 44 → f 48 → False):= fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
    have p2638 : (f 12 → f 42 → f 44 → f 60 → False):= fun t12 t42 t44 t60 => upper 44 12 42 60 (by decide) t44 t12 t42 t60
    have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
    have p2644 : (f 12 → f 44 → f 48 → f 60 → False):= fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
    have p2647 : (f 12 → f 36 → f 44 → f 60 → False):= fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
    have p2694 : (f 45 → f 46 → f 61 → False):= fun t45 t46 t61 => upper 45 13 46 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t61
    have p2713 : (f 37 → f 45 → f 61 → False):= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
    have p2758 : (f 42 → f 45 → f 46 → f 62 → False):= fun t42 t45 t46 t62 => upper 46 42 45 62 (by decide) t46 t42 t45 t62
    have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
    have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
    have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
    have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
    have p2780 : (f 14 → f 42 → f 46 → f 62 → False):= fun t14 t42 t46 t62 => upper 46 14 42 62 (by decide) t46 t14 t42 t62
    have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
    have p2783 : (f 14 → f 38 → f 46 → f 62 → False):= fun t14 t38 t46 t62 => upper 46 14 38 62 (by decide) t46 t14 t38 t62
    have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
    have p2791 : (¬f 14 → ¬f 38 → ¬f 42 → ¬f 45 → f 46 → ¬f 48 → ¬f 110 → ¬f 174 → False):= fun n14 n38 n42 n45 n46 n48 n110 n174 => lowFive 45 13 37 41 44 47 61 (by decide +kernel) n46 n110 n174 n14 n38 n42 n45 n48
    have p2803 : (f 141 → f 174 → False):= exclude 12 45 (by decide +kernel)
    have p2847 : (f 15 → f 43 → f 47 → f 63 → False):= fun t15 t43 t47 t63 => upper 47 15 43 63 (by decide) t47 t15 t43 t63
    have p2891 : (f 46 → f 47 → f 48 → f 112 → False):= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
    have p2911 : (f 16 → f 46 → f 48 → f 112 → False):= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
    have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
    have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
    have p2950 : (f 170 → f 176 → False):= exclude 41 47 (by decide +kernel)
    have p3011 : (f 141 → f 177 → False):= exclude 12 48 (by decide +kernel)
    have p3025 : (f 169 → f 177 → False):= exclude 40 48 (by decide +kernel)
    have p3137 : (¬f 19 → ¬f 35 → f 51 → ¬f 52 → ¬f 55 → ¬f 59 → ¬f 115 → ¬f 179 → False):= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
    have p3180 : (f 36 → f 51 → f 52 → f 56 → False):= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
    have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
    have p3190 : (f 36 → f 50 → f 52 → f 56 → False):= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
    have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
    have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
    have p3244 : (f 53 → f 54 → f 55 → False):= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
    have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
    have p3270 : (f 21 → f 53 → f 61 → False):= fun t21 t53 t61 => upper 53 21 49 61 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t61
    have p3319 : (f 53 → f 54 → f 56 → f 62 → False):= fun t53 t54 t56 t62 => upper 54 53 56 62 (by decide) t54 t53 t56 t62
    have p3328 : (f 22 → f 53 → f 54 → f 62 → False):= fun t22 t53 t54 t62 => upper 54 22 53 62 (by decide) t54 t22 t53 t62
    have p3330 : (f 22 → f 38 → f 53 → f 54 → False):= fun t22 t38 t53 t54 => upper 54 22 38 53 (by decide) t54 t22 t38 t53
    have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
    have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
    have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
    have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
    have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
    have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
    have p3352 : (f 22 → f 38 → f 54 → f 118 → False):= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
    have p3360 : (f 54 → f 56 → f 62 → f 64 → False):= square 54 56 62 64 (by unfold near; decide)
    have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
    have p3403 : (f 23 → f 55 → f 56 → f 119 → False):= fun t23 t55 t56 t119 => upper 55 23 56 119 (by decide) t55 t23 t56 t119
    have p3432 : (f 55 → f 56 → f 119 → f 120 → False):= square 55 56 119 120 (by unfold near; decide)
    have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
    have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
    have p3498 : (¬f 24 → ¬f 40 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
    have p3500 : (¬f 24 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 23 51 53 54 63 39 (by decide +kernel) n56 n120 n184 n24 n52 n54 n55 n64
    have p3501 : (¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
    have p3507 : (f 136 → f 184 → False):= exclude 7 55 (by decide +kernel)
    have p3510 : (f 142 → f 184 → False):= exclude 13 55 (by decide +kernel)
    have p3511 : (f 143 → f 184 → False):= exclude 14 55 (by decide +kernel)
    have p3513 : (f 148 → f 184 → False):= exclude 19 55 (by decide +kernel)
    have p3515 : (f 151 → f 184 → False):= exclude 22 55 (by decide +kernel)
    have p3516 : (f 154 → f 184 → False):= exclude 25 55 (by decide +kernel)
    have p3517 : (f 155 → f 184 → False):= exclude 26 55 (by decide +kernel)
    have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
    have p3523 : (f 167 → f 184 → False):= exclude 38 55 (by decide +kernel)
    have p3524 : (f 170 → f 184 → False):= exclude 41 55 (by decide +kernel)
    have p3525 : (f 171 → f 184 → False):= exclude 42 55 (by decide +kernel)
    have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
    have p3529 : (f 179 → f 184 → False):= exclude 50 55 (by decide +kernel)
    have p3536 : (f 57 → f 58 → f 61 → False):= fun t57 t58 t61 => upper 57 49 58 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t61
    have p3613 : (f 42 → f 57 → f 58 → f 62 → False):= fun t42 t57 t58 t62 => upper 58 42 57 62 (by decide) t58 t42 t57 t62
    have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
    have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
    have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
    have p3631 : (f 26 → f 58 → f 60 → f 122 → False):= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
    have p3632 : (f 42 → f 50 → f 58 → f 62 → False):= fun t42 t50 t58 t62 => upper 58 42 50 62 (by decide) t58 t42 t50 t62
    have p3633 : (f 26 → f 50 → f 58 → f 62 → False):= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
    have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
    have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
    have p3644 : (¬f 26 → ¬f 42 → ¬f 50 → ¬f 57 → f 58 → ¬f 60 → ¬f 122 → ¬f 186 → False):= fun n26 n42 n50 n57 n58 n60 n122 n186 => lowFive 57 25 41 49 56 59 61 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n60
    have p3652 : (f 129 → f 186 → False):= exclude 0 57 (by decide +kernel)
    have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
    have p3688 : (f 59 → f 60 → f 63 → f 123 → False):= fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
    have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
    have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
    have p3697 : (f 27 → f 57 → f 59 → f 63 → False):= fun t27 t57 t59 t63 => upper 59 27 57 63 (by decide) t59 t27 t57 t63
    have p3705 : (f 43 → f 51 → f 59 → f 63 → False):= fun t43 t51 t59 t63 => upper 59 43 51 63 (by decide) t59 t43 t51 t63
    have p3706 : (f 27 → f 51 → f 59 → f 63 → False):= fun t27 t51 t59 t63 => upper 59 27 51 63 (by decide) t59 t27 t51 t63
    have p3708 : (f 27 → f 43 → f 59 → f 63 → False):= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
    have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
    have p3802 : (f 140 → f 188 → False):= exclude 11 59 (by decide +kernel)
    have p3824 : (f 184 → f 188 → False):= exclude 55 59 (by decide +kernel)
    have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
    have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
    have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
    have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
    have p3908 : (f 30 → f 58 → f 61 → f 62 → False):= fun t30 t58 t61 t62 => upper 62 30 58 61 (by decide) t62 t30 t58 t61
    have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
    have p3938 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
    have p3939 : (¬f 30 → ¬f 46 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
    have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
    have p3941 : (¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
    have p3949 : (f 140 → f 190 → False):= exclude 11 61 (by decide +kernel)
    have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
    have p3961 : (f 164 → f 190 → False):= exclude 35 61 (by decide +kernel)
    have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
    have p3991 : (f 31 → f 59 → f 61 → f 63 → False):= fun t31 t59 t61 t63 => upper 63 31 59 61 (by decide) t63 t31 t59 t61
    have p3996 : (f 31 → f 47 → f 61 → f 63 → False):= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
    have p4012 : (¬f 31 → ¬f 47 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
    have p4014 : (¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
    have p4044 : (f 184 → f 191 → False):= exclude 55 62 (by decide +kernel)
    have p4047 : (f 190 → f 191 → False):= exclude 61 62 (by decide +kernel)
    have p4048 : (f 60 → f 62 → f 63 → f 64 → False):= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
    have p4053 : (f 56 → f 60 → f 63 → f 64 → False):= fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
    have p4054 : (f 48 → f 60 → f 63 → f 64 → False):= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
    have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
    have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
    have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
    have p4070 : (f 32 → f 48 → f 62 → f 64 → False):= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
    have p4073 : (f 48 → f 56 → f 60 → f 64 → False):= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
    have p4074 : (f 32 → f 56 → f 60 → f 64 → False):= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
    have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
    have p4088 : (¬f 48 → ¬f 56 → ¬f 60 → ¬f 62 → ¬f 63 → f 64 → ¬f 128 → ¬f 192 → False):= fun n48 n56 n60 n62 n63 n64 n128 n192 => lowFive 63 47 55 59 61 62 31 (by decide +kernel) n64 n128 n192 n48 n56 n60 n62 n63
    have p4090 : (f 129 → f 192 → False):= exclude 0 63 (by decide +kernel)
    have p4491 : (f 71 → f 88 → False):= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
    have p4501 : (f 70 → f 88 → False):= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
    have p4507 : (f 68 → f 88 → False):= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
    have p4510 : (f 80 → f 88 → False):= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
    have p4512 : (f 88 → f 104 → False):= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
    have p4591 : (f 74 → f 76 → f 78 → f 90 → False):= fun t74 t76 t78 t90 => upper 74 76 78 90 (by decide) t74 t76 t78 t90
    have p4592 : (f 74 → f 76 → f 78 → f 106 → False):= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
    have p4597 : (f 74 → f 76 → f 90 → f 106 → False):= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
    have p4599 : (f 10 → f 74 → f 76 → f 106 → False):= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
    have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
    have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
    have p4629 : (f 75 → f 76 → f 79 → f 91 → False):= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
    have p4652 : (f 11 → f 75 → f 79 → f 91 → False):= fun t11 t75 t79 t91 => upper 75 11 79 91 (by decide) t75 t11 t79 t91
    have p4653 : (f 11 → f 75 → f 79 → f 107 → False):= fun t11 t75 t79 t107 => upper 75 11 79 107 (by decide) t75 t11 t79 t107
    have p4657 : (f 11 → f 75 → f 91 → f 107 → False):= fun t11 t75 t91 t107 => upper 75 11 91 107 (by decide) t75 t11 t91 t107
    have p4662 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False):= fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
    have p4667 : (f 75 → f 76 → f 107 → f 108 → False):= square 75 76 107 108 (by unfold near; decide)
    have p4675 : (f 12 → f 74 → f 75 → f 76 → False):= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
    have p4684 : (f 12 → f 75 → f 76 → f 92 → False):= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
    have p4694 : (f 12 → f 74 → f 76 → f 92 → False):= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
    have p4715 : (f 76 → f 92 → f 108 → f 124 → False):= square 76 92 108 124 (by unfold near; decide)
    have p4730 : (f 78 → f 109 → False):= fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
    have p4740 : (f 79 → f 109 → False):= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
    have p4750 : (f 93 → f 109 → False):= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
    have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
    have p4976 : (f 18 → f 82 → f 86 → f 90 → False):= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
    have p4987 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 86 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n86 n114 => sideFive 17 1 16 19 21 49 25 (by decide +kernel) n82 n18 n66 n81 n84 n86 n114
    have p5024 : (f 19 → f 83 → f 87 → f 91 → False):= fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
    have p5035 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 87 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n87 n115 => sideFive 18 2 16 19 22 50 26 (by decide +kernel) n83 n19 n67 n81 n84 n87 n115
    have p5059 : (f 20 → f 83 → f 84 → f 116 → False):= fun t20 t83 t84 t116 => upper 84 20 83 116 (by decide) t84 t20 t83 t116
    have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
    have p5162 : (f 22 → f 86 → f 88 → f 118 → False):= fun t22 t86 t88 t118 => upper 86 22 88 118 (by decide) t86 t22 t88 t118
    have p5230 : (f 86 → f 87 → f 88 → False):= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
    have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
    have p5237 : (f 87 → f 88 → f 96 → False):= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
    have p5240 : (f 87 → f 88 → f 120 → False):= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
    have p5244 : (f 84 → f 86 → f 88 → False):= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
    have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
    have p5250 : (f 86 → f 88 → f 120 → False):= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
    have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
    have p5256 : (f 84 → f 88 → f 120 → False):= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
    have p5259 : (f 88 → f 96 → f 120 → False):= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
    have p5289 : (f 25 → f 89 → f 91 → f 93 → False):= fun t25 t89 t91 t93 => upper 89 25 91 93 (by decide) t89 t25 t91 t93
    have p5313 : (f 89 → f 90 → f 91 → f 92 → False):= square 89 90 91 92 (by unfold near; decide)
    have p5325 : (f 74 → f 89 → f 90 → f 94 → False):= fun t74 t89 t90 t94 => upper 90 74 89 94 (by decide) t90 t74 t89 t94
    have p5354 : (¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n90 n92 n94 n122 => sideFive 25 9 17 27 29 57 24 (by decide +kernel) n90 n26 n74 n82 n92 n94 n122
    have p5355 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n89 n90 n94 n122 => sideFive 25 9 17 24 29 57 27 (by decide +kernel) n90 n26 n74 n82 n89 n94 n122
    have p5359 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → False):= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
    have p5377 : (f 27 → f 75 → f 91 → f 92 → False):= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
    have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
    have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
    have p5403 : (¬f 27 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
    have p5404 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → False):= fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
    have p5412 : (f 90 → f 91 → f 92 → f 124 → False):= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
    have p5415 : (f 76 → f 91 → f 92 → f 96 → False):= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
    have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
    have p5419 : (f 84 → f 91 → f 92 → f 124 → False):= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
    have p5421 : (f 76 → f 91 → f 92 → f 124 → False):= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
    have p5423 : (f 28 → f 91 → f 92 → f 124 → False):= fun t28 t91 t92 t124 => upper 92 28 91 124 (by decide) t92 t28 t91 t124
    have p5426 : (f 90 → f 92 → f 96 → f 124 → False):= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
    have p5429 : (f 84 → f 90 → f 92 → f 124 → False):= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
    have p5431 : (f 76 → f 90 → f 92 → f 124 → False):= fun t76 t90 t92 t124 => upper 92 76 90 124 (by decide) t92 t76 t90 t124
    have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
    have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
    have p5439 : (f 28 → f 92 → f 96 → f 124 → False):= fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
    have p5440 : (f 76 → f 84 → f 92 → f 124 → False):= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
    have p5443 : (f 28 → f 76 → f 92 → f 124 → False):= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
    have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
    have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
    have p5502 : (f 86 → f 90 → f 93 → f 94 → False):= fun t86 t90 t93 t94 => upper 94 86 90 93 (by decide) t94 t86 t90 t93
    have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
    have p5518 : (f 30 → f 86 → f 94 → f 96 → False):= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
    have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
    have p5525 : (f 78 → f 90 → f 94 → f 126 → False):= fun t78 t90 t94 t126 => upper 94 78 90 126 (by decide) t94 t78 t90 t126
    have p5527 : (f 30 → f 90 → f 94 → f 126 → False):= fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
    have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
    have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
    have p5570 : (f 31 → f 91 → f 95 → f 127 → False):= fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
    have p5610 : (f 32 → f 88 → f 92 → f 96 → False):= fun t32 t88 t92 t96 => upper 96 32 88 92 (by decide) t96 t32 t88 t92
    have p5616 : (f 32 → f 88 → f 96 → f 128 → False):= fun t32 t88 t96 t128 => upper 96 32 88 128 (by decide) t96 t32 t88 t128
    have p5621 : (¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
    have p5805 : (f 36 → f 100 → f 108 → f 116 → False):= fun t36 t100 t108 t116 => upper 100 36 108 116 (by decide) t100 t36 t108 t116
    have p5901 : (¬f 38 → ¬f 70 → ¬f 98 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n102 n104 n110 n118 => sideFive 37 5 33 39 45 53 36 (by decide +kernel) n102 n38 n70 n98 n104 n110 n118
    have p5907 : (¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n70 n98 n101 n102 n104 n110 n118 => sideSix 37 5 33 36 39 45 53 (by decide +kernel) n102 n70 n98 n101 n104 n110 n118
    have p5947 : (¬f 39 → ¬f 71 → ¬f 99 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n103 n104 n111 n119 => sideFive 38 6 34 39 46 54 36 (by decide +kernel) n103 n39 n71 n99 n104 n111 n119
    have p5955 : (f 103 → f 111 → f 119 → f 127 → False):= square 103 111 119 127 (by unfold near; decide)
    have p6075 : (f 74 → f 106 → f 110 → f 122 → False):= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
    have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
    have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
    have p6089 : (f 106 → f 108 → f 110 → f 112 → False):= square 106 108 110 112 (by unfold near; decide)
    have p6091 : (f 106 → f 110 → f 122 → f 126 → False):= square 106 110 122 126 (by unfold near; decide)
    have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
    have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
    have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
    have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
    have p6139 : (f 106 → f 107 → f 108 → f 124 → False):= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
    have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
    have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
    have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
    have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
    have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
    have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
    have p6160 : (f 44 → f 106 → f 108 → f 124 → False):= fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
    have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
    have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
    have p6171 : (f 44 → f 76 → f 108 → f 124 → False):= fun t44 t76 t108 t124 => upper 108 44 76 124 (by decide) t108 t44 t76 t124
    have p6225 : (f 106 → f 109 → f 110 → f 112 → False):= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
    have p6226 : (f 102 → f 109 → f 110 → f 112 → False):= fun t102 t109 t110 t112 => upper 110 102 109 112 (by decide) t110 t102 t109 t112
    have p6240 : (f 102 → f 106 → f 110 → f 112 → False):= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
    have p6242 : (f 78 → f 106 → f 110 → f 112 → False):= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
    have p6243 : (f 46 → f 106 → f 110 → f 112 → False):= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
    have p6245 : (f 78 → f 102 → f 110 → f 112 → False):= fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
    have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
    have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
    have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
    have p6280 : (f 79 → f 111 → f 112 → f 127 → False):= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
    have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
    have p6311 : (f 108 → f 110 → f 111 → f 112 → False):= fun t108 t110 t111 t112 => upper 112 108 110 111 (by decide) t112 t108 t110 t111
    have p6313 : (f 110 → f 111 → f 112 → f 128 → False):= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
    have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
    have p6334 : (f 48 → f 110 → f 112 → f 128 → False):= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
    have p6350 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → False):= fun n48 n80 n104 n108 n110 n111 n112 => sideFive 47 15 39 43 45 46 63 (by decide +kernel) n112 n48 n80 n104 n108 n110 n111
    have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
    have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
    have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
    have p6610 : (f 86 → f 102 → f 118 → f 126 → False):= fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
    have p6611 : (f 54 → f 102 → f 118 → f 126 → False):= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
    have p6612 : (f 54 → f 86 → f 118 → f 126 → False):= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
    have p6618 : (¬f 54 → ¬f 86 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
    have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
    have p6654 : (f 55 → f 103 → f 119 → f 127 → False):= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
    have p6661 : (¬f 55 → ¬f 87 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → ¬f 127 → False):= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
    have p6668 : (f 88 → f 118 → f 119 → f 120 → False):= fun t88 t118 t119 t120 => upper 120 88 118 119 (by decide) t120 t88 t118 t119
    have p6672 : (f 88 → f 116 → f 119 → f 120 → False):= fun t88 t116 t119 t120 => upper 120 88 116 119 (by decide) t120 t88 t116 t119
    have p6679 : (f 56 → f 88 → f 119 → f 120 → False):= fun t56 t88 t119 t120 => upper 120 56 88 119 (by decide) t120 t56 t88 t119
    have p6682 : (f 88 → f 116 → f 118 → f 120 → False):= fun t88 t116 t118 t120 => upper 120 88 116 118 (by decide) t120 t88 t116 t118
    have p6695 : (f 56 → f 88 → f 116 → f 120 → False):= fun t56 t88 t116 t120 => upper 120 56 88 116 (by decide) t120 t56 t88 t116
    have p6705 : (¬f 56 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n104 n116 n118 n119 n120 n128 => sideFive 55 39 51 53 54 63 23 (by decide +kernel) n120 n56 n104 n116 n118 n119 n128
    have p6774 : (f 90 → f 106 → f 122 → f 124 → False):= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
    have p6775 : (f 58 → f 106 → f 122 → f 124 → False):= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
    have p6803 : (f 59 → f 123 → f 124 → f 127 → False):= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
    have p6809 : (f 59 → f 91 → f 123 → f 124 → False):= fun t59 t91 t123 t124 => upper 123 59 91 124 (by decide) t123 t59 t91 t124
    have p6823 : (f 91 → f 107 → f 123 → f 127 → False):= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
    have p6838 : (f 122 → f 123 → f 124 → f 128 → False):= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
    have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
    have p6842 : (f 60 → f 122 → f 123 → f 124 → False):= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
    have p6843 : (f 116 → f 123 → f 124 → f 128 → False):= fun t116 t123 t124 t128 => upper 124 116 123 128 (by decide) t124 t116 t123 t128
    have p6848 : (f 92 → f 116 → f 123 → f 124 → False):= fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
    have p6853 : (f 116 → f 122 → f 124 → f 128 → False):= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
    have p6856 : (f 60 → f 122 → f 124 → f 128 → False):= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
    have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
    have p6875 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → False):= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
    have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
    have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
    have p6894 : (f 61 → f 93 → f 125 → f 126 → False):= fun t61 t93 t125 t126 => upper 125 61 93 126 (by decide) t125 t61 t93 t126
    have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False):= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
    have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
    have p7009 : (f 112 → f 126 → f 127 → f 128 → False):= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
    have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
    have p7012 : (f 120 → f 124 → f 127 → f 128 → False):= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
    have p7013 : (f 112 → f 124 → f 127 → f 128 → False):= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
    have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
    have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
    have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
    have p7023 : (f 112 → f 124 → f 126 → f 128 → False):= fun t112 t124 t126 t128 => upper 128 112 124 126 (by decide) t128 t112 t124 t126
    have p7024 : (f 96 → f 124 → f 126 → f 128 → False):= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
    have p7026 : (f 112 → f 120 → f 126 → f 128 → False):= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
    have p7029 : (f 96 → f 112 → f 126 → f 128 → False):= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
    have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
    have p7034 : (f 64 → f 120 → f 124 → f 128 → False):= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
    have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
    have p7036 : (f 64 → f 112 → f 124 → f 128 → False):= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
    have p7037 : (f 64 → f 96 → f 124 → f 128 → False):= fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
    have p7038 : (f 96 → f 112 → f 120 → f 128 → False):= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
    have p8503 : (f 11 → f 43 → f 60 → f 75 → f 107 → f 124 → False):= triple 10 42 59 (by decide +kernel)
    have p8716 : (f 12 → f 20 → f 63 → f 76 → f 84 → f 127 → False):= triple 11 19 62 (by decide +kernel)
    have p8889 : (f 12 → f 27 → f 48 → f 76 → f 91 → f 112 → False):= triple 11 26 47 (by decide +kernel)
    have p9049 : (f 12 → f 36 → f 38 → f 76 → f 100 → f 102 → False):= triple 11 35 37 (by decide +kernel)
    have p9064 : (f 12 → f 36 → f 60 → f 76 → f 100 → f 124 → False):= triple 11 35 59 (by decide +kernel)
    have p9162 : (f 12 → f 43 → f 48 → f 76 → f 107 → f 112 → False):= triple 11 42 47 (by decide +kernel)
    have p9169 : (f 12 → f 43 → f 60 → f 76 → f 107 → f 124 → False):= triple 11 42 59 (by decide +kernel)
    have p13481 : (f 27 → f 32 → f 43 → f 91 → f 96 → f 107 → False):= triple 26 31 42 (by decide +kernel)
    have p13663 : (f 27 → f 43 → f 60 → f 91 → f 107 → f 124 → False):= triple 26 42 59 (by decide +kernel)
    have p13713 : (f 27 → f 48 → f 60 → f 91 → f 112 → f 124 → False):= triple 26 47 59 (by decide +kernel)
    have p14795 : (f 32 → f 36 → f 38 → f 96 → f 100 → f 102 → False):= triple 31 35 37 (by decide +kernel)
    have p14809 : (f 32 → f 36 → f 59 → f 96 → f 100 → f 123 → False):= triple 31 35 58 (by decide +kernel)
    have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
    have p15659 : (f 36 → f 48 → f 60 → f 100 → f 112 → f 124 → False):= triple 35 47 59 (by decide +kernel)
    have p15693 : (f 36 → f 56 → f 60 → f 100 → f 120 → f 124 → False):= triple 35 55 59 (by decide +kernel)
    have p16534 : (f 43 → f 48 → f 60 → f 107 → f 112 → f 124 → False):= triple 42 47 59 (by decide +kernel)
    have p16584 : (f 43 → f 60 → f 61 → f 107 → f 124 → f 125 → False):= triple 42 59 60 (by decide +kernel)
    have p17236 : (¬f 22 → ¬f 26 → ¬f 86 → ¬f 90 → False):= pair 21 25 (by decide +kernel)
    have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False):= pair 21 37 (by decide +kernel)
    have p17247 : (¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False):= pair 21 55 (by decide +kernel)
    have p17294 : (¬f 32 → ¬f 96 → f 97 → False):= by
      intro lo hi hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
    have p17318 : (¬f 56 → f 97 → ¬f 120 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
    have p17322 : (¬f 62 → f 97 → ¬f 126 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
    have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
    have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False):= pair 37 55 (by decide +kernel)
    have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
    have p17353 : (¬f 42 → ¬f 62 → ¬f 106 → ¬f 126 → False):= pair 41 61 (by decide +kernel)
    have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
    have p18066 : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
    have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
    have p18109 : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
    have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
    have p18153 : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
    have p18174 : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
    have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
    have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
    have p603659 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 88 → f 97 → f 112 → f 124 → False):= by
      intro h4 h5 h9 h12 h66 h67 h69 h73 h88 h97 h112 h124
      have h24 : ¬f 24:= fun tmp => p454 tmp h88
      have h71 : ¬f 71:= fun tmp => p4491 tmp h88
      have h70 : ¬f 70:= fun tmp => p4501 tmp h88
      have h68 : ¬f 68:= fun tmp => p4507 tmp h88
      have h80 : ¬f 80:= fun tmp => p4510 tmp h88
      have h104 : ¬f 104:= fun tmp => p4512 h88 tmp
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h33 : ¬f 33:= fun tmp => p5659 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v7613:= L2 F 5 7 p13
      have v160:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v790:= L3 F 5 21 37 p81
      have v8355:= L3 F 5 21 69 p82
      have v6660:= L6 F 5 12 20 36 68 260 (fun u0 u1 u2 u3 u4 u5 => p107 u0 h4 u1 u2 u3 u4 h66 u5)
      have v2735:= L3 F 7 15 23 p144
      have v551:= L3 F 7 23 39 p148
      have v821:= L3 F 7 23 71 p149
      have v2180:= L3 F 7 39 71 p151
      have v3213:= L3 F 5 13 45 p315
      have v761:= L3 F 13 29 45 p318
      have v3470:= L3 F 13 29 77 p319
      have v43:= L3 F 13 45 77 p321
      have v6670:= L6 F 4 13 28 44 76 268 (fun u0 u1 u2 u3 u4 u5 => p335 u0 h5 u1 u2 u3 u4 h70 u5)
      have v528:= L3 F 7 15 47 p359
      have v8539:= L3 F 7 15 79 p360
      have v889:= L3 F 15 31 47 p362
      have v2636:= L3 F 15 31 79 p363
      have v63:= L3 F 15 47 79 p365
      have v1419:= L2 F 13 15 p412
      have v356:= L2 F 15 33 p419
      have v352:= L2 F 13 33 p429
      have v445:= L2 F 33 81 p441
      have v196:= L5 F 12 14 32 80 272 (fun u0 u1 u2 u3 u4 => p449 h4 u0 u1 u2 h24 u3 u4)
      have v760:= L3 F 21 29 85 (fun u0 u1 u2 => p537 u0 h12 u1 u2)
      have v131:= L3 F 5 21 85 (fun u0 u1 u2 => p540 u0 u1 h12 u2)
      have v374:= L3 F 21 53 85 (fun u0 u1 u2 => p542 u0 h12 u1 u2)
      have v223:= L3 F 21 53 149 (fun u0 u1 u2 => p543 u0 h12 u1 u2)
      have v254:= L3 F 21 85 149 (fun u0 u1 u2 => p544 u0 h12 u1 u2)
      have v2609:= L4 F 5 21 53 85 p551
      have v4392:= L7 F 4 21 28 52 84 148 276 (fun u0 u1 u2 u3 u4 u5 u6 => p556 u0 h9 u1 u2 u3 u4 u5 u6)
      have v897:= L3 F 21 85 89 (fun u0 u1 u2 => p564 u0 h12 u1 u2)
      have v4391:= L2 F 259 277 p572
      have v2693:= L3 F 7 23 31 (fun u0 u1 u2 => p581 u0 u1 h12 u2)
      have v530:= L3 F 23 31 55 (fun u0 u1 u2 => p582 u0 h12 u1 u2)
      have v973:= L3 F 23 31 87 (fun u0 u1 u2 => p583 u0 h12 u1 u2)
      have v716:= L3 F 23 31 151 (fun u0 u1 u2 => p584 u0 h12 u1 u2)
      have v856:= L3 F 7 23 55 (fun u0 u1 u2 => p585 u0 u1 h12 u2)
      have v308:= L3 F 7 23 87 (fun u0 u1 u2 => p586 u0 u1 h12 u2)
      have v60:= L3 F 23 55 87 (fun u0 u1 u2 => p588 u0 h12 u1 u2)
      have v193:= L3 F 23 55 151 (fun u0 u1 u2 => p589 u0 h12 u1 u2)
      have v441:= L3 F 23 87 151 (fun u0 u1 u2 => p590 u0 h12 u1 u2)
      have v8492:= L3 F 23 87 89 (fun u0 u1 u2 => p620 u0 h12 u1 u2)
      have v695:= L3 F 23 151 153 (fun u0 u1 u2 => p621 u0 h12 u1 u2)
      have v34:= L6 F 20 32 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p668 h4 u0 h12 u1 u2 u3 u4 u5)
      have v27:= L6 F 22 32 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p669 h4 u0 h12 u1 u2 u3 u4 u5)
      have v603:= L6 F 20 22 32 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p672 h4 u0 u1 h12 u2 u3 u4 u5)
      have v222:= L6 F 20 22 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => p673 h4 u0 u1 h12 u2 u3 u4 u5)
      have v211:= L6 F 20 22 32 56 88 280 (fun u0 u1 u2 u3 u4 u5 => p674 h4 u0 u1 h12 u2 u3 u4 u5)
      have v6663:= L2 F 273 281 p684
      have v2647:= L2 F 29 31 p690
      have v742:= L2 F 29 59 p699
      have v6279:= L2 F 29 91 p700
      have v737:= L2 F 31 59 p709
      have v2539:= L2 F 59 91 p720
      have v444:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v763:= L2 F 29 157 p731
      have v3260:= L2 F 259 283 p738
      have v8351:= L3 F 21 29 61 p750
      have v676:= L8 F 12 20 29 32 60 92 156 284 p779
      have v6665:= L8 F 14 22 31 32 62 94 158 286 p834
      have v786:= L2 F 31 33 (fun u0 u1 => p858 h12 u0 u1)
      have v180:= L3 F 31 33 65 p862
      have v4102:= L3 F 31 33 97 p863
      have v552:= L2 F 29 33 (fun u0 u1 => p868 h12 u0 u1)
      have v169:= L3 F 29 33 65 p872
      have v4100:= L3 F 29 33 97 p873
      have v7:= L2 F 33 65 (fun u0 u1 => p878 h12 u0 u1)
      have v33:= L2 F 33 97 (fun u0 u1 => p879 h12 u0 u1)
      have v243:= L3 F 33 65 97 p884
      have v107:= L4 F 37 41 45 53 p985
      have v899:= L4 F 5 37 41 45 p986
      have v859:= L4 F 37 41 45 101 p987
      have v667:= L4 F 37 41 45 165 p988
      have v7303:= L4 F 5 37 41 53 p989
      have v838:= L4 F 37 41 53 101 p990
      have v2512:= L4 F 5 37 41 101 p992
      have v3238:= L4 F 37 45 53 165 p997
      have v501:= L7 F 4 37 44 52 100 164 292 (fun u0 u1 u2 u3 u4 u5 u6 => p1006 u0 h17 u1 u2 u3 u4 u5 u6)
      have v6667:= L2 F 259 293 p1022
      have v6671:= L2 F 269 293 p1024
      have v87:= L4 F 39 41 47 55 p1035
      have v537:= L4 F 7 39 41 47 p1036
      have v6286:= L4 F 39 41 47 103 p1037
      have v4697:= L4 F 39 41 47 167 p1038
      have v837:= L4 F 7 39 41 55 p1039
      have v420:= L4 F 39 41 55 103 p1040
      have v894:= L4 F 7 39 41 103 p1042
      have v6338:= L4 F 39 47 55 167 p1057
      have v1613:= L7 F 6 39 46 54 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => p1065 u0 h17 u1 u2 u3 u4 u5 u6)
      have v6668:= L2 F 259 295 p1082
      have v221:= L6 F 36 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1126 h4 u0 u1 h24 u2 u3 u4 u5)
      have v104:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
      have v2375:= L6 F 36 38 41 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1129 h4 u0 u1 u2 h24 u3 u4 u5)
      have v312:= L6 F 36 38 41 56 168 296 (fun u0 u1 u2 u3 u4 u5 => p1131 h4 u0 u1 u2 h24 u3 u4 u5)
      have v1612:= L6 F 36 38 41 56 104 296 (fun u0 u1 u2 u3 u4 u5 => p1132 h4 u0 u1 u2 h24 u3 u4 u5)
      have v6661:= L2 F 261 297 p1139
      have v7628:= L2 F 273 297 p1142
      have v310:= L2 F 281 297 p1144
      have v2276:= L4 F 43 45 47 107 p1151
      have v262:= L7 F 12 36 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1245 u0 u1 u2 h24 u3 u4 u5 u6)
      have v591:= L7 F 12 42 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1247 u0 u1 u2 h24 u3 u4 u5 u6)
      have v3282:= L7 F 12 36 42 45 60 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1250 u0 u1 u2 u3 h24 u4 u5 u6)
      have v6092:= L2 F 273 301 p1261
      have v464:= L2 F 297 301 p1267
      have v3283:= L4 F 39 43 47 63 p1283
      have v7093:= L4 F 39 43 47 111 p1285
      have v7789:= L4 F 15 43 47 111 p1290
      have v297:= L7 F 14 38 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1304 u0 u1 u2 h24 u3 u4 u5 u6)
      have v8034:= L7 F 38 42 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1307 u0 u1 u2 h24 u3 u4 u5 u6)
      have v8540:= L4 F 47 63 111 127 p1313
      have v564:= L2 F 297 303 p1325
      have v4337:= L4 F 51 53 55 115 p1386
      have v3919:= L6 F 51 54 58 114 178 306 (fun u0 u1 u2 u3 u4 u5 => p1418 h9 h17 u0 u1 u2 u3 u4 u5)
      have v3940:= L2 F 283 307 p1441
      have v691:= L8 F 20 36 53 56 60 116 180 308 p1482
      have v813:= L8 F 20 50 53 56 60 116 180 308 p1485
      have v3291:= L2 F 297 309 p1504
      have v3289:= L2 F 301 309 p1505
      have v353:= L8 F 22 38 55 56 62 118 182 310 p1543
      have v2440:= L4 F 55 57 63 65 p1549
      have v3864:= L4 F 55 63 119 127 p1552
      have v1223:= L2 F 281 311 p1560
      have v521:= L4 F 53 55 57 65 p1568
      have v140:= L4 F 41 55 57 65 p1573
      have v256:= L3 F 55 57 65 (fun u0 u1 u2 => p1574 h12 u0 u1 u2)
      have v523:= L3 F 41 55 57 (fun u0 u1 u2 => p1577 h12 u0 u1 u2)
      have v225:= L4 F 41 53 57 65 p1583
      have v133:= L3 F 53 57 65 (fun u0 u1 u2 => p1584 h12 u0 u1 u2)
      have v828:= L3 F 41 53 57 (fun u0 u1 u2 => p1587 h12 u0 u1 u2)
      have v52:= L3 F 41 57 65 (fun u0 u1 u2 => p1593 h12 u0 u1 u2)
      have v472:= L4 F 41 57 65 185 p1595
      have v389:= L3 F 57 65 121 (fun u0 u1 u2 => p1596 h12 u0 u1 u2)
      have v208:= L3 F 57 65 185 (fun u0 u1 u2 => p1597 h12 u0 u1 u2)
      have v2304:= L3 F 59 61 123 p1638
      have v2804:= L4 F 45 59 61 65 p1689
      have v5984:= L4 F 59 61 65 125 p1691
      have v248:= L4 F 45 53 61 65 p1703
      have v19:= L4 F 53 61 65 125 p1705
      have v53:= L4 F 45 61 65 125 p1708
      have v285:= L4 F 29 61 65 125 p1710
      have v413:= L4 F 61 65 125 189 p1712
      have v674:= L4 F 45 53 61 125 p1714
      have v5372:= L4 F 53 61 125 189 p1718
      have v2886:= L4 F 29 45 61 125 p1719
      have v590:= L4 F 45 61 125 189 p1721
      have v901:= L4 F 61 65 125 129 p1730
      have v1716:= L4 F 59 63 65 127 p1750
      have v150:= L4 F 47 55 63 65 p1752
      have v31:= L4 F 55 63 65 127 p1754
      have v3395:= L4 F 55 63 65 191 p1755
      have v3202:= L4 F 31 47 63 65 p1756
      have v59:= L4 F 47 63 65 127 p1757
      have v3123:= L4 F 47 63 65 191 p1758
      have v344:= L4 F 31 63 65 127 p1759
      have v1720:= L4 F 63 65 127 191 p1761
      have v734:= L4 F 47 59 63 127 p1767
      have v440:= L4 F 47 55 63 127 p1773
      have v772:= L4 F 63 65 127 129 p1789
      have v410:= L4 F 57 61 63 65 p1807
      have v5609:= L4 F 61 63 65 193 p1811
      have v5616:= L4 F 57 63 65 193 p1815
      have v5611:= L4 F 57 61 65 193 p1825
      have v7800:= L4 F 61 65 129 193 p1831
      have v7095:= L4 F 33 57 65 129 p1835
      have v7798:= L4 F 33 65 129 193 p1841
      have v42:= L7 F 32 56 60 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1842 u0 h24 u1 u2 u3 u4 u5 u6)
      have v57:= L7 F 32 56 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1843 u0 h24 u1 u2 u3 u4 u5 u6)
      have v205:= L7 F 32 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1844 u0 h24 u1 u2 u3 u4 u5 u6)
      have v114:= L7 F 56 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1846 h24 u0 u1 u2 u3 u4 u5 u6)
      have v252:= L7 F 32 56 60 62 65 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1847 u0 h24 u1 u2 u3 u4 u5 u6)
      have v338:= L7 F 32 56 60 62 65 128 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1848 u0 h24 u1 u2 u3 u4 u5 u6)
      have v885:= L2 F 273 321 p1853
      have v24:= L2 F 281 321 p1855
      have v175:= L2 F 297 321 p1859
      have v2670:= L2 F 303 321 p1861
      have v563:= L2 F 309 321 p1862
      have v6677:= L2 F 311 321 p1863
      have v38:= L4 F 69 73 77 85 p1953
      have v986:= L4 F 69 73 77 101 p1954
      have v562:= L4 F 5 69 73 77 p1955
      have v515:= L4 F 69 73 85 101 p1957
      have v412:= L4 F 5 69 73 85 p1958
      have v1003:= L4 F 5 69 77 85 p1964
      have v2848:= L4 F 69 77 85 93 p1984
      have v84:= L4 F 71 73 79 87 p2011
      have v2901:= L4 F 7 71 73 79 p2013
      have v325:= L4 F 71 73 87 103 p2015
      have v739:= L4 F 7 71 73 87 p2016
      have v143:= L7 F 68 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2110 h4 u0 u1 u2 u3 u4 u5 u6)
      have v184:= L7 F 70 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2111 h4 u0 u1 u2 u3 u4 u5 u6)
      have v4179:= L7 F 68 70 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2112 h4 u0 u1 u2 u3 u4 u5 u6)
      have v3910:= L7 F 68 70 73 80 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2113 h4 u0 u1 u2 u3 u4 u5 u6)
      have v331:= L7 F 68 70 73 80 88 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2114 h4 u0 u1 u2 u3 u4 u5 u6)
      have v1423:= L8 F 68 70 73 80 88 104 200 328 p2115
      have v209:= L7 F 68 70 73 80 88 104 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2116 h4 u0 u1 u2 u3 u4 u5 u6)
      have v6240:= L2 F 273 329 p2126
      have v156:= L2 F 281 329 p2128
      have v148:= L2 F 297 329 p2132
      have v620:= L2 F 301 329 p2133
      have v6838:= L2 F 303 329 p2134
      have v5313:= L2 F 311 329 p2136
      have v146:= L2 F 321 329 p2138
      have v935:= L4 F 75 77 79 91 p2141
      have v6344:= L4 F 75 77 79 107 p2142
      have v3912:= L4 F 69 75 77 93 p2215
      have v201:= L8 F 12 68 77 80 92 108 204 332 p2245
      have v785:= L8 F 12 74 77 80 92 108 204 332 p2247
      have v937:= L8 F 12 68 74 77 80 92 204 332 p2249
      have v3158:= L2 F 303 333 p2269
      have v2759:= L2 F 321 333 p2273
      have v497:= L2 F 329 333 p2275
      have v513:= L8 F 14 70 79 80 94 110 206 334 p2312
      have v704:= L8 F 14 74 79 80 94 110 206 334 p2313
      have v3913:= L8 F 14 70 74 79 80 94 110 334 p2317
      have v3008:= L2 F 281 335 p2329
      have v268:= L2 F 329 335 p2341
      have v6348:= L2 F 333 335 p2342
      have v421:= L3 F 77 79 81 p2346
      have v86:= L3 F 73 79 81 p2350
      have v400:= L3 F 79 81 113 p2355
      have v81:= L3 F 73 77 81 p2360
      have v1030:= L3 F 77 81 97 p2363
      have v137:= L3 F 77 81 113 p2365
      have v466:= L3 F 73 81 97 p2369
      have v55:= L3 F 73 81 113 p2371
      have v693:= L3 F 81 97 113 p2374
      have v2469:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
      have v461:= L4 F 21 69 85 117 p2510
      have v872:= L8 F 20 68 85 88 92 116 212 340 p2514
      have v1942:= L8 F 68 82 85 88 92 116 212 340 p2519
      have v5190:= L2 F 321 341 p2542
      have v3872:= L4 F 87 89 119 215 p2560
      have v1944:= L4 F 71 83 87 119 p2566
      have v2813:= L4 F 23 71 87 119 p2578
      have v525:= L8 F 22 70 87 88 94 118 214 342 p2583
      have v2472:= L8 F 22 82 87 88 94 118 214 342 p2585
      have v534:= L4 F 87 95 119 127 p2592
      have v981:= L2 F 281 343 p2600
      have v6964:= L2 F 311 343 p2608
      have v294:= L4 F 73 85 87 89 p2617
      have v264:= L3 F 85 87 89 (fun u0 u1 u2 => p2619 h12 u0 u1 u2)
      have v366:= L4 F 73 87 89 97 p2621
      have v106:= L3 F 87 89 97 (fun u0 u1 u2 => p2623 h12 u0 u1 u2)
      have v129:= L3 F 73 87 89 (fun u0 u1 u2 => p2626 h12 u0 u1 u2)
      have v7432:= L3 F 85 89 97 (fun u0 u1 u2 => p2633 h12 u0 u1 u2)
      have v61:= L3 F 73 85 89 (fun u0 u1 u2 => p2636 h12 u0 u1 u2)
      have v6799:= L3 F 85 89 121 (fun u0 u1 u2 => p2638 h12 u0 u1 u2)
      have v793:= L3 F 85 89 217 (fun u0 u1 u2 => p2640 h12 u0 u1 u2)
      have v227:= L3 F 73 89 97 (fun u0 u1 u2 => p2642 h12 u0 u1 u2)
      have v587:= L3 F 89 97 121 (fun u0 u1 u2 => p2644 h12 u0 u1 u2)
      have v313:= L3 F 73 89 121 (fun u0 u1 u2 => p2647 h12 u0 u1 u2)
      have v3959:= L3 F 91 93 123 p2694
      have v522:= L3 F 75 91 123 p2713
      have v2844:= L4 F 77 85 91 93 p2757
      have v905:= L4 F 85 91 93 125 p2758
      have v424:= L4 F 77 85 93 97 p2767
      have v531:= L4 F 85 93 97 125 p2768
      have v842:= L4 F 85 93 97 221 p2770
      have v417:= L4 F 77 93 97 125 p2771
      have v792:= L4 F 77 93 97 221 p2773
      have v3313:= L4 F 93 97 125 221 p2775
      have v942:= L4 F 77 85 93 125 p2777
      have v2846:= L4 F 29 77 85 93 p2778
      have v958:= L4 F 77 85 93 221 p2779
      have v2907:= L4 F 29 85 93 125 p2780
      have v6492:= L4 F 85 93 125 221 p2781
      have v3943:= L4 F 29 77 93 125 p2783
      have v1772:= L4 F 77 93 125 221 p2784
      have v3947:= L8 F 28 76 84 90 93 96 220 348 p2791
      have v3948:= L2 F 283 349 p2803
      have v230:= L4 F 79 87 95 97 p2824
      have v164:= L4 F 87 95 97 127 p2825
      have v637:= L4 F 87 95 97 223 p2827
      have v510:= L4 F 79 95 97 127 p2828
      have v320:= L4 F 95 97 127 223 p2832
      have v576:= L4 F 79 87 95 127 p2844
      have v1494:= L4 F 31 87 95 127 p2847
      have v799:= L4 F 87 95 127 223 p2848
      have v2505:= L4 F 79 95 127 223 p2851
      have v2043:= L3 F 93 95 97 (fun u0 u1 u2 => p2891 u0 u1 u2 h112)
      have v2045:= L3 F 33 93 97 (fun u0 u1 u2 => p2911 u0 u1 u2 h112)
      have v83:= L8 F 32 80 88 92 94 97 128 352 p2928
      have v194:= L2 F 281 353 p2935
      have v970:= L2 F 297 353 p2939
      have v321:= L2 F 321 353 p2945
      have v629:= L2 F 329 353 p2947
      have v7074:= L2 F 341 353 p2950
      have v3306:= L2 F 101 103 p2957
      have v673:= L2 F 101 107 p2961
      have v3303:= L2 F 101 115 p2964
      have v6507:= L2 F 103 107 p2971
      have v4409:= L2 F 103 115 p2974
      have v910:= L2 F 107 115 p2980
      have v375:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
      have v434:= L2 F 259 355 p3005
      have v3253:= L2 F 283 355 p3011
      have v5668:= L2 F 339 355 p3025
      have v4095:= L7 F 38 70 103 104 110 118 358 (fun u0 u1 u2 u3 u4 u5 u6 => p3137 u0 u1 u2 u3 u4 u5 h115 u6)
      have v336:= L4 F 73 103 105 113 p3180
      have v433:= L4 F 41 73 103 105 p3186
      have v408:= L4 F 73 101 105 113 p3190
      have v432:= L4 F 41 73 101 105 p3196
      have v265:= L4 F 73 105 113 121 p3199
      have v648:= L4 F 105 113 121 233 p3201
      have v123:= L4 F 41 73 105 113 p3202
      have v453:= L4 F 73 105 113 233 p3203
      have v553:= L4 F 41 105 113 233 p3204
      have v249:= L4 F 41 73 105 121 p3205
      have v463:= L4 F 41 73 105 233 p3208
      have v3272:= L3 F 107 109 111 p3244
      have v2302:= L3 F 75 107 123 p3269
      have v4727:= L3 F 43 107 123 p3270
      have v4958:= L4 F 107 109 113 125 p3319
      have v2658:= L4 F 45 107 109 125 p3328
      have v7150:= L4 F 45 77 107 109 p3330
      have v174:= L4 F 77 109 113 125 p3337
      have v296:= L4 F 45 109 113 125 p3338
      have v5747:= L4 F 109 113 125 237 p3339
      have v96:= L4 F 45 77 109 113 p3340
      have v683:= L4 F 77 109 113 237 p3341
      have v717:= L4 F 45 109 113 237 p3342
      have v286:= L4 F 45 77 109 125 p3349
      have v834:= L4 F 77 109 125 237 p3350
      have v7533:= L4 F 45 77 109 237 p3352
      have v755:= L4 F 109 113 125 129 p3360
      have v178:= L4 F 79 111 113 127 p3398
      have v251:= L4 F 47 111 113 127 p3399
      have v494:= L4 F 111 113 127 239 p3400
      have v236:= L4 F 47 79 111 113 p3401
      have v689:= L4 F 47 111 113 239 p3403
      have v426:= L4 F 47 79 111 127 p3420
      have v2786:= L4 F 47 111 127 239 p3422
      have v3270:= L4 F 111 113 127 129 p3431
      have v1120:= L4 F 111 113 239 241 p3432
      have v1439:= L4 F 111 113 129 241 p3472
      have v1441:= L4 F 109 113 129 241 p3482
      have v41:= L7 F 80 104 108 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3496 h24 u0 u1 u2 u3 u4 u5 u6)
      have v75:= L7 F 80 104 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3497 h24 u0 u1 u2 u3 u4 u5 u6)
      have v113:= L7 F 80 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3498 h24 u0 u1 u2 u3 u4 u5 u6)
      have v165:= L7 F 80 104 108 110 113 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3499 h24 u0 u1 u2 u3 u4 u5 u6)
      have v124:= L7 F 104 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3500 h24 u0 u1 u2 u3 u4 u5 u6)
      have v3483:= L8 F 80 104 108 110 113 128 240 368 p3501
      have v238:= L7 F 80 104 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3502 h24 u0 u1 u2 u3 u4 u5 u6)
      have v6664:= L2 F 273 369 p3507
      have v97:= L2 F 281 369 p3509
      have v504:= L2 F 285 369 p3510
      have v6666:= L2 F 287 369 p3511
      have v92:= L2 F 297 369 p3513
      have v580:= L2 F 301 369 p3514
      have v8307:= L2 F 303 369 p3515
      have v3964:= L2 F 309 369 p3516
      have v2215:= L2 F 311 369 p3517
      have v39:= L2 F 321 369 p3519
      have v48:= L2 F 329 369 p3521
      have v161:= L2 F 333 369 p3522
      have v705:= L2 F 335 369 p3523
      have v7972:= L2 F 341 369 p3524
      have v823:= L2 F 343 369 p3525
      have v210:= L2 F 353 369 p3527
      have v4123:= L2 F 359 369 p3529
      have v852:= L3 F 115 117 123 p3536
      have v745:= L4 F 85 115 117 125 p3613
      have v4117:= L4 F 53 115 117 125 p3614
      have v462:= L4 F 85 117 121 125 p3623
      have v452:= L4 F 53 117 121 125 p3624
      have v3589:= L4 F 53 117 121 245 p3631
      have v340:= L4 F 85 101 117 125 p3632
      have v718:= L4 F 53 101 117 125 p3633
      have v411:= L4 F 53 85 117 125 p3635
      have v121:= L4 F 85 117 125 245 p3636
      have v1767:= L4 F 53 117 125 245 p3637
      have v4497:= L8 F 52 84 100 114 117 120 244 372 p3644
      have v4520:= L2 F 259 373 p3652
      have v345:= L4 F 87 119 121 127 p3686
      have v711:= L4 F 55 119 121 127 p3687
      have v4311:= L4 F 119 121 127 247 p3688
      have v3435:= L4 F 55 87 119 121 p3692
      have v3433:= L4 F 55 119 121 247 p3694
      have v2306:= L4 F 55 115 119 127 p3697
      have v1727:= L4 F 87 103 119 127 p3705
      have v2112:= L4 F 55 103 119 127 p3706
      have v267:= L4 F 55 87 119 127 p3708
      have v407:= L4 F 87 119 127 247 p3709
      have v239:= L4 F 55 119 127 247 p3710
      have v631:= L4 F 55 87 119 247 p3714
      have v721:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
      have v4414:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
      have v566:= L8 F 56 88 104 116 118 121 128 376 p3795
      have v978:= L2 F 281 377 p3802
      have v3484:= L2 F 369 377 p3824
      have v369:= L4 F 115 123 125 127 p3826
      have v158:= L4 F 107 123 125 127 p3827
      have v255:= L4 F 91 123 125 127 p3828
      have v181:= L4 F 59 123 125 127 p3829
      have v699:= L4 F 61 117 123 125 p3908
      have v66:= L8 F 60 92 108 116 125 128 252 380 p3936
      have v95:= L8 F 60 92 108 122 125 128 252 380 p3938
      have v977:= L8 F 60 92 116 122 125 128 252 380 p3939
      have v577:= L8 F 60 108 116 122 125 128 252 380 p3940
      have v242:= L8 F 92 108 116 122 125 128 252 380 p3941
      have v570:= L2 F 281 381 p3949
      have v101:= L2 F 321 381 p3959
      have v539:= L2 F 329 381 p3961
      have v36:= L2 F 369 381 p3971
      have v679:= L4 F 63 119 123 127 p3991
      have v1492:= L4 F 63 95 123 127 p3996
      have v127:= L8 F 62 94 110 118 127 128 254 382 p4010
      have v199:= L8 F 62 94 110 122 127 128 254 382 p4011
      have v759:= L8 F 62 94 118 122 127 128 254 382 p4012
      have v354:= L8 F 62 110 118 122 127 128 254 382 p4013
      have v984:= L8 F 94 110 118 122 127 128 254 382 p4014
      have v6662:= L2 F 273 383 p4020
      have v756:= L2 F 281 383 p4022
      have v206:= L2 F 321 383 p4032
      have v402:= L2 F 329 383 p4034
      have v1046:= L2 F 353 383 p4040
      have v125:= L2 F 369 383 p4044
      have v5128:= L2 F 381 383 p4047
      have v3247:= L4 F 121 125 127 129 p4048
      have v253:= L4 F 113 125 127 129 p4049
      have v77:= L4 F 65 125 127 129 p4051
      have v6787:= L4 F 113 121 127 129 p4053
      have v1764:= L4 F 97 121 127 129 p4054
      have v3022:= L4 F 65 121 127 129 p4055
      have v306:= L4 F 97 113 127 129 p4057
      have v40:= L4 F 65 113 127 129 p4058
      have v442:= L4 F 65 97 127 129 p4060
      have v782:= L4 F 113 121 125 129 p4063
      have v309:= L4 F 65 121 125 129 p4065
      have v387:= L4 F 97 113 125 129 p4067
      have v142:= L4 F 65 113 125 129 p4068
      have v465:= L4 F 65 97 125 129 p4070
      have v4276:= L4 F 97 113 121 129 p4073
      have v684:= L4 F 65 113 121 129 p4074
      have v3451:= L4 F 65 97 121 129 p4076
      have v349:= L4 F 65 97 113 129 p4079
      have v5587:= L8 F 96 112 120 124 126 129 256 384 p4088
      have v6669:= L2 F 259 385 p4090
      have v1692:= L4 F 149 153 157 181 p4591
      have v3979:= L4 F 149 153 157 213 p4592
      have v448:= L4 F 149 153 181 213 p4597
      have v815:= L4 F 21 149 153 213 p4599
      have v378:= L4 F 21 149 181 213 p4609
      have v7549:= L5 F 20 149 152 156 212 (fun u0 u1 u2 u3 u4 => p4614 u0 h66 h73 u1 u2 u3 u4)
      have v380:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
      have v788:= L4 F 149 181 213 245 p4622
      have v1696:= L4 F 151 153 159 183 p4629
      have v3904:= L4 F 151 153 183 215 p4635
      have v4707:= L4 F 23 151 159 183 p4652
      have v6198:= L4 F 23 151 159 215 p4653
      have v979:= L4 F 23 151 183 215 p4657
      have v3149:= L5 F 22 151 152 158 214 (fun u0 u1 u2 u3 u4 => p4662 u0 h67 h73 u1 u2 u3 u4)
      have v796:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
      have v7644:= L4 F 151 153 215 217 p4667
      have v260:= L3 F 149 151 153 (fun u0 u1 u2 => p4675 h12 u0 u1 u2)
      have v805:= L3 F 151 153 185 (fun u0 u1 u2 => p4684 h12 u0 u1 u2)
      have v457:= L3 F 149 153 185 (fun u0 u1 u2 => p4694 h12 u0 u1 u2)
      have v5356:= L3 F 153 185 217 (fun u0 u1 u2 => p4715 u0 u1 u2 h124)
      have v731:= L2 F 157 159 p4720
      have v532:= L2 F 157 187 p4729
      have v2652:= L2 F 157 219 p4730
      have v536:= L2 F 159 187 p4739
      have v743:= L2 F 159 219 p4740
      have v2654:= L2 F 187 219 p4750
      have v212:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
      have v4828:= L3 F 149 157 189 p4770
      have v4861:= L3 F 149 157 221 p4771
      have v5088:= L3 F 157 189 221 p4776
      have v4704:= L3 F 151 159 223 p4826
      have v419:= L4 F 165 169 173 181 p4964
      have v2141:= L4 F 37 165 169 181 p4970
      have v337:= L4 F 37 165 173 181 p4976
      have v3237:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
      have v7560:= L4 F 36 165 168 172 (fun u0 u1 u2 u3 => p4987 u0 h66 h81 u1 u2 u3 h114)
      have v643:= L4 F 167 169 175 183 p5002
      have v713:= L4 F 39 167 175 183 p5024
      have v6337:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v4696:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => p5035 u0 h67 h81 u1 u2 u3 h115)
      have v1616:= L4 F 41 167 169 233 p5059
      have v1255:= L6 F 40 164 166 169 184 232 (fun u0 u1 u2 u3 u4 u5 => p5082 u0 h68 u1 u2 u3 u4 u5)
      have v1961:= L3 F 45 173 237 (fun u0 u1 u2 => p5162 u0 u1 h88 u2)
      have v288:= L2 F 173 175 (fun u0 u1 => p5230 u0 u1 h88)
      have v167:= L2 F 169 175 (fun u0 u1 => p5234 u0 u1 h88)
      have v78:= L2 F 175 193 (fun u0 u1 => p5237 u0 h88 u1)
      have v28:= L2 F 175 241 (fun u0 u1 => p5240 u0 h88 u1)
      have v237:= L2 F 169 173 (fun u0 u1 => p5244 u0 u1 h88)
      have v54:= L2 F 173 193 (fun u0 u1 => p5247 u0 h88 u1)
      have v44:= L2 F 173 241 (fun u0 u1 => p5250 u0 h88 u1)
      have v82:= L2 F 169 193 (fun u0 u1 => p5253 u0 h88 u1)
      have v35:= L2 F 169 241 (fun u0 u1 => p5256 u0 h88 u1)
      have v30:= L2 F 193 241 (fun u0 u1 => p5259 h88 u0 u1)
      have v342:= L4 F 179 181 183 187 p5271
      have v3920:= L4 F 51 179 183 187 p5289
      have v2598:= L4 F 179 181 183 185 p5313
      have v4718:= L4 F 149 179 181 189 p5325
      have v299:= L7 F 52 148 164 181 184 188 244 p5354
      have v2599:= L7 F 52 148 164 178 181 188 244 p5355
      have v526:= L7 F 52 164 178 181 184 188 244 p5358
      have v3276:= L7 F 52 148 164 178 181 184 188 p5359
      have v3970:= L4 F 55 151 183 185 p5377
      have v4805:= L4 F 55 151 183 191 p5393
      have v1254:= L4 F 55 151 167 183 p5396
      have v329:= L7 F 54 150 166 183 184 190 246 p5400
      have v508:= L7 F 54 166 178 183 184 190 246 p5403
      have v4711:= L7 F 54 150 166 178 183 184 190 p5404
      have v207:= L3 F 181 183 185 (fun u0 u1 u2 => p5412 u0 u1 u2 h124)
      have v477:= L4 F 153 183 185 193 p5415
      have v172:= L3 F 183 185 193 (fun u0 u1 u2 => p5416 u0 u1 u2 h124)
      have v316:= L3 F 169 183 185 (fun u0 u1 u2 => p5419 u0 u1 u2 h124)
      have v118:= L3 F 153 183 185 (fun u0 u1 u2 => p5421 u0 u1 u2 h124)
      have v511:= L3 F 57 183 185 (fun u0 u1 u2 => p5423 u0 u1 u2 h124)
      have v404:= L3 F 181 185 193 (fun u0 u1 u2 => p5426 u0 u1 u2 h124)
      have v373:= L3 F 169 181 185 (fun u0 u1 u2 => p5429 u0 u1 u2 h124)
      have v157:= L3 F 153 181 185 (fun u0 u1 u2 => p5431 u0 u1 u2 h124)
      have v386:= L3 F 169 185 193 (fun u0 u1 u2 => p5435 u0 u1 u2 h124)
      have v471:= L3 F 153 185 193 (fun u0 u1 u2 => p5437 u0 u1 u2 h124)
      have v903:= L3 F 57 185 193 (fun u0 u1 u2 => p5439 u0 u1 u2 h124)
      have v275:= L3 F 153 169 185 (fun u0 u1 u2 => p5440 u0 u1 u2 h124)
      have v660:= L3 F 57 153 185 (fun u0 u1 u2 => p5443 u0 u1 u2 h124)
      have v5077:= L3 F 179 187 189 p5458
      have v2501:= L3 F 187 189 251 p5464
      have v784:= L4 F 181 187 189 193 p5497
      have v7245:= L4 F 187 189 193 253 p5500
      have v8179:= L4 F 173 181 187 189 p5502
      have v527:= L4 F 181 187 189 253 p5504
      have v890:= L4 F 173 181 189 193 p5512
      have v783:= L4 F 157 181 189 193 p5513
      have v6605:= L4 F 181 189 193 253 p5514
      have v5370:= L4 F 61 181 189 193 p5515
      have v619:= L4 F 173 189 193 253 p5517
      have v909:= L4 F 61 173 189 193 p5518
      have v7243:= L4 F 157 189 193 253 p5519
      have v682:= L4 F 173 181 189 253 p5523
      have v714:= L4 F 157 181 189 253 p5525
      have v658:= L4 F 61 181 189 253 p5527
      have v5076:= L7 F 60 156 172 180 186 189 252 p5533
      have v7582:= L4 F 183 187 191 193 p5540
      have v7343:= L4 F 175 183 191 193 p5545
      have v7580:= L4 F 159 183 191 193 p5546
      have v5091:= L4 F 183 191 193 255 p5547
      have v1115:= L4 F 175 183 191 255 p5566
      have v596:= L4 F 63 183 191 255 p5570
      have v6701:= L3 F 65 185 193 (fun u0 u1 u2 => p5610 u0 h88 u1 u2)
      have v6743:= L3 F 65 193 257 (fun u0 u1 u2 => p5616 u0 h88 u1 u2)
      have v301:= L6 F 64 184 188 190 193 256 (fun u0 u1 u2 u3 u4 u5 => p5621 u0 h80 u1 u2 u3 u4 u5)
      have v6682:= L4 F 73 201 217 233 p5805
      have v789:= L3 F 72 201 232 (fun u0 u1 u2 => p5811 u0 h68 h98 h99 u1 h104 u2)
      have v317:= L3 F 72 201 216 (fun u0 u1 u2 => p5812 u0 h68 h98 h99 u1 h104 u2)
      have v586:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v298:= L3 F 201 216 232 (fun u0 u1 u2 => p5814 h68 h98 h99 u0 h104 u1 u2)
      have v2513:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5901 u0 h70 h98 u1 h104 u2 u3)
      have v290:= L3 F 76 205 236 (fun u0 u1 u2 => p5904 u0 h70 h98 h101 u1 h104 u2)
      have v850:= L3 F 76 205 220 (fun u0 u1 u2 => p5905 u0 h70 h98 h101 u1 h104 u2)
      have v908:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5906 u0 h98 h101 u1 h104 u2 u3)
      have v5674:= L3 F 205 220 236 (fun u0 u1 u2 => p5907 h70 h98 h101 u0 h104 u1 u2)
      have v6385:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5947 u0 h71 h99 u1 h104 u2 u3)
      have v371:= L3 F 78 207 238 (fun u0 u1 u2 => p5949 u0 h71 h99 h101 u1 h104 u2)
      have v4499:= L3 F 78 207 222 (fun u0 u1 u2 => p5950 u0 h71 h99 h101 u1 h104 u2)
      have v475:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5951 u0 h99 h101 u1 h104 u2 u3)
      have v3454:= L3 F 207 222 238 (fun u0 u1 u2 => p5952 h71 h99 h101 u0 h104 u1 u2)
      have v7571:= L4 F 207 223 239 255 p5955
      have v5054:= L4 F 149 213 221 245 p6075
      have v47:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
      have v99:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
      have v85:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v649:= L3 F 213 217 221 (fun u0 u1 u2 => p6089 u0 u1 u2 h112)
      have v1782:= L4 F 213 221 245 253 p6091
      have v3677:= L4 F 151 215 223 247 p6120
      have v733:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => p6127 u0 u1 h99 h105 u2 u3 u4)
      have v105:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v149:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v152:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v379:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6133 u0 h99 h105 u1 u2 u3 u4)
      have v732:= L3 F 215 217 223 (fun u0 u1 u2 => p6134 u0 u1 u2 h112)
      have v2517:= L3 F 215 217 247 (fun u0 u1 u2 => p6135 u0 u1 u2 h124)
      have v7547:= L4 F 215 223 247 255 p6136
      have v62:= L3 F 213 215 217 (fun u0 u1 u2 => p6137 u0 u1 u2 h112)
      have v117:= L3 F 213 215 217 (fun u0 u1 u2 => p6139 u0 u1 u2 h124)
      have v191:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v5947:= L3 F 153 215 217 (fun u0 u1 u2 => p6144 u0 u1 u2 h112)
      have v989:= L3 F 153 215 217 (fun u0 u1 u2 => p6149 u0 u1 u2 h124)
      have v6372:= L3 F 201 213 217 (fun u0 u1 u2 => p6152 u0 u1 u2 h112)
      have v76:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v409:= L3 F 153 213 217 (fun u0 u1 u2 => p6154 u0 u1 u2 h112)
      have v608:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
      have v2522:= L4 F 153 201 213 217 p6157
      have v213:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
      have v680:= L3 F 89 213 217 (fun u0 u1 u2 => p6160 u0 u1 u2 h124)
      have v122:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v2496:= L3 F 153 201 217 (fun u0 u1 u2 => p6163 u0 u1 u2 h112)
      have v14:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v933:= L2 F 89 217 (fun u0 u1 => p6166 u0 u1 h112 h124)
      have v524:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
      have v2392:= L3 F 89 153 217 (fun u0 u1 u2 => p6171 u0 u1 u2 h124)
      have v656:= L3 F 219 221 223 p6183
      have v450:= L3 F 213 219 221 (fun u0 u1 u2 => p6225 u0 u1 u2 h112)
      have v780:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
      have v547:= L3 F 219 221 253 (fun u0 u1 u2 => p6227 u0 u1 h112 u2)
      have v22:= L3 F 205 213 221 (fun u0 u1 u2 => p6240 u0 u1 u2 h112)
      have v23:= L3 F 213 221 253 (fun u0 u1 u2 => p6241 u0 u1 h112 u2)
      have v266:= L3 F 157 213 221 (fun u0 u1 u2 => p6242 u0 u1 u2 h112)
      have v135:= L3 F 93 213 221 (fun u0 u1 u2 => p6243 u0 u1 u2 h112)
      have v141:= L3 F 205 221 253 (fun u0 u1 u2 => p6244 u0 u1 h112 u2)
      have v7373:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
      have v272:= L3 F 157 221 253 (fun u0 u1 u2 => p6247 u0 u1 h112 u2)
      have v200:= L3 F 93 221 253 (fun u0 u1 u2 => p6248 u0 u1 h112 u2)
      have v3308:= L4 F 93 205 213 221 p6252
      have v1835:= L4 F 93 213 221 253 p6254
      have v7542:= L4 F 93 205 221 253 p6257
      have v2106:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v437:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v3336:= L3 F 219 223 255 (fun u0 u1 u2 => p6270 u0 u1 h112 u2)
      have v187:= L3 F 207 215 223 (fun u0 u1 u2 => p6273 u0 u1 u2 h112)
      have v259:= L3 F 215 223 255 (fun u0 u1 u2 => p6274 u0 u1 h112 u2)
      have v335:= L3 F 159 215 223 (fun u0 u1 u2 => p6275 u0 u1 u2 h112)
      have v240:= L3 F 95 215 223 (fun u0 u1 u2 => p6276 u0 u1 u2 h112)
      have v244:= L3 F 207 223 255 (fun u0 u1 u2 => p6277 u0 u1 h112 u2)
      have v302:= L3 F 159 207 223 (fun u0 u1 u2 => p6278 u0 u1 u2 h112)
      have v2507:= L3 F 95 207 223 (fun u0 u1 u2 => p6279 u0 u1 u2 h112)
      have v490:= L3 F 159 223 255 (fun u0 u1 u2 => p6280 u0 u1 h112 u2)
      have v269:= L3 F 95 223 255 (fun u0 u1 u2 => p6281 u0 u1 h112 u2)
      have v4815:= L4 F 95 215 223 255 p6297
      have v770:= L3 F 217 221 223 (fun u0 u1 u2 => p6311 u0 u1 u2 h112)
      have v179:= L3 F 221 223 257 (fun u0 u1 u2 => p6313 u0 u1 h112 u2)
      have v155:= L3 F 97 221 223 (fun u0 u1 u2 => p6315 u0 u1 u2 h112)
      have v7716:= L3 F 97 221 257 (fun u0 u1 u2 => p6334 u0 u1 h112 u2)
      have v45:= L4 F 96 216 220 256 (fun u0 u1 u2 u3 => p6346 u0 h80 h104 u1 u2 h112 u3)
      have v58:= L4 F 96 216 222 256 (fun u0 u1 u2 u3 => p6347 u0 h80 h104 u1 u2 h112 u3)
      have v549:= L4 F 96 220 222 256 (fun u0 u1 u2 u3 => p6348 u0 h80 h104 u1 u2 h112 u3)
      have v3933:= L4 F 96 216 220 222 (fun u0 u1 u2 u3 => p6350 u0 h80 h104 u1 u2 u3 h112)
      have v3672:= L5 F 96 216 220 222 256 (fun u0 u1 u2 u3 u4 => p6351 u0 h104 u1 u2 u3 h112 u4)
      have v6390:= L4 F 216 220 222 256 (fun u0 u1 u2 u3 => p6352 h80 h104 u0 u1 u2 h112 u3)
      have v119:= L3 F 201 233 241 (fun u0 u1 u2 => p6516 u0 u1 u2 h124)
      have v112:= L3 F 169 233 241 (fun u0 u1 u2 => p6517 u0 u1 u2 h124)
      have v231:= L3 F 105 233 241 (fun u0 u1 u2 => p6518 u0 u1 u2 h124)
      have v939:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v6300:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
      have v257:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
      have v415:= L5 F 104 168 200 233 240 (fun u0 u1 u2 u3 u4 => p6529 u0 u1 u2 h114 h115 u3 u4)
      have v605:= L4 F 205 237 241 253 p6598
      have v5027:= L4 F 173 237 241 253 p6599
      have v875:= L4 F 109 237 241 253 p6600
      have v753:= L4 F 173 205 237 241 p6601
      have v595:= L4 F 109 205 237 241 p6602
      have v2514:= L4 F 173 205 237 253 p6610
      have v936:= L4 F 109 205 237 253 p6611
      have v7545:= L4 F 109 173 237 253 p6612
      have v416:= L5 F 108 172 237 240 252 (fun u0 u1 u2 u3 u4 => p6618 u0 u1 h114 h117 u2 u3 u4)
      have v607:= L4 F 207 239 241 255 p6631
      have v6568:= L4 F 175 207 239 241 p6634
      have v2788:= L4 F 111 175 239 241 p6636
      have v7664:= L4 F 175 207 239 255 p6653
      have v938:= L4 F 111 207 239 255 p6654
      have v3164:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => p6657 u0 u1 u2 h115 h117 u3 u4)
      have v554:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => p6661 u0 u1 h115 h117 u2 u3 u4)
      have v555:= L3 F 237 239 241 (fun u0 u1 u2 => p6668 h88 u0 u1 u2)
      have v3058:= L3 F 233 239 241 (fun u0 u1 u2 => p6672 h88 u0 u1 u2)
      have v6466:= L3 F 113 239 241 (fun u0 u1 u2 => p6679 u0 h88 u1 u2)
      have v558:= L3 F 233 237 241 (fun u0 u1 u2 => p6682 h88 u0 u1 u2)
      have v1122:= L3 F 113 233 241 (fun u0 u1 u2 => p6695 u0 h88 u1 u2)
      have v777:= L6 F 112 232 236 238 241 256 (fun u0 u1 u2 u3 u4 u5 => p6705 u0 h104 u1 u2 u3 u4 u5)
      have v68:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
      have v138:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
      have v514:= L3 F 117 245 253 (fun u0 u1 u2 => p6770 u0 u1 h124 u2)
      have v109:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
      have v134:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
      have v115:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
      have v91:= L3 F 183 247 255 (fun u0 u1 u2 => p6802 u0 u1 h124 u2)
      have v876:= L3 F 119 247 255 (fun u0 u1 u2 => p6803 u0 u1 h124 u2)
      have v116:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v258:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
      have v383:= L3 F 119 183 247 (fun u0 u1 u2 => p6809 u0 u1 u2 h124)
      have v2485:= L4 F 183 215 247 255 p6823
      have v3755:= L3 F 245 247 257 (fun u0 u1 u2 => p6838 u0 u1 h124 u2)
      have v470:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
      have v5003:= L3 F 185 245 247 (fun u0 u1 u2 => p6841 u0 u1 u2 h124)
      have v853:= L3 F 121 245 247 (fun u0 u1 u2 => p6842 u0 u1 u2 h124)
      have v696:= L3 F 233 247 257 (fun u0 u1 u2 => p6843 u0 u1 h124 u2)
      have v6204:= L3 F 185 233 247 (fun u0 u1 u2 => p6848 u0 u1 u2 h124)
      have v3982:= L3 F 233 245 257 (fun u0 u1 u2 => p6853 u0 u1 h124 u2)
      have v804:= L3 F 121 245 257 (fun u0 u1 u2 => p6856 u0 u1 h124 u2)
      have v864:= L3 F 185 233 245 (fun u0 u1 u2 => p6858 u0 u1 u2 h124)
      have v110:= L6 F 120 184 216 232 244 256 (fun u0 u1 u2 u3 u4 u5 => p6873 u0 u1 u2 u3 u4 h124 u5)
      have v80:= L6 F 120 184 216 232 246 256 (fun u0 u1 u2 u3 u4 u5 => p6874 u0 u1 u2 u3 u4 h124 u5)
      have v498:= L6 F 120 184 216 232 244 246 (fun u0 u1 u2 u3 u4 u5 => p6875 u0 u1 u2 u3 u4 u5 h124)
      have v102:= L6 F 120 184 216 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6876 u0 u1 u2 u3 u4 h124 u5)
      have v289:= L6 F 120 184 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6877 u0 u1 u2 u3 u4 h124 u5)
      have v5043:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
      have v983:= L6 F 184 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6879 u0 u1 u2 u3 u4 h124 u5)
      have v5671:= L4 F 123 187 251 253 p6894
      have v3379:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => p6916 u0 u1 u2 h117 h121 u3 u4)
      have v7081:= L4 F 189 237 245 253 p6949
      have v7085:= L4 F 189 221 245 253 p6951
      have v1769:= L4 F 125 221 245 253 p6952
      have v512:= L7 F 124 188 220 236 244 253 256 p6958
      have v5670:= L7 F 124 188 236 244 250 253 256 p6962
      have v2500:= L7 F 124 220 236 244 250 253 256 p6963
      have v491:= L7 F 126 190 222 238 246 255 256 p7001
      have v3387:= L7 F 126 190 222 246 250 255 256 p7003
      have v6567:= L3 F 253 255 257 (fun u0 u1 u2 => p7009 h112 u0 u1 u2)
      have v480:= L4 F 193 253 255 257 p7010
      have v192:= L3 F 241 255 257 (fun u0 u1 u2 => p7012 u0 h124 u1 u2)
      have v245:= L2 F 255 257 (fun u0 u1 => p7013 h112 h124 u0 u1)
      have v593:= L3 F 193 255 257 (fun u0 u1 u2 => p7014 u0 h124 u1 u2)
      have v907:= L3 F 241 255 257 (fun u0 u1 u2 => p7016 h112 u0 u1 u2)
      have v6735:= L3 F 193 255 257 (fun u0 u1 u2 => p7019 u0 h112 u1 u2)
      have v376:= L3 F 241 253 257 (fun u0 u1 u2 => p7022 u0 h124 u1 u2)
      have v170:= L2 F 253 257 (fun u0 u1 => p7023 h112 h124 u0 u1)
      have v941:= L3 F 193 253 257 (fun u0 u1 u2 => p7024 u0 h124 u1 u2)
      have v438:= L3 F 241 253 257 (fun u0 u1 u2 => p7026 h112 u0 u1 u2)
      have v533:= L3 F 193 253 257 (fun u0 u1 u2 => p7029 u0 h112 u1 u2)
      have v69:= L2 F 241 257 (fun u0 u1 => p7032 h112 u0 h124 u1)
      have v900:= L3 F 129 241 257 (fun u0 u1 u2 => p7034 u0 u1 h124 u2)
      have v70:= L2 F 193 257 (fun u0 u1 => p7035 u0 h112 h124 u1)
      have v307:= L2 F 129 257 (fun u0 u1 => p7036 u0 h112 h124 u1)
      have v582:= L3 F 129 193 257 (fun u0 u1 u2 => p7037 u0 u1 h124 u2)
      have v3426:= L3 F 193 241 257 (fun u0 u1 u2 => p7038 u0 h112 u1 u2)
      have v3386:= L5 F 23 87 121 151 215 (fun u0 u1 u2 u3 u4 => p8503 u0 u1 u2 u3 u4 h124)
      have v8303:= L5 F 41 127 153 169 255 (fun u0 u1 u2 u3 u4 => p8716 h12 u0 u1 u2 u3 u4)
      have v7807:= L4 F 55 97 153 183 (fun u0 u1 u2 u3 => p8889 h12 u0 u1 u2 u3 h112)
      have v567:= L5 F 65 73 153 193 201 (fun u0 u1 u2 u3 u4 => p8981 h12 u0 u1 u2 u3 u4)
      have v3699:= L5 F 65 87 153 193 215 (fun u0 u1 u2 u3 u4 => p8987 h12 u0 u1 u2 u3 u4)
      have v630:= L4 F 65 97 153 193 (fun u0 u1 u2 u3 => p8991 h12 u0 u1 u2 u3 h112)
      have v7929:= L4 F 65 121 153 193 (fun u0 u1 u2 u3 => p8998 h12 u0 u1 u2 u3 h124)
      have v960:= L5 F 73 77 153 201 205 (fun u0 u1 u2 u3 u4 => p9049 h12 u0 u1 u2 u3 u4)
      have v7706:= L4 F 73 97 153 201 (fun u0 u1 u2 u3 => p9057 h12 u0 u1 u2 u3 h112)
      have v6791:= L4 F 73 121 153 201 (fun u0 u1 u2 u3 => p9064 h12 u0 u1 u2 u3 h124)
      have v589:= L4 F 87 97 153 215 (fun u0 u1 u2 u3 => p9162 h12 u0 u1 u2 u3 h112)
      have v3510:= L4 F 87 121 153 215 (fun u0 u1 u2 u3 => p9169 h12 u0 u1 u2 u3 h124)
      have v1004:= L4 F 97 113 153 241 (fun u0 u1 u2 u3 => p9216 h12 u0 u1 u2 h112 u3)
      have v468:= L3 F 97 121 153 (fun u0 u1 u2 => p9219 h12 u0 u1 u2 h112 h124)
      have v4802:= L6 F 55 65 87 183 193 215 p13481
      have v3384:= L5 F 55 87 121 183 215 (fun u0 u1 u2 u3 u4 => p13663 u0 u1 u2 u3 u4 h124)
      have v4512:= L4 F 55 97 121 183 (fun u0 u1 u2 u3 => p13713 u0 u1 u2 u3 h112 h124)
      have v6516:= L6 F 65 73 77 193 201 205 p14795
      have v617:= L5 F 65 73 97 193 201 (fun u0 u1 u2 u3 u4 => p14803 u0 u1 u2 u3 u4 h112)
      have v5511:= L6 F 65 73 113 193 201 241 p14807
      have v5812:= L6 F 65 73 119 193 201 247 p14809
      have v8233:= L5 F 65 97 111 193 239 (fun u0 u1 u2 u3 u4 => p14961 u0 u1 u2 u3 h112 u4)
      have v8385:= L4 F 73 97 121 201 (fun u0 u1 u2 u3 => p15659 u0 u1 u2 u3 h112 h124)
      have v5557:= L5 F 73 113 121 201 241 (fun u0 u1 u2 u3 u4 => p15693 u0 u1 u2 u3 u4 h124)
      have v847:= L4 F 87 97 121 215 (fun u0 u1 u2 u3 => p16534 u0 u1 u2 u3 h112 h124)
      have v3381:= L5 F 87 121 123 215 251 (fun u0 u1 u2 u3 u4 => p16584 u0 u1 u2 u3 h124 u4)
      have v5:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v6251:= L4 F 44 52 172 180 p17236
      have v10:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v7536:= L4 F 44 76 172 204 p17242
      have v7534:= L4 F 44 112 172 240 p17247
      have v11:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v9:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v8:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v3:= L2 F 64 192 (fun u0 u1 => p17294 u0 u1 h97)
      have v50:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v12:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v37:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v2:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v13:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v1:= L2 F 112 240 (fun u0 u1 => p17318 u0 h97 u1)
      have v0:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
      have v4:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
      have v7540:= L4 F 76 84 204 212 p17335
      have v7532:= L4 F 76 112 204 240 p17338
      have v3307:= L4 F 76 124 204 252 p17340
      have v2504:= L4 F 78 86 206 214 p17343
      have v7575:= L4 F 84 124 212 252 p17353
      have v932:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v930:= L2 F 517 1322 p18045
      have v612:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v2559:= L2 F 1323 1342 p18065
      have v6569:= L2 F 519 1342 p18066
      have v929:= L3 F 519 1323 1344 p18068
      have v2577:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
      have v927:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v2578:= L2 F 1365 1384 p18109
      have v925:= L2 F 1367 1386 p18111
      have v6608:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
      have v923:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v6609:= L2 F 1407 1426 p18153
      have v921:= L2 F 1409 1428 p18155
      have v478:= L3 F 28 156 540 p18169
      have v6333:= L2 F 1427 1446 p18174
      have v611:= L2 F 1429 1448 p18176
      have v949:= L3 F 541 1427 1448 p18177
      have v948:= L3 F 541 1429 1450 p18179
      have v398:= L3 F 30 158 542 p18190
      have v947:= L2 F 1449 1468 p18197
      have v6649:= L3 F 543 1447 1468 p18198
      have v6612:= L2 F 1451 1470 p18199
      have v610:= L3 F 543 1449 1470 p18200
      have v6613:= L3 F 543 1451 1472 p18202
      have v6614:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v917:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v6617:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v6615:= L2 F 1491 1510 p18241
      have v915:= L2 F 1493 1512 p18243
      have v6618:= L2 F 1495 1514 p18245
      have v540:= L2 F 1511 1530 p18262
      have v601:= L2 F 1513 1532 p18264
      have v6621:= L2 F 1515 1534 p18266
      have v6624:= L2 F 1531 1550 p18283
      have v600:= L2 F 1533 1552 p18285
      have v6622:= L2 F 1535 1554 p18287
      have v6625:= L2 F 1551 1570 p18304
      have v190:= L2 F 1553 1572 p18306
      have v6627:= L2 F 1555 1574 p18308
      have v6630:= L2 F 1571 1590 p18325
      have v609:= L2 F 1573 1592 p18327
      have v6628:= L2 F 1575 1594 p18329
      have v602:= L3 F 58 186 570 p18337
      have v913:= L2 F 1593 1612 p18348
      have v6631:= L3 F 571 1591 1612 p18349
      have v729:= L2 F 1595 1614 p18350
      have v749:= L3 F 571 1593 1614 p18351
      have v914:= L2 F 1613 1632 p18369
      have v6633:= L2 F 1615 1634 p18371
      have v916:= L2 F 1633 1652 p18390
      have v6634:= L2 F 1635 1654 p18392
      have v918:= L2 F 1653 1672 p18411
      have v6635:= L2 F 1655 1674 p18413
      have v919:= L2 F 1673 1692 p18432
      have v6636:= L2 F 1675 1694 p18434
      have v920:= L2 F 1693 1712 p18453
      have v6637:= L2 F 1695 1714 p18455
      have v922:= L2 F 1713 1732 p18474
      have v6638:= L2 F 1715 1734 p18476
      have v924:= L2 F 1733 1752 p18495
      have v6639:= L2 F 1735 1754 p18497
      have v928:= L3 F 90 218 602 p18505
      have v6640:= L2 F 1755 1774 p18518
      have v926:= L3 F 603 1753 1774 p18519
      have v173:= L2 F 1775 1794 p18539
      have v479:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v723:= L2 F 1795 1814 p18560
      have v618:= L3 F 613 1795 1816 p18563
      have v447:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v6583:= L2 F 1817 1836 p18583
      have v3297:= L3 F 615 1815 1836 p18584
      have v944:= L3 F 615 1817 1838 p18586
      have v446:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v912:= L2 F 1839 1858 p18606
      have v791:= L3 F 619 1837 1858 p18607
      have v911:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v561:= L2 F 1859 1878 p18627
      have v559:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v560:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have v215:= R v12 v290 102
      have v26:= R (R v215 v5747 118) v174 38
      have v747:= R (R v375 v158 53) v369 57
      have v751:= R (R v104 v231 52) v112 84
      have v757:= R v45 v122 108
      have v647:= R (R v75 v400 40) v178 55
      have v439:= R v375 (R v160 v434 129) 177
      have v403:= R (R v58 v907 128) v244 111
      have v451:= R (R v45 v23 110) v438 128
      have v830:= R v58 v259 111
      have v443:= R v830 v907 128
      have v367:= R v104 v87 19
      have v162:= R v99 (R v85 v788 122) 74
      have v820:= R v262 v107 18
      have v701:= R v375 v434 177
      have v839:= R v221 v7303 18
      have v719:= R v127 v125 191
      have v292:= R v75 v719 184
      have v436:= R v57 v59 31
      have v794:= R v57 v31 31
      have v584:= R v75 v251 55
      have v968:= R v6385 v244 111
      have v546:= R (R v212 v7580 79) v7582 93
      have v341:= R v478 (R v398 (R v949 v610 724) 271) 270
      have v740:= R v297 v564 151
      have v473:= R v312 v107 18
      have v877:= R (R v80 v115 123) v989 108
      have v846:= R (R v102 v109 122) v404 92
      have v579:= R (R v66 v53 30) v286 54
      have v568:= R (R (R (R (R v66 v1767 58) v1769 126) v1772 46) v174 54) v19 30
      have v625:= R v143 v48 164
      have v332:= R v221 v123 52
      have v311:= R v42 v53 30
      have v831:= R (R (R v3 (R v10 (R v311 v7 16) 22) 32) v288 86) v78 96
      have v664:= R (R v10 v237 86) v53 22
      have v781:= R v1 (R v4 v443 127) 120
      have v802:= R (R v781 v3247 63) v782 56
      have v509:= R v561 (R v559 v560 313) 939
      have v703:= R v375 (R v444 v3253 141) 177
      have v183:= R (R (R (R v703 v181 29) v255 45) v158 53) v369 57
      have v250:= R v444 (R v160 v3260 129) 141
      have v422:= R v41 (R v165 v3270 55) 64
      have v315:= R v338 v40 64
      have v623:= R (R v113 v253 64) v251 55
      have v849:= R (R (R v27 v60 11) v106 44) v33 16
      have v985:= R v526 (R v3276 v788 74) 122
      have v139:= R (R v143 v38 34) v81 40
      have v884:= R (R (R v114 (R v312 v175 148) 160) v87 19) v150 31
      have v722:= R (R (R (R v447 (R v446 (R v559 (R v3297 (R v791 (R v561 v560 939) 929) 918) 313) 309) 307) v3303 57) v673 53) v3306 51
      have v377:= R v3 v82 96
      have v108:= R (R (R (R v3307 v3308 102) (R (R (R (R v7540 v792 38) v7542 102) v842 42) v1835 106) 126) v792 38) v3313 62
      have v715:= R v5 v82 84
      have v21:= R (R (R v5 v377 84) v523 20) v256 32
      have v795:= R (R (R v105 (R (R v149 (R (R v4 (R (R (R (R (R (R v110 (R v37 (R (R (R v1 (R (R (R v41 v719 184) v178 55) v174 54) 56) v257 52) v112 120) 39) 116) v77 64) v31 31) v240 47) v187 103) v179 128) 63) v258 59) 111) (R v105 (R v149 v7547 111) 123) 127) 123) v193 75) v60 43
      have v797:= R v152 v259 111
      have v270:= R v797 v115 123
      have v449:= R v796 v193 11
      have v458:= R v152 (R v105 (R v449 v335 79) 75) 111
      have v224:= R (R v2 (R (R v162 (R (R v12 (R (R (R v0 (R (R (R (R v47 (R (R (R (R v3 (R (R (R v222 (R (R (R v3 (R v102 (R (R v4 (R (R v57 v77 64) v31 31) 63) v115 127) 123) 32) (R (R (R v4 v794 63) v245 127) v307 64) 128) v24 160) 140) v795 11) v7 16) 32) v82 96) v448 76) v378 10) 74) v373 92) v109 122) v21 28) 62) v23 126) v81 40) 38) v22 102) 110) v62 108) 106) (R v2 (R (R v162 (R (R v12 (R (R (R (R (R v47 (R (R (R (R (R v0 (R v3 (R (R (R v34 (R (R (R (R (R v3 v57 32) (R (R (R v4 (R (R (R v152 (R v379 (R v3387 (R (R (R v796 (R (R v3379 v536 93) v3381 61) 79) v3384 91) v3386 11) 125) 75) 43) v259 111) v115 123) 127) v3395 95) v31 63) 31) (R (R (R (R v1 (R v4 (R (R v422 v174 54) v265 52) 63) 56) v245 127) v69 120) v81 40) 128) v97 184) v24 160) 140) v309 64) v7 16) 32) 62) v313 44) v82 96) v448 76) v378 10) 74) v109 122) v21 28) v450 109) v23 126) 38) v22 102) 110) v62 108) 106) 60
      have v810:= R (R (R (R v4 v797 127) v3433 123) v3435 43) v711 63
      have v801:= R (R (R v1 (R (R (R (R v566 (R v3483 v3484 184) 188) v178 55) v174 54) v265 52) 56) v81 40) v35 120
      have v573:= R (R v9 (R v2 (R (R (R (R v99 (R v47 (R (R (R v12 (R (R v377 (R v58 (R (R v0 (R (R (R (R (R v37 (R v4 v801 63) 39) v259 127) v187 103) v3589 58) v309 64) 62) v313 44) 111) 32) v804 128) 38) v22 102) v23 126) 122) 110) (R (R (R v2 (R (R (R v85 (R v45 v804 128) 122) (R v9 (R (R (R (R (R (R (R v380 (R v0 (R v12 (R (R (R (R (R (R v149 (R v4 (R (R v37 v801 39) v187 103) 63) 111) v270 127) v802 64) v452 58) v260 75) v3510 43) 38) 62) 76) v22 102) v23 126) v266 78) v62 108) v313 44) v223 10) 26) 110) v62 108) 106) v21 28) v224 90) 74) v21 28) v62 108) 106) 26) v224 90
      have v314:= R v1 (R (R (R v12 (R (R v568 (R v41 v36 184) 190) v174 54) 38) v22 102) v142 64) 56
      have v569:= R v1 v35 120
      have v381:= R v0 (R v569 v568 56) 62
      have v456:= R v2 (R (R v0 (R (R (R (R (R (R v1 (R v42 (R (R (R v211 (R (R v99 (R (R v12 v568 38) v22 102) 110) v223 74) 10) v101 190) v24 140) 160) 56) v307 64) v69 120) v70 96) v7 16) v19 30) 62) v68 126) 106
      have v571:= R v2 (R v47 (R v85 (R (R v9 (R (R v380 v260 76) v223 10) 26) v266 78) 110) 74) 106
      have v572:= R (R (R v9 (R v2 (R (R (R (R v571 (R (R (R (R (R (R v9 (R v2 (R (R (R (R v45 (R (R v0 (R (R (R v12 (R (R (R v0 (R (R v27 (R (R v381 (R (R v781 v142 56) v77 63) 64) v570 190) 140) v7 16) 62) (R (R v80 (R (R v314 v112 120) v257 52) 116) v805 92) 76) v81 40) 38) v22 102) v62 108) 62) v68 126) 110) v456 128) v21 28) v62 108) 106) 26) v224 90) v193 11) (R v0 (R (R (R (R v4 (R v3672 (R (R (R (R v12 (R v381 (R (R v114 (R (R v1 (R v58 v3426 128) 120) v315 56) 96) v101 160) 190) 38) v22 102) v77 64) v31 31) 110) 63) v19 30) v3677 111) v115 127) 62) 123) v456 128) v68 126) 122) v193 11) v21 28) v62 108) 106) 26) v224 90) v7 16
      have v806:= R v0 (R (R (R v4 (R (R (R v381 (R v338 v101 160) 190) v77 64) v31 31) 63) v115 127) v19 30) 62
      have v807:= R v1 (R v110 v112 116) 120
      have v808:= R v45 v3755 128
      have v809:= R v114 v82 96
      have v574:= R (R v12 (R v381 v23 126) 38) v22 102
      have v811:= R (R v9 (R v2 (R (R (R (R v377 (R (R (R (R (R v9 (R v2 (R (R (R (R (R v85 (R (R v105 (R (R v45 v456 128) v60 11) 43) v808 123) 122) (R (R (R (R (R v9 (R v2 (R (R (R (R (R (R v0 (R v12 (R (R (R (R v47 (R (R v380 (R (R (R v211 (R (R (R v379 (R v102 v179 128) 111) (R (R v4 (R (R (R v114 (R (R v807 v70 128) v315 56) 96) v77 64) v31 31) 63) v115 127) 123) v24 160) 140) v795 11) v457 92) 76) v223 10) 74) (R (R v0 (R (R (R v12 (R (R (R (R v105 (R v379 (R (R (R v4 (R (R (R v381 (R (R (R v114 (R v27 v3699 76) 96) v570 140) v101 160) 190) v77 64) v31 31) 63) v259 127) v60 11) 111) 43) v806 123) v62 108) v7 16) 38) v22 102) v19 30) 62) v23 126) 122) v81 40) v19 30) 38) 62) v22 102) v23 126) v266 78) v21 28) v62 108) 106) 26) v224 90) v7 16) v572 75) v573 60) 110) v572 75) v21 28) v62 108) 106) 26) v224 90) v573 60) (R (R (R v4 (R (R (R v85 (R v99 (R (R (R v0 (R (R (R (R v105 (R (R (R v222 (R v809 v24 160) 140) v260 76) v193 11) 75) v808 123) v77 64) v19 30) 62) v223 10) v68 126) 74) 122) (R v2 (R (R (R v4 (R (R (R v9 (R (R (R v0 (R (R (R (R v2 (R (R v12 (R (R (R v9 (R (R v149 (R v152 (R v571 v806 122) 123) 75) v62 108) 26) v7 16) v23 126) 38) v22 102) 106) (R (R (R v37 (R (R (R v47 (R (R v380 (R (R (R v807 v179 128) (R (R v315 (R v127 v206 191) 160) v178 55) 56) v457 92) 76) v223 10) 74) v574 122) (R v809 v101 160) 190) 39) v240 47) v187 103) 111) v77 64) v19 30) 62) v23 126) v266 78) 26) v7 16) v31 31) 63) v270 127) v62 108) 106) 110) v31 31) 63) v270 127) v129 43) 44) v7 16) 32) v573 60) v21 28) v62 108) 106) 26) v224 90
      have v73:= R v50 v317 100
      have v385:= R v2 (R (R v73 (R v377 (R v811 (R v2 (R (R (R (R v9 (R (R v4 (R (R (R v105 (R v0 (R v571 v68 122) 126) 75) (R (R (R v2 (R (R (R (R (R (R (R (R v105 (R v152 (R (R (R v37 (R (R (R v80 (R (R (R (R v2 (R (R (R v114 (R v99 (R (R v222 v223 10) v24 140) 74) 160) v179 110) v70 96) 106) v7 16) (R v99 v260 74) 76) v179 110) 128) (R (R (R v1 (R v315 (R v647 v39 184) 160) 56) v112 120) v257 52) 116) (R (R (R v458 v316 91) v275 76) v258 123) 92) 39) v187 103) v193 11) 111) 75) v77 64) v267 43) v3864 31) v21 28) v258 123) v810 60) v62 108) 106) v7 16) v19 30) 62) v267 43) 63) (R v811 (R v2 (R (R (R (R (R v270 (R v379 (R v572 v3872 44) 75) 43) v259 111) v258 123) v810 60) v62 108) 106) 59) 127) 26) v224 90) v258 123) v62 108) 106) 59) 32) 36) v62 108) 106
      have v384:= R v2 (R v50 (R v317 v62 108) 100) 106
      have v71:= R (R v9 v223 26) v378 90
      have v120:= R v3 v30 96
      have v825:= R v57 v30 96
      have v330:= R v11 v28 87
      have v826:= R v330 v426 23
      have v841:= R v380 v71 10
      have v835:= R v120 (R v2 (R (R (R (R v58 (R (R v37 (R (R (R v4 (R (R v0 (R v384 (R (R v5 (R (R (R (R (R (R (R (R v2 (R (R (R v4 (R (R v58 (R (R v37 (R (R (R v5 (R v11 (R (R (R (R v104 v740 148) v63 7) v426 55) v87 19) 23) 20) v31 31) v28 87) 39) v187 103) 111) v69 128) 63) v443 127) v62 108) 106) v385 84) v21 28) (R (R (R v4 (R v825 v77 64) 63) (R (R (R v127 (R (R (R v105 (R v80 (R (R v105 (R v458 v3970 91) 75) v805 76) 92) 75) v267 43) v258 123) 59) v826 55) v206 191) 160) v463 116) 52) v77 64) v31 31) v7 16) v21 28) 20) v385 84) 36) 62) v451 126) 63) v443 127) v240 47) 39) v187 103) 111) v69 128) (R v120 (R v2 (R (R (R v0 (R (R (R v5 (R v384 (R (R (R v4 (R (R (R (R (R (R v57 (R v11 (R v367 v175 148) 23) 160) v28 87) v30 96) v31 31) v7 16) v21 28) 63) v443 127) v249 52) 36) 20) v385 84) v802 64) 62) v451 126) v62 108) 106) 32) 60) v62 108) 106) 32
      have v832:= R v11 v831 87
      have v833:= R v5 (R v1 (R (R v422 (R (R (R v104 (R v832 v87 23) 19) v92 148) v39 160) 184) v253 64) 56) 20
      have v840:= R v3 (R (R v5 (R v1 (R v2 (R v85 (R (R v99 (R (R (R v9 (R (R v0 (R (R (R v42 (R (R (R (R v221 (R v104 (R (R v813 (R (R (R (R (R v160 (R v701 v4337 57) 129) v837 3) v420 51) v838 50) (R v41 (R v75 v3272 55) 54) 53) 25) v839 2) 19) 18) v39 184) v563 154) v175 148) 160) v142 64) v19 30) 62) v71 10) 26) v134 58) v68 126) 74) v162 90) 122) 106) 56) 20) v7 16) 32
      have v153:= R v384 (R (R v5 (R (R v1 (R (R (R v2 (R (R (R (R v3 (R (R v840 (R (R (R v0 (R v12 (R (R (R v41 (R (R v57 (R v832 v150 23) 31) v39 160) 184) v174 54) v142 64) 38) 62) v22 102) v23 126) 110) v7 16) 32) (R (R v2 (R (R v45 (R (R v384 (R (R v5 (R (R v1 (R (R (R v2 (R (R (R (R (R v0 (R v12 (R (R (R v4 v830 127) v833 63) v174 54) 38) 62) v22 102) v23 126) v21 28) v62 108) 106) v55 40) v123 52) 56) v835 120) 20) v385 84) 36) v70 128) 110) v62 108) 106) v70 128) 96) v21 28) v62 108) 106) v55 40) v123 52) 56) v835 120) 20) v385 84) 36
      have v931:= R v4392 (R v160 v4391 129) 138
      have v103:= R (R (R v0 (R v12 v174 38) 62) v22 102) v23 126
      have v467:= R v0 (R v3 (R (R (R v9 (R (R v42 (R v66 v101 190) 160) v19 30) 26) v134 58) v109 90) 32) 62
      have v144:= R v1 v120 120
      have v844:= R v144 v465 32
      have v845:= R v0 (R v844 v387 56) 62
      have v585:= R (R v85 v23 110) v68 122
      have v195:= R v2 (R (R v153 (R v845 v585 126) 48) v117 108) 106
      have v219:= R v1 v30 120
      have v848:= R v105 v193 75
      have v858:= R (R v27 (R v848 v849 43) 11) v33 16
      have v188:= R v50 v586 100
      have v154:= R (R v188 (R (R (R v1 (R v50 v119 100) 120) v466 36) v693 56) 116) v466 36
      have v232:= R v12 v850 102
      have v217:= R v37 v4499 103
      have v869:= R v153 (R (R (R v2 (R (R (R (R (R (R (R (R v458 (R v4 (R (R v85 (R (R (R v217 (R (R v83 v510 47) v1764 64) 39) v155 111) v108 46) 110) v853 122) 63) 123) (R v270 v847 43) 127) v4512 91) v847 43) v468 76) v33 16) v154 40) v117 108) 106) v587 44) (R (R (R v2 (R (R (R (R (R v2 (R (R (R v47 (R (R v34 v468 76) v71 10) 74) v33 16) v117 108) 106) v587 44) (R (R v858 v468 76) v853 123) 122) v21 28) v117 108) 106) v587 44) v194 140) 176) 48
      have v860:= R v105 v589 43
      have v418:= R v83 (R v232 v417 38) 46
      have v861:= R (R v4 v4815 127) v320 63
      have v862:= R (R v34 (R v418 v194 176) 140) v33 16
      have v868:= R v153 (R v2 (R (R (R (R (R v85 (R v99 (R (R (R v0 (R (R (R v2 (R (R v99 v841 74) v162 90) 106) (R (R (R (R v862 (R v73 v227 36) 44) (R (R (R v152 (R v379 (R (R v449 (R v4 (R (R (R (R v301 v593 128) v4802 32) v172 92) v4805 95) 127) 91) v164 63) 75) 43) (R (R (R v4 (R (R (R v149 v164 43) v320 111) v449 75) 63) v116 91) v115 127) 123) v861 111) 47) v4828 94) v731 79) 78) (R (R v0 (R (R (R (R (R v860 (R (R (R v4 (R (R v149 (R (R v188 (R (R v418 (R v0 (R (R (R (R (R v5 (R v1 (R v10 (R (R v41 v296 54) v123 52) 22) 56) 20) v54 86) v30 120) v82 84) v210 184) 62) 176) v227 44) 36) v320 47) 111) v589 43) 63) v470 116) v115 127) 123) v260 75) v33 16) v154 40) v117 108) 62) v68 126) 76) 62) v71 10) v68 126) 74) 122) v21 28) v195 64) v154 40) v117 108) 106) 48
      have v870:= R v153 (R v384 v227 36) 48
      have v863:= R v841 v4861 78
      have v867:= R v217 v230 39
      have v827:= R (R (R v5 (R v10 (R v332 v107 18) 22) 20) v54 86) v82 84
      have v594:= R (R v149 v589 43) v260 75
      have v322:= R (R v2 (R v153 (R v868 (R (R (R (R (R (R (R (R v153 (R v2 (R (R (R v47 (R (R (R v868 (R (R (R (R (R v0 (R (R v9 (R (R (R (R v80 (R (R (R (R (R v73 (R v5 (R v1 (R v10 (R v11 (R (R (R (R (R v41 (R v2375 v92 148) 184) v87 19) v107 18) v296 54) v463 52) 23) 22) 56) 20) 36) v78 87) v54 86) v30 120) v82 84) 116) (R (R v0 (R (R (R (R v4 (R (R (R (R v73 (R v5 (R v1 (R v10 (R (R v833 v296 54) v123 52) 22) 56) 20) 36) v54 86) v30 120) v82 84) 63) v115 127) v154 40) v117 108) 62) v68 126) 123) v154 40) v117 108) 26) v109 90) 62) v68 126) v70 128) (R (R (R (R (R (R v858 (R (R v83 (R (R v458 v867 43) v155 111) 47) v194 176) 140) v5003 123) v471 76) v172 91) v33 16) v154 40) 92) v108 46) 110) v869 60) v195 64) 122) v870 44) v117 108) 106) 48) v21 28) (R (R (R (R v4 (R (R (R (R (R v34 (R (R v83 (R v217 v510 39) 47) v194 176) 140) v594 76) v33 16) v154 40) v155 111) 63) (R v2 (R (R (R (R v102 (R v5043 (R v2 (R (R (R (R v47 v863 74) v864 122) v471 76) v404 90) 106) 116) 92) v593 128) v115 123) v117 108) 106) 127) v71 10) v5054 122) 74) v21 28) v195 64) v117 108) v869 60) v108 46) 110) 48) 106) v870 44
      have v798:= R (R v217 v320 111) v510 39
      have v767:= R v83 v798 47
      have v882:= R (R v767 v33 16) v154 40
      have v575:= R v221 v107 18
      have v966:= R v11 v78 87
      have v878:= R v42 v19 30
      have v599:= R (R v3 (R (R (R v9 (R v0 v878 62) 26) v68 126) v109 90) 32) v321 160
      have v879:= R (R (R (R (R v222 v848 11) v849 43) (R v860 v260 75) 76) v71 10) v33 16
      have v765:= R (R v42 v24 160) v19 30
      have v474:= R (R v3 (R v153 (R v2 (R (R (R (R (R (R (R (R v85 (R (R v99 (R (R v9 (R v879 (R v0 v765 62) 140) 26) v68 126) 74) v162 90) 122) (R (R (R (R v152 (R (R v83 v867 47) v106 44) 43) v155 111) v108 46) v33 16) 110) (R (R v153 (R v2 (R (R (R (R (R (R (R v47 v599 122) v879 74) v194 140) v21 28) v33 16) v195 64) v117 108) 106) 48) v322 96) 176) v21 28) v33 16) v195 64) v154 40) v117 108) 106) 48) 32) v322 96
      have v100:= R v153 (R (R (R v2 (R (R (R (R v474 (R (R v4 (R (R v99 (R v47 (R (R (R (R v188 (R v882 v227 44) 36) v599 176) v470 116) v108 46) 122) 110) (R (R v3 (R v474 (R (R v4 (R (R v153 (R (R (R (R (R v2 (R (R (R v3 (R v474 (R (R v4 (R (R v153 (R (R (R (R (R (R v2 (R (R (R v3 (R v474 (R (R v4 (R (R v153 (R (R (R (R (R (R v85 (R (R (R (R v9 (R v0 (R (R v114 (R (R v188 (R (R v34 (R v594 (R v418 v320 47) 111) 76) v227 44) 36) v24 140) 160) v19 30) 62) 26) v470 116) v68 126) v162 90) 122) v21 28) v33 16) v195 64) v154 40) v117 108) 48) v31 31) 63) v115 127) 123) 32) v322 96) v71 10) 106) (R (R (R (R v882 (R (R v149 (R (R v222 (R v57 v24 160) 140) v193 11) 75) v106 43) 44) v594 76) v155 111) v108 46) 110) v21 28) v33 16) v195 64) v117 108) 48) v31 31) 63) v115 127) 123) 32) v322 96) v71 10) 106) (R v57 v321 160) 176) v21 28) v33 16) v195 64) 48) v31 31) 63) v115 127) 123) 32) v322 96) 74) 63) v115 127) 123) v322 96) v195 64) v117 108) 106) v21 28) v33 16) 48
      have v271:= R v10 v44 86
      have v394:= R v3 (R v57 v150 31) 32
      have v390:= R v5 v35 84
      have v177:= R v37 v371 103
      have v748:= R v190 v609 786
      have v854:= R v12 (R v290 v595 118) 102
      have v545:= R v12 v908 102
      have v469:= R v50 (R (R v586 v608 108) v939 116) 100
      have v226:= R v2 (R v50 (R v317 v6372 108) 100) 106
      have v954:= R v2 (R (R (R v9 (R v85 (R (R v3 v456 32) v70 96) 122) 26) v162 90) v76 108) 106
      have v482:= R v2 (R (R (R v13 (R v226 (R (R (R v45 v954 128) v60 11) v129 44) 36) 43) v100 107) v76 108) 106
      have v957:= R (R (R v5 (R v1 v123 56) 20) v30 120) v82 84
      have v626:= R v2 (R (R (R v58 (R v482 (R v226 (R (R (R (R v12 (R (R v5 (R (R v0 (R (R (R v1 (R v11 (R (R (R v104 (R (R (R v165 (R v4 (R (R v37 v244 103) v236 39) 127) 55) v623 63) v92 184) 148) v87 19) v103 54) 23) 56) v78 87) v30 120) 62) v23 126) 20) v81 40) 38) v22 102) v82 84) (R v226 v957 36) 52) 36) 110) 111) v70 128) v76 108) 106
      have v372:= R v252 (R v57 v901 64) 30
      have v965:= R (R v3 (R v226 (R v2 (R v482 (R (R v12 (R (R (R v0 (R (R v13 (R (R (R (R v3 (R (R v2 (R (R v0 (R (R (R v9 (R (R v47 (R (R v211 (R v372 v24 160) 140) v71 10) 74) v109 122) 90) (R v5 (R v3 (R (R v2 (R (R v0 (R (R v252 (R (R (R v211 (R v221 (R (R (R v47 (R v10 (R v314 v44 120) 86) 122) v107 22) v71 74) 18) 10) v175 148) v24 140) 160) v19 30) 62) v23 126) 106) v7 16) 32) 20) 26) v76 108) 62) v23 126) 106) v7 16) 32) (R (R v11 (R (R v1 (R (R (R v41 (R v831 v39 160) 184) v142 64) v103 54) 56) v28 120) 87) v150 23) 31) v60 11) v129 44) 43) v100 107) 62) v23 126) v81 40) 38) v22 102) 110) 106) 36) 32) v626 96
      have v953:= R v1 v69 120
      have v88:= R (R v2 (R (R v226 (R (R v5 (R v965 (R (R (R v58 v953 128) v123 56) (R (R v3 (R (R v226 (R v2 (R v482 (R (R v12 (R (R (R v0 (R (R (R v13 (R (R (R (R v5 (R v965 (R (R (R (R v1 (R v447 (R v479 (R (R (R (R v10 (R v11 (R (R (R (R (R (R (R v252 (R (R (R (R v196 (R (R v211 (R v312 (R (R (R v37 (R (R (R (R (R v398 (R v612 (R v932 (R v931 (R v930 (R (R v929 (R v928 (R v927 (R (R v925 (R (R v923 (R (R v921 (R (R v611 (R (R v610 (R (R v917 (R (R v915 (R (R v601 (R (R v600 v748 776) v913 796) 766) v914 806) 756) v916 816) 746) v918 826) 735) v919 836) 724) v920 846) 714) v922 856) 704) v924 866) 693) v926 876) 683) 301) 672) v6279 45) 661) 14) 258) 259) 271) v302 79) v107 26) v790 2) v71 74) 103) v528 3) v889 15) 18) 10) (R v196 v63 7) 39) 7) v175 148) v24 140) v885 136) 160) v173 887) v87 19) v150 31) v53 30) v43 6) v618 897) 23) 22) v944 908) v28 87) v44 86) 306) 307) 120) v432 50) v433 51) v123 56) 52) 20) (R v912 (R (R v561 (R v446 (R (R v559 v910 57) v560 313) 53) 939) v911 309) 929) 919) v60 11) v129 44) 43) v100 107) v450 109) 62) v23 126) v81 40) 38) v22 102) 110) 106) 36) v7 16) 32) v626 96) 111) 52) 20) (R (R v3 (R (R v2 (R v482 (R (R v0 (R (R (R (R v13 (R v226 (R (R (R (R (R v1 (R v11 (R (R (R (R v57 (R (R (R v47 (R v211 v71 10) 74) v24 140) v467 122) 160) v150 31) v142 64) v103 54) 23) 56) v167 87) v35 120) v60 11) v129 44) 36) 43) v100 107) v76 108) v135 46) 62) v23 126) 110) 106) v7 16) 32) v626 96) 84) 36) v76 108) 106) v21 28
      have v855:= R (R v603 v448 76) v71 10
      have v627:= R v37 (R v475 (R (R (R v1 (R (R v113 v387 64) v26 54) 56) v607 120) v938 55) 119) 103
      have v136:= R v37 (R v217 (R v371 v7571 119) 111) 103
      have v132:= R (R v154 (R v50 v608 100) 108) v466 36
      have v56:= R v50 v789 100
      have v72:= R (R v1 (R (R v5 (R (R v56 v553 116) v957 36) 20) v82 84) 56) v30 120
      have v98:= R v2 (R (R (R v47 v448 74) v213 108) v109 122) 106
      have v318:= R v37 (R v177 v6568 119) 103
      have v670:= R (R v104 (R v966 v87 23) 19) v310 148
      have v967:= R (R (R v5 (R v88 (R (R (R v13 (R (R (R (R (R v27 v670 140) v98 76) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 20) v72 52) v82 84
      have v735:= R v11 v318 87
      have v74:= R v37 (R v371 v607 119) 103
      have v974:= R v2 (R v88 (R (R (R (R v13 (R (R (R (R (R v27 (R (R (R (R v3 (R (R v1 (R (R v57 (R (R (R v11 (R v4 (R (R v37 (R v968 v7664 119) 103) (R (R v83 (R (R v162 v108 110) v76 108) 46) v230 47) 39) 127) 87) v31 63) v394 23) 31) v349 64) 56) (R (R v3 (R v88 (R (R (R v13 (R (R (R (R (R v27 (R (R (R v2 (R (R (R v162 (R (R (R v0 (R (R (R v83 (R v11 (R v318 v230 39) 87) 47) v394 23) v465 64) 62) v23 126) v108 46) 110) (R v2 v76 106) 108) v132 40) 106) v24 160) v194 176) 140) v98 76) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 32) v967 96) 120) 32) v967 96) v194 176) v24 160) 140) v98 76) v60 11) v33 16) v106 44) 43) v100 107) v21 28) v132 40) 48) 106
      have v971:= R v88 v468 48
      have v628:= R v317 v7706 36
      have v392:= R v3 v72 96
      have v128:= R v50 (R v184 v84 35) 36
      have v583:= R v298 v119 116
      have v214:= R (R v188 v553 116) v123 36
      have v980:= R (R v525 v84 35) v230 47
      have v176:= R v2 v585 106
      have v454:= R v298 v939 116
      have v976:= R v845 v176 126
      have v483:= R (R v88 (R (R v5 (R (R v2 (R (R (R v88 (R (R (R v13 (R (R (R (R v50 (R (R v11 (R (R (R v50 (R v5 (R v2 (R v88 (R (R (R (R v13 (R (R (R v104 (R (R (R (R (R (R (R (R v211 v523 28) v60 11) v33 16) (R v184 (R (R (R v47 (R v99 (R (R (R (R v0 (R v83 (R (R v4 v164 63) v627 127) 47) 62) v155 111) v108 46) v68 126) 110) 122) v84 39) v71 74) 35) 10) v92 184) v148 164) v970 176) v310 140) 148) v33 16) v106 44) 43) v100 107) v21 28) v132 40) 48) 106) 20) 36) (R (R (R v1 (R (R v80 (R (R v392 (R (R (R v394 (R v353 v6677 155) 160) v150 31) v630 96) 32) v631 59) 123) v69 128) 120) v463 116) v123 56) 52) v87 19) 23) (R (R v88 (R v2 (R (R (R v50 (R v5 (R (R (R (R (R v1 (R (R (R (R v3 v78 96) (R (R v840 (R (R (R (R (R v110 v467 122) v103 54) v23 126) v7716 128) v108 46) 110) v630 96) 32) v415 116) v123 52) 56) v33 16) v21 28) v132 40) v971 60) 20) 36) v628 100) v213 108) 106) 48) v28 120) 87) 36) v628 100) v7807 91) v60 11) 43) v100 107) v33 16) 48) v21 28) v213 108) 106) v971 60) 20) (R (R v9 (R (R (R v13 (R (R (R v377 (R v2 (R (R (R v0 (R (R (R (R v42 (R (R (R v211 (R (R v47 (R v99 v574 110) 122) v71 74) 10) v101 190) v24 140) 160) v19 30) v630 96) v33 16) 62) v176 126) v213 108) 106) 32) v60 11) v106 44) 43) v100 107) v21 28) 26) v974 90) 84) 48) (R v2 (R (R v88 v976 48) v213 108) 106) 64
      have v291:= R v232 v174 38
      have v982:= R v2 (R (R v5 (R v1 (R v88 (R (R (R v13 (R (R (R (R v27 (R (R v2 (R (R (R v41 (R (R (R v0 v291 62) v103 110) v176 126) 54) v214 52) v132 40) 106) v97 184) 140) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 56) 20) v76 108) 106
      have v634:= R v2 (R (R (R v982 (R v88 (R (R (R v13 (R (R (R (R v27 (R v2 (R v5 (R (R (R v13 (R (R (R v5 (R (R (R (R (R v11 (R v318 (R v128 v583 100) 39) 87) v367 23) v132 40) v310 148) v156 164) 20) (R (R v188 (R (R v80 (R (R (R (R v11 (R v394 v30 96) 23) v318 87) v980 39) v631 59) 123) v249 60) 36) v231 116) 52) v69 128) 43) v24 160) v981 171) 20) 106) 140) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 120) v483 76) v76 108) 106
      have v787:= R (R (R v85 v76 108) v23 110) v68 122
      have v287:= R v2 (R v47 (R v85 v863 110) 74) 106
      have v635:= R v2 (R v88 (R (R (R v13 (R (R (R (R (R (R v27 (R (R (R v634 (R (R v2 (R (R v2 (R (R v0 v585 126) (R v1 (R v2 (R v634 (R v469 (R v88 (R (R (R v13 (R (R (R (R (R v27 (R (R (R (R v1 (R (R v41 v26 54) v97 184) 56) (R (R (R (R v37 (R (R (R v11 (R v113 (R (R (R v4 v968 127) v689 119) v623 63) 55) 23) v167 87) v26 54) 103) (R v2 (R v634 (R v469 (R v88 (R (R (R v13 (R (R (R (R (R v27 (R (R (R (R (R v980 (R v83 (R (R (R v80 v954 128) v108 110) v631 123) 46) 59) v230 47) v132 40) v981 171) v194 176) 140) v483 76) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 36) 84) 106) 39) v257 116) v265 60) 52) v132 40) v97 184) 140) v483 76) v21 28) v106 44) v60 11) 43) v100 107) v33 16) 48) 36) 84) 106) 56) 62) 106) v76 108) 106) v35 120) 84) (R (R (R v0 (R (R v287 v76 108) v68 122) 126) v844 62) (R v9 (R v2 (R (R (R v3 (R v0 (R (R v287 (R (R v50 v827 36) v608 100) 108) v68 122) 126) 96) v387 62) v349 32) 106) 26) 56) 64) v310 148) 140) v483 76) v974 90) v60 11) v33 16) v106 44) 43) v100 107) v21 28) 48) 106
      have v32:= R (R v2 (R (R v0 v787 126) (R v2 (R (R (R v635 (R v88 (R v2 (R (R v635 (R (R (R v13 (R v88 (R (R (R (R v27 (R v982 (R (R (R (R v3 (R v9 v878 26) 32) v373 90) v386 96) v24 160) 84) 140) v60 11) v33 16) v106 44) 48) 43) v100 107) v21 28) 92) (R (R v1 (R v2 (R (R (R (R (R (R v5 (R v3 (R v47 (R v99 (R v9 (R v314 v214 52) 26) 110) 122) 32) 20) v157 90) v457 74) v471 96) v275 84) v132 40) 106) 56) v213 108) 76) 106) 48) 92) (R v88 (R (R (R v13 (R (R (R (R (R v27 (R (R (R (R v11 v394 23) v28 87) v30 96) v24 160) 140) (R v635 (R v2 (R v88 (R (R (R (R v13 (R (R (R (R (R (R v3 (R v47 (R v99 (R v9 (R (R (R v42 (R (R (R v83 (R (R v4 (R (R v627 v637 111) v230 39) 127) v164 63) 47) v39 184) v599 176) 160) v108 46) v19 30) 26) 110) 122) 32) v157 90) v457 74) v471 96) v33 16) v106 44) 43) v100 107) v21 28) v132 40) 48) 106) 92) 76) v60 11) v33 16) v106 44) 43) v100 107) v21 28) 48) 120) v76 108) 106) 62) 106) (R v88 (R v2 (R v976 v76 108) 106) 48) 64
      have v636:= R (R (R v4 (R v37 (R v475 v607 119) 103) 127) v230 39) v164 63
      have v263:= R v636 v637 111
      have v17:= R v73 v55 36
      have v646:= R v177 v494 119
      have v204:= R (R v188 v265 36) v648 116
      have v202:= R v13 v270 107
      have v405:= R (R (R v37 v3454 103) v494 119) v178 39
      have v652:= R v5 (R v1255 (R (R (R v11 (R v6337 v6338 19) 23) v167 87) v1254 91) 83) 84
      have v280:= R v10 v54 86
      have v382:= R v280 v674 22
      have v818:= R v1 (R v0 (R (R (R (R (R v66 (R (R v418 v2043 47) v2045 16) 46) v210 176) v36 190) v693 40) v291 54) 62) 56
      have v16:= R v646 v178 39
      have v822:= R v525 (R v2472 (R (R v2469 (R v375 v5668 177) 169) v325 51) 41) 35
      have v529:= R v1 (R v422 v214 52) 56
      have v663:= R v5 v167 84
      have v604:= R (R v735 v251 23) v178 39
      have v484:= R v0 (R v271 v579 22) 62
      have v581:= R v291 v103 110
      have v639:= R (R (R (R v83 v636 47) v155 111) v108 46) v366 44
      have v874:= R (R v11 v2786 23) v2788 87
      have v455:= R v13 v152 107
      have v565:= R v0 (R (R v1 (R (R (R (R v41 (R v102 (R (R v66 v452 58) v36 190) 60) 184) v314 122) v135 46) v103 54) 56) v19 30) 62
      have v800:= R (R (R v676 v169 16) v763 78) v3470 6
      have v235:= R v58 v799 111
      have v803:= R (R (R (R v0 (R (R v2 (R (R v12 (R v1 (R (R (R (R v41 (R v47 (R (R (R (R (R (R v315 (R v184 (R (R (R (R v0 (R v66 (R v95 (R v183 v718 50) 61) 58) 62) v325 51) v344 15) v800 14) 35) 31) v71 10) v48 164) v504 142) v36 190) v39 160) 74) 184) v314 122) v135 46) v103 54) 56) 38) v22 102) 106) v19 30) 62) v7 16) v133 28) v129 44
      have v578:= R v1 (R (R v9 (R (R v2 (R (R v0 (R (R (R v2 (R v1 (R (R v73 (R (R (R v9 (R (R v8 (R (R (R (R v1 (R v565 (R (R v80 v204 60) v453 116) 52) 56) (R (R (R v4 (R v13 (R (R (R (R v5 (R (R v803 (R (R (R v11 (R (R (R (R v57 (R v113 v39 184) 160) v251 55) v59 31) v40 64) 23) v167 87) v72 96) 52) v454 100) 84) (R (R (R v0 (R (R v2 (R v1 (R (R v73 (R (R v529 (R (R (R v803 (R v42 v567 96) 100) v39 160) v214 52) 184) v17 40) 36) v103 54) 56) 106) v19 30) 62) v7 16) v133 28) 20) v133 28) v7 16) 43) 63) v116 107) v91 127) 123) v17 40) v118 92) 91) v32 27) 26) v98 90) v176 126) 36) v103 54) 56) 106) (R (R (R v4 (R (R v1 (R (R (R v113 v405 55) v179 111) v103 54) 56) (R (R (R v42 v133 28) v7 16) v39 160) 184) 63) v245 127) v70 96) 128) v19 30) 62) v176 126) 106) v17 40) 26) v98 90) 56
      have v987:= R v13 (R v455 v116 123) 107
      have v669:= R (R v11 v167 87) v59 23
      have v459:= R (R v0 v176 126) v142 62
      have v816:= R v4 (R v45 v245 128) 127
      have v812:= R v105 v3904 75
      have v49:= R v13 (R v812 v116 123) 107
      have v814:= R v205 (R v42 (R (R (R v11 v663 87) v225 20) v59 23) 28) 31
      have v675:= R (R v183 v169 14) v180 15
      have v460:= R v113 v16 55
      have v220:= R (R v80 v91 123) v245 128
      have v817:= R (R v4 v16 63) v220 127
      have v819:= R v1 (R v0 (R (R (R v41 (R v113 (R (R v817 v204 60) v453 116) 55) 52) v818 184) v291 54) 62) 56
      have v261:= R v226 (R v1 (R (R (R v2 (R v85 (R (R v0 (R (R v9 (R (R (R (R v8 (R v49 (R (R (R (R v1 (R (R (R v2 (R v85 (R (R v0 (R (R (R v9 (R (R (R v816 (R v45 (R (R (R v1 (R (R (R v8 (R v49 (R (R (R v2 (R v85 (R (R (R (R v9 (R v0 (R (R v99 (R (R v816 (R v45 (R (R (R (R (R (R (R v1 (R v75 (R v1 (R v646 v647 39) 56) 55) 56) (R (R (R (R (R (R v66 (R v577 (R (R (R (R v814 (R (R (R (R (R v444 (R v3947 v3948 174) 141) v169 14) (R v9 (R (R v1 (R (R v444 (R (R (R v37 (R v3933 (R (R (R v212 (R (R v813 (R (R v5 (R (R v371 (R v554 v494 55) 119) v167 87) 84) v225 20) 28) (R v8 (R v3919 v3920 89) 91) 25) 93) v302 79) v437 109) 111) 103) (R (R (R (R (R v3913 (R (R v3910 v298 100) v3912 34) 37) v576 47) v84 35) v178 55) v17 40) 39) v3940 153) 141) v3943 14) 56) v19 30) 26) 38) v180 15) v356 7) 16) v369 57) v181 29) v3959 45) 61) 46) v48 164) v3964 154) v705 167) v36 190) v39 160) 184) v815 10) v291 54) v245 127) v3982 116) v70 96) 128) 63) v3979 78) 74) v19 30) 62) 26) v98 90) v134 58) v68 126) 122) 106) v578 110) v459 64) 43) 91) v32 27) v17 40) 56) (R (R (R v460 (R v0 (R (R (R (R v814 (R v577 v675 61) 16) v36 190) v39 160) v19 30) 62) 184) v336 51) v408 50) 52) v70 96) 128) 63) v17 40) v134 58) 26) v98 90) v291 54) 62) v68 126) 122) 106) v578 110) v459 64) 56) (R v819 v366 44) 48) v17 40) v118 92) 43) 91) v32 27) v134 58) v19 30) 26) v98 90) 62) v68 126) 122) 106) v578 110) v459 64) 56) 36
      have v824:= R (R v3 (R (R (R v3 (R v45 v70 128) 96) v261 32) (R (R v2 (R (R v12 (R (R v3 (R (R v9 (R v0 (R (R v1 (R (R (R v41 (R (R (R (R v5 (R v10 (R v820 v43 6) 22) 20) v54 86) v82 84) v580 150) 184) v17 40) v581 54) 56) v382 30) 62) 26) v98 90) 96) v261 32) 38) v22 102) 106) v72 52) 110) 96) v261 32
      have v829:= R v102 v91 123
      have v388:= R v1 (R (R (R v73 (R (R (R v3 (R (R (R v8 (R v49 (R v824 (R (R v0 (R (R v3 (R (R v9 (R (R v1 (R (R v2 (R (R (R v85 (R v819 v134 58) 122) (R (R v3 (R (R v9 (R (R v8 (R (R v0 (R (R (R v2 (R v1 (R (R v824 (R v49 (R (R (R (R (R v41 (R v12 (R (R v0 (R (R v8 (R v2 (R (R (R (R (R (R v66 (R v95 (R (R (R (R (R v102 (R (R (R (R v4 (R (R (R (R (R (R v83 (R v822 (R (R (R (R (R (R v785 (R v201 (R (R v250 v562 2) v522 45) 34) 37) v352 6) v445 40) (R v183 (R (R v4095 v821 35) v551 19) 51) 3) v4100 14) v4102 15) 11) 16) v255 45) v158 53) v181 29) v405 55) v164 47) 63) v116 107) v91 127) v383 59) 123) v718 50) v4117 57) v452 60) v134 122) 61) 58) v4123 179) v823 171) v210 176) v161 166) v36 190) 106) 91) v32 27) 62) v366 44) 38) 184) v155 111) v22 102) v135 46) v17 40) 43) 48) v581 54) 56) 106) v382 30) v70 128) 62) v118 92) 91) v32 27) 26) v98 90) 96) v261 32) 110) v382 30) 106) v17 40) 56) v118 92) 26) v98 90) 96) v261 32) 62) v366 44) 48) 43) 91) v32 27) v72 52) 96) v261 32) v176 126) 36) (R v73 (R v3 (R (R (R v9 (R v2 (R (R v0 (R (R (R (R (R v2 (R v45 v409 108) 106) (R (R (R (R v12 (R v5 (R v10 (R (R (R (R v262 (R v827 v464 148) 150) v828 28) v43 6) v107 18) 22) 20) 38) v54 86) v82 84) v22 102) 110) v382 30) v755 54) v387 48) 62) v176 126) 106) 26) v98 90) v582 128) 96) 36) 64) v261 32) 56
      have v592:= R v1 (R v41 (R v280 v296 22) 54) 56
      have v857:= R v1 (R v2 (R (R v12 (R (R (R v0 (R (R v9 (R v287 v314 122) 26) v388 76) 62) v23 126) v137 40) 38) v22 102) 106) 56
      have v836:= R (R v105 v979 75) v116 123
      have v358:= R v11 (R v5 (R v4696 v4697 19) 20) 23
      have v25:= R v2 (R (R v1 (R (R v1 (R (R v2 (R v232 (R (R (R v9 (R v85 (R (R v8 (R (R (R v0 (R (R (R v3 (R (R (R (R v73 (R v592 (R v45 (R v818 v227 44) 48) 184) 36) v72 52) v382 30) v70 128) 96) (R v0 (R v1 (R (R (R (R (R (R v41 (R v113 (R (R (R v5 (R (R v817 v257 116) v316 92) 84) v204 60) v214 20) 55) 52) (R (R (R v42 (R v66 (R (R v45 v417 48) v70 128) 46) 96) v36 190) v39 160) 184) v133 28) v19 30) v7 16) v137 40) 56) 62) 32) v581 54) 62) v134 58) v176 126) 91) v32 27) 122) 26) v162 90) v137 40) 38) 106) (R v1 (R v2 (R (R v12 (R (R (R v0 (R (R (R (R (R (R v8 (R (R v3 (R (R (R (R v301 (R (R v73 (R (R (R (R v592 (R v5 (R v10 (R (R (R (R (R (R (R v591 (R v262 (R v66 (R v95 (R v785 (R (R (R (R (R (R (R v9 (R v47 (R (R (R (R v212 v783 78) v784 93) (R (R v508 (R v4711 (R (R (R (R (R (R v4 (R v13 (R v58 (R (R v822 v164 47) v106 44) 48) 43) 63) v4704 111) v4707 11) v116 107) v91 127) v383 59) 75) 123) v358 83) 79) v4718 89) 74) 90) v522 45) v852 57) v134 122) v859 50) v107 26) v4727 53) 37) 61) 58) 18) 21) v43 6) v590 30) v823 171) v580 150) v161 166) v36 190) 22) 20) 184) v78 87) v54 86) v82 84) 36) v72 52) 94) v172 92) v546 95) v70 128) 96) (R v1 (R v2 (R (R v12 (R (R (R (R (R v8 (R (R (R (R v1 (R v2 (R (R v12 (R (R (R (R v8 (R v41 (R (R v857 (R (R v47 (R (R (R (R v5 (R (R v34 (R v222 (R (R v13 v836 107) v8492 43) 11) 44) v52 28) 20) v469 84) (R v2 (R (R v857 (R (R v47 (R (R v1 (R (R v12 (R (R (R v41 (R (R (R (R (R (R v0 (R (R (R v855 (R v34 (R (R (R (R v5 (R (R v143 (R v184 (R (R (R (R v160 (R (R (R v66 (R v95 (R v4497 v852 57) 61) 58) v664 30) v4520 186) 129) v821 3) v986 50) v562 2) 35) 34) v454 100) 84) v133 26) v389 60) v52 20) 28) 11) (R (R (R v1 (R v2 (R (R (R (R (R v8 (R (R (R v13 (R (R v152 (R (R (R (R v1 (R (R v12 (R (R (R (R v102 (R v9 v109 90) 122) v565 26) v23 126) v137 40) 38) v22 102) 56) (R (R (R v287 v467 122) v207 90) v511 28) 92) (R v1 (R v2 (R (R v12 (R (R (R (R v8 (R (R (R v9 v565 26) v846 90) v172 92) 91) v32 27) v23 126) v137 40) 38) v22 102) 106) 56) 96) v179 128) 111) v116 123) 107) v313 60) v129 43) 91) v32 27) v135 46) v103 54) v23 126) 106) 56) v7 16) v388 76) 44) v135 46) 62) v23 126) v7 16) v36 190) v97 140) v48 164) 184) v103 54) v137 40) 38) v22 102) 56) v71 10) 74) v109 122) 90) v388 76) 106) 36) v71 10) 74) v109 122) 90) v97 140) 184) 91) v32 27) v103 54) v137 40) 38) v22 102) 106) 56) v7 16) v388 76) (R (R (R v5 (R (R (R (R v4 (R v460 (R v2 (R (R v5 (R v469 (R (R v8 (R (R (R (R (R v13 (R (R v152 (R v80 v179 128) 111) v116 123) 107) (R (R (R v4 (R (R (R (R (R v0 (R (R v12 (R (R (R (R (R (R (R (R v2 (R v9 (R v287 v574 122) 26) 106) (R (R v47 (R (R (R v110 v204 60) v453 116) (R v498 (R (R v855 (R (R (R v34 (R (R (R (R v0 (R (R v95 v183 61) v800 14) 62) (R (R (R v354 v183 61) v410 31) v285 14) 30) v405 55) v973 15) 28) v383 59) v179 111) 11) v71 10) 123) 128) 74) v109 122) 90) v504 142) v97 140) v125 191) v36 190) v135 46) v103 54) 38) v22 102) 62) v23 126) v7 16) v408 50) v336 51) 63) v220 127) v129 44) 43) v257 116) v316 92) v204 60) 91) v32 27) 36) 84) v214 20) 106) 184) 63) v220 127) v257 116) v316 92) 84) v204 60) v214 20) 52) 91) v32 27) v388 76) v103 54) v137 40) 38) v22 102) 106) 56) 32) 91) v32 27) v135 46) v266 78) v450 109) v103 54) 62) v23 126) v137 40) 38) v22 102) 106) 56) 110) 56) (R (R v8 (R v2 (R (R v3 (R (R (R (R (R v0 (R (R (R v4 (R (R (R (R (R (R (R v301 (R v45 (R v10 (R (R (R (R v508 (R v5076 v5077 93) 89) v590 30) v5088 78) v358 83) 22) 110) 94) v78 87) v54 86) v82 84) v846 90) v5091 95) v91 123) 127) v253 63) v782 60) 62) v176 126) (R (R v8 (R v2 (R (R (R (R v0 (R v4 (R v829 v68 122) 127) 126) v306 63) v387 62) v4276 60) 106) 91) v32 27) 48) v172 92) v582 128) 96) v459 32) 106) 91) v32 27) 64) 56) v76 108) 106
      have v228:= R v25 v30 120
      have v89:= R v50 (R v586 v119 116) 100
      have v644:= R v25 v120 120
      have v895:= R v271 v575 22
      have v615:= R (R v4 (R (R v735 v128 39) v59 23) 63) v91 127
      have v273:= R v5 v221 20
      have v495:= R (R v289 v91 123) v192 128
      have v969:= R v25 v35 120
      have v975:= R v25 (R v2 (R (R v9 (R (R v0 (R (R (R (R (R v5 (R (R v42 (R v895 v175 148) 160) v228 96) 20) v969 84) v7 16) v133 28) v19 30) 62) v451 126) 26) v98 90) 106) 120
      have v399:= R (R v9 (R (R v8 (R v49 (R v25 (R v89 (R v2 (R (R (R (R v975 (R (R (R (R v83 (R (R (R v25 (R v2 (R v975 (R (R (R (R (R v8 (R v49 (R v89 (R (R (R v83 (R (R (R (R (R v9 (R (R v5 (R (R (R (R v25 (R (R v8 (R v2 (R v42 (R v57 (R (R v0 (R (R (R (R v102 v615 123) (R (R v110 v376 128) v119 116) 100) v376 128) v68 122) 126) v19 62) 31) 30) 106) 91) v32 27) 120) v280 96) v575 22) v225 28) 20) v969 84) 26) v98 90) v321 160) v970 148) v629 164) 176) v263 47) v129 44) 36) 43) 91) v32 27) v108 46) v7 16) v132 40) 48) 106) 120) (R (R v271 (R v42 v248 30) 22) v7929 96) 60) v321 160) 176) v263 47) v108 46) v132 40) 48) v133 28) v129 44) v7 16) 106) 36) 120) 43) 91) v32 27) 26) v98 90
      have v632:= R v25 (R v89 (R (R v0 (R (R (R (R v2 (R v42 (R (R (R v34 (R (R v47 (R v484 v134 58) 122) v71 74) 10) v101 190) v24 140) 160) 106) v7 16) v133 28) v19 30) 62) v129 44) 36) 120
      have v633:= R v25 (R v89 (R v2 (R (R v12 (R (R (R (R (R v8 (R (R v9 (R (R v47 (R v110 (R v102 (R (R (R (R v5 (R v13 (R (R (R v34 (R (R (R v825 (R v25 (R (R v8 (R v110 (R v102 (R v615 v119 100) 123) 116) 91) v32 27) 120) 31) v156 164) v24 160) 140) v129 44) v52 28) 43) 20) v116 107) v112 84) v378 10) 123) 116) 74) v109 122) 90) (R v2 (R (R v12 (R (R (R (R (R v2 (R (R v0 (R (R v25 (R (R v12 (R (R (R (R v8 (R v13 (R (R v102 (R (R v467 (R v271 v286 22) 54) v228 96) 122) v116 123) 107) 91) v32 27) v7 16) v135 46) 38) v22 102) 120) v133 28) 62) v23 126) 106) (R v632 v228 96) 43) v399 76) v135 46) v23 126) 38) v22 102) 106) 26) 91) v32 27) v7 16) v399 76) v81 40) 38) v22 102) 106) 36) 120
      have v640:= R v5 v52 20
      have v638:= R v644 (R v25 (R (R (R (R (R (R v25 (R v89 (R (R v8 (R v2 (R (R (R (R (R v12 (R v0 (R (R v633 (R (R (R (R v9 (R (R v47 (R (R v34 (R (R (R (R (R (R (R (R v10 (R (R v13 (R (R v152 (R v983 (R (R (R v212 (R v5 (R (R (R v221 (R v985 v337 82) 18) v342 89) v8179 94) 20) 93) v112 84) v335 79) 116) 111) v116 123) 107) (R (R v10 (R v2 (R v9 (R (R v25 (R (R v8 (R v42 (R v57 (R (R (R v273 (R (R v985 (R (R v212 (R v58 (R (R (R (R v37 (R v4 (R (R v566 (R (R v984 v699 61) v826 55) 58) v345 59) 63) 39) v490 127) v302 103) (R (R v4 v269 127) v235 63) 47) 111) 79) v342 93) 89) v337 82) 18) (R v25 (R (R v8 (R (R (R v983 v615 123) v454 100) v112 116) 91) v32 27) 120) 84) v413 94) 31) 30) 91) v32 27) 120) v109 122) 90) 106) 86) v311 22) 43) 86) v311 22) v228 96) v978 188) v156 164) v310 148) v756 191) v24 160) 140) v378 10) 74) v109 122) 90) (R (R v633 (R (R v25 (R v89 (R (R v2 (R (R v0 (R (R v12 (R (R (R (R v8 (R (R (R (R (R v13 (R (R (R v4 (R v105 (R (R v27 (R (R (R (R v114 (R v977 (R v566 v679 59) 61) 31) v978 188) v570 190) v24 160) 140) v979 11) 75) 63) v116 123) v202 127) 107) v632 43) v228 96) v452 58) v19 30) 91) v32 27) v7 16) v135 46) 38) v22 102) 62) v23 126) 106) v313 44) 36) 120) v389 28) 60) v399 76) 26) v389 28) v313 44) 60) v81 40) 62) 38) v23 126) v450 109) v22 102) v266 78) 106) 91) v32 27) 36) 120) v7 16) v399 76) (R v633 (R (R v25 (R v89 (R (R v8 (R (R (R v987 (R v2 (R (R v12 (R v25 (R (R v89 (R (R (R (R (R (R v639 (R (R (R (R v27 (R v34 (R v143 (R (R (R (R (R v42 (R v931 v8351 14) 30) v632 26) v8355 2) v71 74) v308 3) 34) 10) 11) v629 164) v194 140) v321 160) 176) v132 40) v108 46) v23 126) (R v2 (R (R v25 (R v89 (R (R v8 (R (R v987 (R v2 (R (R v0 (R (R v12 (R (R (R v25 (R (R v639 (R (R (R (R v184 (R v143 (R (R (R (R (R (R v37 (R (R (R v160 (R v475 (R v11 (R v4 (R (R (R (R v199 v747 61) v59 31) v8233 55) v434 177) 63) 23) 119) 129) v627 127) v318 87) 103) v562 2) v986 50) v325 51) v739 3) v128 39) 34) 35) v210 184) v629 164) v1046 191) 176) v263 47) 120) v155 111) v617 100) 38) v22 102) 62) v23 126) 106) 43) v155 111) 91) v32 27) 36) 120) v132 40) 106) 96) v227 44) 36) v7 16) 120) 38) v22 102) 106) 43) v8385 100) v155 111) 91) v32 27) 36) 120) v389 28) 60) 48) v399 76) v69 128) 120) 32
      have v843:= R v271 v53 22
      have v650:= R (R v57 (R v11 v59 23) 31) v28 87
      have v746:= R v650 v30 96
      have v866:= R v2 (R (R v2 (R (R (R v8 (R (R v2 (R (R v644 (R v25 (R v638 (R v89 (R (R v25 (R v2 (R (R v12 (R (R v0 (R (R (R (R v638 (R (R v110 (R (R (R v9 (R (R (R v484 (R (R v42 v30 96) v101 160) 190) v19 30) v133 28) 26) v134 58) v109 90) 122) v231 116) 52) v7 16) v135 46) v69 128) 62) v23 126) 38) v22 102) 106) 120) (R v390 v249 20) 60) 36) 52) 120) 32) v649 108) 106) (R (R v3 (R (R (R (R v9 (R (R v25 (R v2 (R v287 (R (R (R v0 (R (R v42 (R (R (R v12 v484 38) v22 102) v101 190) 160) v19 30) 62) v134 58) v1782 126) 122) 106) 120) v511 28) 26) v207 90) v7 16) v118 76) 32) v172 96) 92) 91) v32 27) v649 108) 106) v135 46) 106
      have v709:= R v12 (R v290 (R (R v12 v834 38) v595 102) 118) 102
      have v871:= R v66 v709 54
      have v598:= R (R v262 v43 6) v286 54
      have v489:= R (R (R v5 v104 20) v713 19) v643 84
      have v865:= R v50 (R v2 (R v73 v2522 108) 106) 100
      have v712:= R v747 (R v183 (R (R v160 v2693 3) v434 129) 15) 177
      have v323:= R v2 v787 106
      have v393:= R (R v25 (R (R (R v2 (R v0 (R (R v25 (R (R v3 (R (R (R v8 (R v2 (R (R v99 (R v89 (R v9 (R (R (R (R v2 (R v45 v76 108) 106) (R (R (R v862 (R (R v13 (R (R v455 v861 111) v116 123) 107) v263 43) 47) v227 44) (R v232 v1030 38) 40) 48) v133 28) v71 10) 26) 36) 74) v162 90) 106) 91) v32 27) v866 110) 32) v228 96) 120) v76 108) 62) 106) (R (R (R v3 (R (R v0 (R v25 (R (R v8 (R v2 (R v865 (R (R (R v49 (R v85 (R v99 (R v45 (R (R (R (R (R (R v390 (R v3 (R v9 (R (R (R v42 (R (R (R v691 (R v83 (R (R (R v10 (R v12 (R v545 v753 118) 102) 86) v417 38) v107 22) 46) 18) v321 176) v563 154) 160) v225 28) v19 30) 26) 32) 20) v815 10) v134 58) v263 47) v366 44) v154 40) 48) 74) 122) 43) v98 90) v213 108) 36) 106) 91) v32 27) 120) 62) v7 16) 32) v228 96) v866 110) 76) v69 128) 120) v323 126
      have v886:= R v196 v885 136
      have v896:= R (R v0 (R v393 (R v25 (R v120 v77 32) 120) 64) 62) v323 126
      have v6:= R v393 (R v25 (R (R (R v4 v896 63) (R v25 (R v120 (R (R v8 (R (R v393 (R v25 (R (R v2 (R (R (R v0 (R (R v45 (R (R v393 (R (R v0 (R (R v2 (R (R v25 (R v89 (R v74 (R (R (R (R v8 (R (R (R (R v12 (R (R (R v80 (R (R (R v5 (R v9 (R (R (R v11 (R v10 (R (R (R (R (R v196 (R v262 v6092 150) 136) v107 18) v286 54) v43 6) v63 7) 22) 23) v44 86) v28 87) 26) 20) v207 90) v316 84) 92) (R v25 (R v2 (R (R v89 (R v74 (R (R (R v202 (R (R (R v0 (R (R (R v8 (R (R (R (R (R v128 (R (R (R (R v372 (R v34 (R v27 (R (R (R (R v47 (R (R v329 (R v358 v489 87) 83) v864 92) 122) v441 75) v71 74) v596 95) 11) 10) 31) v148 148) v156 140) v146 160) 164) v231 52) v112 84) v119 100) v91 123) 91) v32 27) v7 16) 62) v323 126) (R v25 (R v2 (R (R v89 v129 36) v680 108) 106) 120) 44) 43) (R v393 (R v25 (R v2 (R (R (R v2 (R (R v25 (R (R v8 (R (R (R v9 (R (R v4 (R v220 (R (R (R v9 (R (R v8 (R v2 (R (R v49 (R (R v25 (R v865 (R v220 (R v74 (R (R (R (R (R v5 (R (R v128 (R v895 v148 148) 164) (R (R v8 (R v2 (R (R v25 (R v89 (R v49 v129 43) 36) 120) v680 108) 106) 91) v32 27) 44) 20) v86 40) v231 52) v112 84) v119 100) 39) 116) 36) 120) v118 92) 43) v409 108) 106) 91) v32 27) 26) v98 90) (R (R v5 (R v120 v225 32) 20) v112 84) 28) 116) 127) v896 63) 26) v98 90) v118 92) 91) v32 27) 120) v409 108) 106) (R v120 (R (R (R v0 v451 126) v3451 48) v309 62) 32) 60) v409 108) 106) 120) 64) 76) v86 40) 39) 36) v76 108) 106) 120) 116) v228 96) 38) v22 102) v900 128) v91 123) 91) v32 27) v7 16) v86 40) 39) 36) 120) v76 108) 106) v901 30) 62) v323 126) 64) (R (R (R v80 (R v5 v112 84) 116) v52 20) v511 92) 28) 110) v465 48) 62) v76 108) v323 126) 106) v900 128) 120) 64) v91 123) 91) v32 27) 32) 120) 127) (R (R v0 (R v120 v309 32) 62) v323 126) 60) 120) 64
      have v293:= R v196 v6240 136
      have v395:= R (R v5 v367 20) v140 28
      have v295:= R (R v50 v6300 100) v453 36
      have v185:= R v454 v122 108
      have v588:= R (R v232 v6492 110) v942 38
      have v300:= R v6 v588 42
      have v94:= R v0 v300 62
      have v730:= R v932 v930 258
      have v946:= R v2577 v2578 682
      have v429:= R (R (R (R v730 (R v612 v929 259) 661) (R v927 v925 683) 672) v923 693) v921 704
      have v945:= R v618 v944 908
      have v346:= R v6608 v6609 703
      have v738:= R v611 v947 724
      have v430:= R v6614 v6615 745
      have v186:= R v917 v915 746
      have v726:= R v6617 v6618 747
      have v216:= R v601 v600 766
      have v727:= R v6621 v6622 767
      have v541:= R v6624 v6625 775
      have v728:= R v6627 v6628 787
      have v361:= R v609 v913 796
      have v365:= R v914 v916 816
      have v281:= R v6633 v6634 817
      have v364:= R v918 v919 836
      have v282:= R v6635 v6636 837
      have v363:= R v920 v922 856
      have v283:= R v6637 v6638 857
      have v284:= R v6639 v6640 877
      have v362:= R v928 (R v924 v926 876) 301
      have v542:= R v602 (R v6630 v6631 795) 285
      have v535:= R v602 (R v609 v749 796) 285
      have v425:= R v478 (R v948 v6612 725) 270
      have v427:= R v398 (R v611 v610 724) 271
      have v725:= R v398 (R v478 (R v948 v6613 725) 270) 271
      have v678:= R v447 (R v479 (R v945 v912 919) 306) 307
      have v556:= R v196 v6663 136
      have v548:= R v196 v6664 136
      have v502:= R v160 v6667 129
      have v500:= R (R (R (R (R v7534 (R v7532 v7533 38) 22) (R (R v7536 v683 38) v717 22) 56) v7545 86) v936 102) v875 120
      have v130:= R v6 (R (R v202 v294 43) v933 108) 42
      have v46:= R v50 (R v317 v122 108) 100
      have v972:= R (R v1 (R v0 (R (R v6 (R (R (R (R v10 (R (R (R (R (R v0 (R (R v46 (R v0 (R (R v10 (R (R (R v5 (R (R v11 (R v1 (R (R (R (R (R v6 (R (R v592 (R (R (R v66 (R (R (R v8 (R (R (R (R (R v289 v593 128) v91 123) v172 92) (R v102 (R v415 v6682 100) 108) 116) v91 123) 91) v395 27) v121 122) 58) v92 148) v36 190) 184) v55 40) 42) v142 64) v72 52) v6701 92) v26 54) 56) 23) v78 87) 20) v82 84) v53 30) 22) v54 86) 62) 36) v300 46) 62) (R (R v66 (R (R v41 (R v215 v137 38) 40) v36 184) 190) v462 58) 60) v300 46) v53 30) v416 118) 22) v26 54) v72 52) v54 86) 42) v142 64) 62) 56) v6743 128
      have v950:= R (R v12 (R (R (R v37 (R (R v549 v244 111) v6735 128) 103) (R v45 (R (R (R (R v13 v128 43) v191 107) v122 100) v933 44) 108) 39) v141 110) 102) v139 38
      have v198:= R (R (R v27 v256 28) v60 11) v7 16
      have v668:= R (R v209 v84 35) v38 34
      have v951:= R v202 (R v45 (R v58 (R (R (R v12 (R v37 v668 39) 38) v244 103) v141 102) 111) 110) 43
      have v613:= R v12 (R v545 v141 110) 102
      have v147:= R v12 (R v850 v141 110) 102
      have v688:= R v1 (R v46 (R (R (R v11 (R (R v10 (R (R v972 (R v147 (R (R (R (R v46 (R (R v1 (R (R (R v10 (R (R v972 (R v6 (R (R (R (R (R v1 (R (R (R v6 (R (R (R v1 (R (R (R v6 (R v41 (R v950 v48 164) 184) 42) v480 128) v55 40) 56) v130 44) (R v41 (R (R v951 v48 164) v122 108) 184) 100) 42) v480 128) v55 40) 56) v130 44) (R v41 (R v625 v617 100) 184) 48) v38 34) v96 54) 42) 126) v72 52) 22) v54 86) v55 40) 56) v130 44) 36) (R (R (R (R (R (R (R v6 (R (R (R (R v6 v950 42) v480 128) v130 44) (R v951 v122 108) 100) 42) v480 128) v130 44) (R (R (R v293 (R v591 (R v165 v7789 55) 21) 7) v48 184) v620 150) 164) v349 48) v7798 16) v7800 30) 64) v43 6) v96 54) 38) 126) v72 52) 22) v54 86) 23) v78 87) v55 40) 36) 56
      have v182:= R v45 v14 108
      have v65:= R v13 (R v202 v191 108) 107
      have v279:= R v6 (R (R v27 (R v34 (R (R (R v8 (R v9 v207 90) 91) v374 26) v60 27) 10) 11) v264 44) 42
      have v351:= R (R v0 (R v613 v500 118) 126) v26 62
      have v168:= R (R v34 v374 10) v133 28
      have v350:= R (R v201 v200 46) v141 102
      have v708:= R v1 (R v46 (R (R (R v6 (R v65 (R (R v136 (R (R (R v12 (R (R (R v290 (R v0 (R v416 (R (R (R (R (R v1 (R v41 (R v124 (R (R v37 (R (R v475 v938 119) v244 111) 103) v400 39) 55) 40) 56) (R (R v209 (R (R (R v5 (R (R (R (R (R v273 (R v42 (R (R (R v9 (R (R v501 (R v502 (R (R v548 v8539 7) (R v6670 v6671 134) 6) 3) 146) v337 82) 90) v285 14) v19 26) 30) 18) v39 160) v92 148) v52 28) v7 16) 20) v515 50) v412 2) 34) v48 164) 184) v1961 22) v237 84) v142 64) 86) 62) 118) v147 126) v351 54) 102) (R v65 (R v46 (R v136 (R (R (R (R v1 (R (R v6 (R (R (R v1 (R v0 (R (R v1 (R (R v0 (R (R v41 (R v46 (R (R v6 (R (R (R v139 (R v209 (R (R v202 (R v136 v84 39) 43) v122 108) 35) 100) v130 44) v38 34) 42) v48 164) 36) 184) v26 54) 62) v137 40) 56) v142 64) 62) 56) (R v209 (R (R (R (R v136 (R v1 (R (R (R (R (R (R v136 (R v1 (R v75 (R v165 (R (R (R v58 (R v10 (R (R (R (R v513 (R v11 v63 23) 7) v288 87) v244 103) v269 47) 86) 111) v96 22) v349 48) 54) 64) 56) 39) v268 167) v48 184) (R (R v11 (R (R v10 (R (R (R v41 (R (R v45 v350 110) v349 48) 64) v43 6) v96 54) 22) v288 86) 87) v236 23) 55) v48 184) v497 166) 56) 39) (R (R (R (R (R (R (R v9 (R v8 (R (R (R (R (R v1 (R v75 (R v165 (R (R (R (R v289 v415 116) (R v9 (R v0 (R v6 (R (R (R v0 (R (R (R v512 (R v10 v682 86) 94) v96 22) v683 118) 126) (R v10 (R (R (R (R v299 v682 94) v419 82) (R v7549 v254 10) 74) v272 78) 86) 110) v96 22) 42) 126) 90) 84) v142 62) v684 60) 54) 64) 56) (R (R v11 (R (R (R (R v10 (R v289 (R (R v41 v684 64) v96 54) 60) 22) v415 116) v288 86) v167 84) 87) v236 23) 55) v207 92) v91 123) v138 122) 91) 90) v198 27) v168 26) v7 16) v122 100) v14 76) v76 106) 108) v48 184) v156 140) 164) 126) v38 34) 42) v55 40) 56) v245 128) v130 44) v84 35) 39) 36) 43) 38) v84 35) 39) v130 44) 43) 42) v688 96) v55 40) 36) 56
      have v401:= R (R v177 v236 39) v689 119
      have v517:= R v42 (R v205 v2440 31) 28
      have v710:= R (R v290 v416 118) v147 126
      have v18:= R v1 (R v708 (R (R v56 (R (R v5 (R (R v12 (R (R v710 v237 86) v351 54) 102) (R v1 (R v708 (R (R v56 (R (R v5 (R (R (R v6 (R (R v136 (R (R (R v11 (R v10 (R (R (R v65 (R (R v6 (R (R v331 (R v293 v7 16) 164) v294 44) 42) v84 35) 43) v43 6) v63 7) 22) 23) v237 86) v167 87) 39) v38 34) 42) v55 40) v185 100) 84) v123 20) 36) v295 116) 52) 56) 38) 84) v123 20) 36) v295 116) 52) 56
      have v764:= R v50 (R v188 v524 108) 100
      have v873:= R (R v110 v68 122) v213 108
      have v166:= R (R v215 v717 118) v96 38
      have v700:= R v298 v2496 108
      have v736:= R (R v540 v541 765) v542 785
      have v503:= R (R v242 v158 61) v4958 54
      have v902:= R v104 v837 19
      have v891:= R (R v95 v255 61) v905 46
      have v343:= R (R v10 v667 22) v337 86
      have v305:= R (R v250 v181 29) v255 45
      have v246:= R (R (R v2504 v2505 39) v2507 103) v240 107
      have v624:= R (R v45 v141 110) v533 128
      have v955:= R (R v212 v437 109) v302 79
      have v851:= R (R (R v367 v740 148) v87 19) v440 31
      have v357:= R (R v27 v786 16) v973 11
      have v189:= R (R v34 v760 10) v552 16
      have v516:= R (R v201 v43 6) v96 54
      have v507:= R v2599 (R v299 v2598 92) 89
      have v241:= R (R v242 v369 61) v745 58
      have v334:= R v58 v187 111
      have v893:= R v367 v523 28
      have v888:= R v584 (R v893 v92 148) 184
      have v685:= R (R v102 v407 123) v345 60
      have v486:= R (R v80 v407 123) v345 60
      have v671:= R v199 (R v354 v534 59) 47
      have v768:= R (R (R (R (R (R (R v201 (R (R v7575 v958 42) v350 126) 46) v96 54) v43 6) v38 34) v55 40) v23 106) v141 102
      have v666:= R v184 v739 35
      have v741:= R (R v186 (R v216 v190 776) 756) v535 786
      have v744:= R (R (R (R (R (R (R v725 (R v425 (R v741 v737 29) 735) 15) v726 736) v727 757) v728 777) v729 797) (R (R (R v427 v741 735) v2647 15) v742 29) 14) v743 79
      have v347:= R (R (R v730 v2559 661) v946 671) (R (R (R v612 v6569 259) v946 671) v7613 3) 2
      have v543:= R (R v886 v86 40) v63 7
      have v694:= R (R v110 v138 122) v373 92
      have v774:= R (R v372 v256 28) v150 31
      have v333:= R v794 v40 64
      have v778:= R v11 (R (R v297 v63 7) v87 19) 23
      have v518:= R v58 v5947 108
      have v493:= R v37 (R (R (R v513 v63 7) v84 35) v86 40) 39
      have v662:= R (R v513 v84 35) v86 40
      have v681:= R (R v292 v59 31) v251 55
      have v672:= R v41 (R v95 v36 190) 184
      have v754:= R v512 (R (R v212 v714 78) (R v512 (R v2500 v2501 125) 94) 93) 94
      have v326:= R v548 v43 6
      have v934:= R (R (R (R (R (R (R (R (R (R v347 v346 692) v341 713) v186 735) v216 756) v190 776) v361 786) v365 806) v364 826) v363 846) v362 866
      have v203:= R (R v764 v553 116) v123 36
      have v360:= R v723 (R (R (R v446 (R v447 (R v479 (R v945 v911 919) 306) 307) 309) (R (R v446 (R v479 (R (R v618 v6583 908) v791 918) 306) 309) (R v509 v4409 57) 929) 51) v722 50) 907
      have v339:= R (R v56 v123 36) v295 116
      have v892:= R (R (R (R v6251 v909 86) v590 22) v5370 90) v5372 26
      have v145:= R v12 v710 102
      have v327:= R (R v6 (R (R v65 (R v1 (R (R v46 (R v136 (R (R v10 (R (R (R (R (R (R v11 (R (R (R v165 (R v0 (R v147 v96 38) 126) 54) (R (R v75 (R v165 v755 54) 64) v445 40) 62) v401 55) 23) v78 87) v445 40) v30 120) (R (R (R v145 (R v209 v38 34) 38) v48 164) v166 54) 184) v84 35) 22) v264 44) 39) 36) v54 86) 56) 43) v30 120) 42) v445 40
      have v485:= R v688 v30 120
      have v79:= R (R v1 v295 56) v231 120
      have v414:= R (R v217 v799 111) v576 39
      have v93:= R v12 (R v613 v605 118) 102
      have v952:= R v145 (R v139 v48 164) 38
      have v959:= R v6 (R (R (R (R (R (R (R v73 (R v11 (R v1 (R v10 (R (R (R (R (R (R v75 v952 184) v166 54) v6787 64) v17 40) v251 55) v6791 100) 22) 56) 23) 36) v72 52) v54 86) v30 120) v78 87) v14 108) v6799 44) 42
      have v940:= R (R (R v41 (R v83 v210 176) 184) v424 46) v96 54
      have v963:= R (R v1 (R (R (R (R (R v6 (R v49 (R (R (R (R v0 (R (R v83 (R (R v280 (R v1 (R v460 v296 54) 56) 22) v210 184) 176) v531 46) 62) (R v6 (R (R (R v49 (R (R (R v1 (R (R (R (R (R (R v10 (R (R (R (R v9 (R (R (R v6 (R v764 (R v110 (R (R (R (R (R v545 (R (R (R v872 (R v83 v7074 176) 170) v424 46) v38 34) 38) v514 58) v7081 118) v7085 110) v873 106) 122) 36) 42) (R (R (R v12 (R v613 (R v145 v936 54) 118) 102) v940 38) v295 52) 116) v374 10) 26) v6605 90) v941 128) v477 92) 22) v619 86) v306 64) v164 47) v33 16) v17 40) 56) v30 120) v264 44) 43) v959 60) v14 108) 42) 126) v164 47) v264 44) 43) 42) v17 40) v14 108) v33 16) v306 64) 56) v30 120
      have v391:= R v1 v460 56
      have v961:= R (R (R (R v182 v350 110) v161 166) v96 54) v43 6
      have v962:= R v145 v54 86
      have v964:= R (R v6 (R (R v1 (R (R (R v73 (R (R (R (R (R (R v49 (R (R v1 (R (R (R v962 v351 54) (R (R v1 (R (R v6 (R (R v10 (R (R (R (R v9 (R v0 (R (R (R (R v66 (R v391 v36 184) 190) v411 58) v26 54) v94 46) 62) 26) v909 30) v619 126) v890 90) 86) (R v6 (R (R v73 (R (R (R v1 (R (R (R (R (R v1 (R (R v6 (R (R v73 (R (R (R (R v0 (R (R (R v391 (R (R (R (R v66 (R v516 (R (R (R v110 (R v139 v295 52) 116) v960 100) v121 122) 102) 58) v48 164) v161 166) v36 190) 184) v892 30) v94 46) 62) v17 40) v70 128) v38 34) 36) v14 108) 42) v96 54) 56) (R (R (R (R (R v113 (R v37 (R v405 v955 111) 103) 55) (R (R v113 v178 55) v400 40) 39) v961 184) v7243 78) v7245 93) 126) v96 54) v264 44) v17 40) 56) v70 128) v38 34) 36) v14 108) 42) 22) 42) v17 40) 56) v14 108) 38) v477 92) 56) v30 120) 43) v959 60) v14 108) v963 48) (R (R v0 (R (R v10 (R (R (R v12 (R (R (R v715 v529 20) v961 184) v38 34) 38) v624 102) v166 54) 22) v619 86) 126) v253 62) 64) v70 128) 36) v963 48) v17 40) 56) v30 120) 42) v14 108
      have v550:= R v12 (R v290 v753 118) 102
      have v15:= R (R (R (R v11 (R v10 (R (R v4 (R (R (R (R v1 (R (R (R (R v145 (R v165 (R v326 (R v136 v63 39) 7) 184) 38) v166 54) v401 55) v17 40) 56) v30 120) v14 108) v327 16) 127) (R (R (R (R v73 (R v1 (R (R (R v6 (R (R (R v966 (R v1 (R (R (R (R (R v8 (R (R (R v1 v584 56) (R (R (R v715 (R v893 (R (R (R v177 v554 119) v778 39) v8303 127) 84) 20) v8307 151) v92 148) 184) v440 31) 27) (R v6 (R (R (R (R v12 (R (R v0 (R (R v1 (R v962 v26 54) 56) v30 120) 62) v624 126) 102) (R v219 (R (R v0 (R (R (R (R (R (R (R v301 v70 128) (R (R (R v6 (R (R v73 (R (R (R (R (R v391 v625 184) v567 100) v61 44) v81 40) v38 34) 36) v14 108) 42) v253 64) v26 54) 32) v72 52) (R (R v11 (R v0 (R (R v6 (R (R (R v73 (R (R (R (R v623 (R (R (R (R v139 (R (R v280 v516 22) v960 102) 100) v72 52) v48 164) v161 166) 184) v61 44) v81 40) v38 34) 36) v14 108) v942 46) 42) v26 54) 62) 23) v7343 87) 95) v30 120) v477 92) v964 94) 62) (R (R v73 (R v6 (R (R (R (R (R (R v45 (R v301 (R (R v546 v547 109) v272 78) 95) 110) v533 128) (R (R (R v1 (R (R v1 (R v6 (R (R (R (R (R v11 (R v584 v625 184) 23) v72 52) v78 87) v81 40) v38 34) 42) 56) v40 64) 56) v30 120) v567 100) 32) v477 92) v964 94) v61 44) 42) 36) v14 108) 126) 56) 38) v14 108) (R (R (R v73 (R (R (R (R (R (R (R v1 (R v5 (R v10 (R (R v529 v952 184) v166 54) 22) 20) 56) v72 52) v54 86) v82 84) v30 120) v466 40) v628 100) 36) v14 108) v7432 44) 48) 42) 91) v17 40) v14 108) v251 55) 56) 23) v78 87) (R (R (R (R v0 (R (R (R v12 (R v10 (R (R v422 (R v182 (R v768 v161 166) 110) 184) v96 54) 22) 38) v54 86) v624 102) 126) v253 62) v306 48) v582 128) 64) 42) v17 40) v14 108) 56) 36) v14 108) v72 52) v30 120) 63) 22) 23) v78 87) v54 86) v72 52
      have v171:= R v6 (R v50 v139 36) 42
      have v496:= R (R v8 v711 27) (R (R (R v13 v812 107) v4311 123) v345 43) 91
      have v621:= R v5 (R v575 v225 28) 20
      have v597:= R v246 v235 43
      have v519:= R v4 (R (R v292 v798 47) v306 64) 63
      have v720:= R (R v110 v121 122) v721 60
      have v776:= R v6 (R v12 (R (R (R (R (R v201 (R v10 v43 22) 6) v5027 86) (R (R v0 v834 62) v500 126) 54) v81 40) v38 34) 38) 42
      have v431:= R (R v10 (R v0 (R (R (R v871 v579 38) v300 46) v53 30) 62) 22) v44 86
      have v880:= R (R v5 (R (R v11 (R (R v10 (R (R v3 (R v0 (R (R (R (R v56 (R (R (R v11 (R (R v5 (R (R v3 (R (R v13 (R v74 (R (R (R (R v80 (R v8 (R (R (R (R (R (R (R v525 (R v353 v6964 155) 171) (R (R v58 v269 111) v263 48) 47) v150 31) v87 19) v60 11) v140 28) v876 59) 27) 123) v220 91) v84 35) v14 108) 39) 43) v877 107) 32) v15 96) 20) v35 84) 23) v28 87) v130 44) 36) v192 128) (R (R (R (R v8 (R v9 (R (R (R (R v473 (R (R (R v252 (R (R (R v12 (R v215 (R (R v820 v674 30) v595 54) 118) 102) v352 6) v598 38) 16) v464 150) v175 160) 148) v107 18) v150 31) v87 19) 26) 27) v157 90) v118 91) v472 28) 92) v53 30) 62) 32) v15 96) 22) v44 86) 23) v28 87) 20) v35 84
      have v163:= R v1 (R (R v3 (R v6 (R (R (R (R (R v56 (R v5 (R v10 (R v11 (R (R (R v1 (R (R v5 (R (R v56 (R (R (R v11 (R (R v10 (R (R v3 (R v6 (R v4 (R (R (R (R (R v5 (R (R (R (R v10 (R (R v4 (R v11 (R v3 (R v0 (R (R (R (R v3 (R v4 (R v0 (R (R (R v10 (R (R (R v5 (R (R v56 (R (R (R (R v11 (R (R (R (R v6 (R (R v80 (R (R v58 (R (R v431 (R (R (R (R v205 v59 31) (R v114 (R (R (R (R (R v8 (R (R v759 (R v984 v8540 55) 31) v383 59) 91) v183 61) v140 27) v169 14) v180 15) 28) 16) v5128 191) v101 160) 190) v597 47) 111) (R v3 (R (R v10 (R v0 (R (R (R (R v205 (R (R v871 (R v579 v417 46) 38) v101 190) 160) v243 16) v300 46) v53 30) 62) 22) v44 86) 32) 48) 123) v720 58) 42) v433 51) v432 50) v59 31) 23) v69 128) v28 87) v249 60) 36) v79 116) 20) v35 84) v53 30) 22) v44 86) v77 64) 62) 63) 32) (R (R (R (R v8 (R v9 (R v884 v107 18) 26) 27) v157 90) v118 91) v472 28) 92) v77 64) v53 30) 62) 32) 23) 63) v14 108) 22) v44 86) v28 87) v15 96) 20) v35 84) (R v147 (R (R (R (R (R (R (R v3 (R (R v5 (R v10 (R v6 (R v110 (R (R (R (R v9 (R (R (R (R v5 (R v10 (R v9 (R (R (R v3 (R (R (R v6 (R (R v691 v374 10) (R (R (R (R v114 (R v42 (R v312 (R (R v3282 v3283 21) v352 6) 19) 16) 31) v3289 150) v3291 148) v563 160) 154) 42) v225 28) v248 30) 32) v15 96) v107 18) 26) 22) 20) (R (R v182 (R (R (R (R (R v252 (R v872 v5190 170) 160) v374 10) v61 44) v7 16) v200 46) 110) v442 48) 64) v248 30) v225 28) 26) v138 90) v514 58) v873 106) 122) 42) 22) 20) v59 31) 32) v15 96) v14 108) v69 128) (R (R (R (R v8 (R v9 (R (R (R (R v473 (R (R (R v252 (R v262 (R (R (R (R (R v297 (R v312 v564 148) 151) v87 19) v440 31) v356 7) (R (R v777 v874 119) v875 118) 55) 54) 16) v464 150) v175 160) 148) v107 18) v248 30) v87 19) 26) 27) v157 90) v118 91) v472 28) 92) v43 6) v38 34) 38) 126) v69 128) v59 31) 63) 42) 32) v15 96) 22) v44 86) 23) v28 87) v249 60) 36) v79 116) 20) v35 84) 120) (R (R (R v880 (R v147 (R (R (R (R v74 (R (R (R v6 (R (R (R (R (R (R v3 (R (R v13 (R (R (R (R (R v80 (R v331 (R v8 (R (R (R (R (R (R v353 v150 31) v87 19) v60 11) v140 28) v5313 155) v876 59) 27) 164) 123) v220 91) v700 100) v14 108) v84 35) 43) v877 107) 32) v15 96) v130 44) v192 128) v81 40) v38 34) 42) (R (R (R (R (R (R v8 (R v9 (R (R (R (R (R (R (R v312 (R v196 v7628 136) 148) v43 6) v107 18) (R v473 (R v884 (R (R (R (R (R (R (R (R (R v5587 (R v160 v6669 129) 192) (R v331 v2901 35) 3) (R v11 (R (R (R v297 v59 31) v426 55) v63 7) 23) 63) v598 62) (R (R (R v6660 v6661 130) v2609 10) v1003 34) 2) v148 164) v564 151) v464 150) v243 48) 64) 148) 16) v107 18) v248 30) v87 19) 26) 27) v298 100) v157 90) v118 91) v5356 108) v472 28) 92) v63 7) 39) v43 6) v38 34) v81 40) 38) 126) v192 128) v130 44) 127) v249 60) 23) 22) 20) 36) v28 87) v44 86) v35 84) v79 116) 42) 32) v15 96) 120
      have v151:= R (R v177 v426 39) v874 119
      have v126:= R v583 v524 108
      have v677:= R v57 v7 16
      have v505:= R (R v3 v52 32) v15 96
      have v520:= R (R (R v13 (R v152 v258 123) 107) v246 111) v534 43
      have v111:= R v50 (R v317 v524 108) 100
      have v622:= R (R v3 (R v4 (R v0 (R (R v1 (R (R v10 (R (R (R v11 (R (R (R v5 (R (R (R (R (R v8 (R v395 (R (R v114 v175 160) v140 28) 148) 27) v49 91) (R v1 (R (R v3 (R (R v4 (R v0 (R (R (R (R v5 (R (R v10 (R (R (R v11 (R (R (R v6 (R (R (R v215 (R (R v139 (R (R (R (R (R (R v205 (R (R (R (R v598 (R (R (R v250 v899 2) v169 14) v180 15) 18) (R (R v297 v528 7) v537 19) 3) (R (R (R (R v354 v734 31) v181 61) (R (R v199 v534 47) v181 61) 59) v734 31) 29) v891 45) 16) v620 150) v6838 151) v402 191) v539 190) v146 160) 164) v286 54) 38) (R v6 (R (R v1 (R v4 (R (R v3 (R (R v10 (R (R (R (R (R (R (R v11 (R (R (R (R (R (R v177 (R (R v128 (R (R (R (R v127 (R v114 (R v486 v660 92) 28) 59) v402 191) v146 160) v576 47) 164) v86 40) 39) v558 116) v555 119) v163 52) v59 31) v151 55) 23) v28 87) v77 64) v953 128) v126 100) v14 108) v53 30) 22) v44 86) 32) v15 96) 63) 120) v294 44) 42) 118) v294 44) 42) v59 31) v151 55) 23) v28 87) v53 30) 22) v44 86) 20) v35 84) v126 100) v77 64) 62) 63) v163 52) 32) v15 96) 120) 43) v14 108) v163 52) 20) v35 84) v59 31) 23) v28 87) v53 30) 22) v44 86) 120) v77 64) 62) 63) 32) v15 96
      have v956:= R v4 (R (R v3 (R v1 (R (R (R v5 (R (R (R v11 (R (R (R (R v8 (R v395 (R (R v851 (R (R v436 v356 16) v175 160) 7) v140 28) 148) 27) v49 91) (R v4 (R (R v3 (R v1 (R (R v46 (R (R v622 (R v147 (R (R (R (R v6 (R (R (R (R v11 (R (R (R (R v10 (R (R v143 (R (R (R (R v9 (R (R (R (R v127 (R v235 v263 48) 47) v685 59) v138 122) v157 92) 90) v621 26) v148 148) v402 191) 164) v294 44) 22) v44 86) v59 31) v151 55) 23) v28 87) v81 40) v38 34) 42) v376 128) v14 108) v126 100) 38) 126) v35 84) 36) v163 52) 120) 32) v15 96) 63) 43) v151 55) 23) v28 87) v14 108) 20) v35 84) v163 52) 120) 32) v15 96) 63
      have v481:= R v1 (R (R v11 (R (R v5 (R (R (R v3 (R v4 (R (R v46 (R v622 (R (R (R v956 (R (R (R v13 (R (R (R v8 (R v37 (R (R v851 v63 7) v140 28) 39) 27) v334 103) v49 91) 107) (R v4 (R (R v3 (R v1 (R (R v46 (R (R v5 (R v622 (R v147 (R (R (R (R v956 (R (R v58 (R (R v6 (R (R (R v10 (R (R (R (R v11 (R (R (R v143 (R (R (R v493 (R (R (R (R v955 (R v9 (R v8 (R v273 (R (R (R (R (R v526 v667 82) v138 122) v157 92) v342 89) v527 94) 18) 91) 90) 93) v505 28) v395 27) v621 26) 103) v148 148) v268 167) 164) v294 44) v151 55) 23) v28 87) v81 40) v38 34) 22) v44 86) (R (R v45 v438 128) v272 110) 78) 42) v597 47) 111) v442 48) 64) v376 128) v14 108) v126 100) 38) 126) 20) v35 84) 36) v163 52) 120) 32) v15 96) 63) 43) v442 48) 64) v14 108) v376 128) 126) 36) v151 55) 63) 32) v15 96) v163 52) 20) v35 84) 23) v28 87) 120
      have v29:= R (R v3 (R v6 (R v1 (R (R (R (R v10 (R v11 (R v481 (R v74 (R (R v46 (R (R (R (R (R (R v1 (R v481 (R v74 (R v46 (R (R (R v5 (R (R (R (R (R v11 (R (R (R v10 (R (R (R v3 (R v6 (R v0 (R (R (R v1 (R v481 (R v74 (R v46 (R (R (R (R (R (R v65 v128 43) (R v0 (R v1 (R v481 (R (R v5 (R (R (R v11 (R (R v10 (R (R (R v3 (R v6 (R (R (R v431 (R (R (R (R (R (R v9 (R v8 (R v829 v157 92) 91) 90) v14 108) v121 122) v462 60) v395 27) v621 26) 58) v148 148) v539 190) 42) 32) v15 96) v163 52) 22) v44 86) 23) v28 87) v192 128) 20) v35 84) 127) 120) 62) 164) v163 52) v126 100) v130 44) v86 40) 36) 39) 127) 120) (R (R (R v880 (R (R v202 (R (R (R v58 (R v128 (R v215 (R (R (R (R (R (R (R (R v662 (R (R (R (R (R v209 v293 164) v86 40) v63 7) v84 35) (R v591 (R (R v104 v7093 19) v7095 28) 21) 16) 55) v286 54) v43 6) v38 34) v620 150) v148 148) v268 167) v269 47) 38) 164) 111) v403 103) v558 118) 43) v14 108) 116) v309 60) v465 48) 64) v53 30) 62) 42) 32) v15 96) v163 52) 22) v44 86) v63 7) 23) v28 87) v126 100) v192 128) v130 44) 20) v35 84) v86 40) 36) 39) 127) 120) (R v147 (R (R (R v139 (R (R v293 (R (R v182 (R (R (R (R (R (R (R (R v350 (R v58 (R v937 (R (R (R (R (R v934 v173 887) v360 897) v935 45) v490 79) v7150 53) 37) 111) 54) v958 46) v141 102) v272 78) v14 108) v169 14) v180 15) (R (R (R v549 v3336 111) v547 110) v6567 128) 109) 110) v497 166) 16) (R v293 v243 16) 48) 164) v43 6) v38 34) 38) 126) v86 40) v130 44) v192 128) v126 100) 36) v63 7) 39) 127) 23) 22) v28 87) v44 86) v163 52) 120) 42) 32) v15 96
      have v697:= R v13 (R v455 (R v733 v7644 75) 108) 107
      have v233:= R v29 (R (R v390 v214 20) v14 108) 56
      have v197:= R v29 v1004 56
      have v487:= R (R (R (R v29 (R (R v111 (R v6 (R (R (R (R v238 v351 54) v139 38) v125 184) v402 164) 42) 36) v17 40) 56) v126 100) v233 52) v14 108
      have v492:= R (R v127 v31 31) v267 59
      have v645:= R v330 v493 23
      have v406:= R (R (R v4 (R v29 (R (R (R (R v58 (R (R (R v74 (R v128 (R (R (R (R (R v111 v645 36) (R v330 v236 23) 55) v269 47) v403 103) v268 167) 164) 39) v126 100) v233 52) 111) v197 48) v69 128) v17 40) 56) 127) (R v111 (R (R (R (R (R (R v29 (R (R (R (R (R v29 (R (R v3 (R (R (R (R (R (R (R (R v8 (R (R (R v29 (R (R (R (R (R (R (R (R v3 (R (R v127 (R v330 v59 23) 31) v486 59) 32) v15 96) v235 47) v14 108) v197 48) v69 128) v487 191) v16 55) 56) v1122 116) v118 92) 91) v492 27) v487 191) v235 47) v14 108) v197 48) v69 128) v16 55) 32) v15 96) 56) (R (R v74 (R v128 (R v645 v268 167) 164) 39) v403 103) 127) v235 47) v16 55) v17 40) 56) v126 100) v233 52) v14 108) v197 48) v69 128) 36) 63) v14 108
      have v654:= R v29 (R (R (R v4 (R v487 v16 55) 63) v65 127) v406 43) 56
      have v655:= R v93 (R (R (R (R (R v139 (R (R v333 v146 160) (R v37 (R v347 (R v346 (R (R (R (R (R v341 (R v186 (R v216 (R v190 (R v361 (R v365 (R v364 (R v363 (R (R v937 (R v704 v6348 167) 166) (R (R (R (R v362 v173 887) v360 897) v935 45) v6344 53) 37) 866) 846) 826) 806) 786) 776) 756) 735) v169 14) v180 15) v356 7) v352 6) 713) 692) 39) 16) 164) v38 34) v200 46) v141 102) v272 78) 38
      have v659:= R v29 (R (R (R (R v3 (R (R (R (R v114 v521 28) v19 30) (R v238 v39 184) 160) v26 54) 32) v15 96) v17 40) v14 108) 56
      have v67:= R v29 (R (R (R v111 (R (R v3 (R v6 (R (R (R (R v182 (R v58 (R (R (R (R (R v182 (R (R v58 (R (R (R (R v29 (R (R v111 (R (R v3 (R v6 (R (R v13 (R (R (R (R (R (R v4 (R v8 (R (R (R (R (R (R v4 (R (R (R v8 (R (R (R v58 (R v13 (R (R (R v3 (R (R v29 (R (R (R v127 (R (R (R (R (R v182 (R (R (R (R (R v111 (R v6 (R v80 (R (R v5 (R (R (R (R v3 (R (R (R (R v8 (R (R v4 (R (R (R v58 (R v13 (R (R (R v29 (R (R (R v127 (R (R (R v80 (R (R v5 (R (R v111 (R v102 (R v199 (R (R (R (R v6 (R v0 (R (R (R (R v238 (R (R (R (R (R v57 (R v104 (R v332 (R (R (R v0 (R v3 (R v6 (R (R v10 (R v311 (R (R (R (R (R (R v250 (R (R (R v577 v854 54) v183 61) v894 51) 3) (R (R v977 v255 61) v905 46) 45) v169 14) v859 50) v899 2) v53 30) 16) 22) v550 86) 42) 32) 62) v180 15) v139 38) 18) 19) 16) v48 164) v92 148) v36 190) v39 160) 184) v121 58) v181 29) v26 54) 62) 42) v17 40) v126 100) v233 52) 61) 122) 36) v140 28) 20) v112 84) 116) v239 123) v496 60) 59) v654 191) v16 55) 56) v31 31) v240 47) 107) 111) v197 48) v69 128) 63) v65 127) 27) v49 91) v406 43) v14 108) 32) v15 96) v655 126) v140 28) 20) v112 84) 116) 42) 36) v17 40) v126 100) v656 109) v233 52) 110) v334 103) v335 79) v496 60) v239 123) 59) v654 191) v16 55) 56) v31 31) 32) v15 96) v240 47) 107) 111) v197 48) v69 128) 27) v49 91) v14 108) 63) v65 127) v406 43) (R (R (R v9 (R (R v0 v655 126) v659 62) 26) v157 90) v660 28) 92) v31 31) v16 55) 27) 63) v335 79) v240 47) v334 103) v49 91) v65 127) 107) v406 43) 42) 32) v15 96) 36) v17 40) 56) v126 100) v656 109) v233 52) 111) v14 108) 110) v197 48) v69 128) (R (R (R (R (R v0 (R v4 (R v93 (R (R (R v202 (R (R v74 (R (R (R (R v1423 (R (R (R v201 (R v662 v1419 7) 6) v268 167) v497 166) 164) v84 35) v38 34) v269 47) 39) v403 103) 43) v200 46) v141 102) 38) 127) 126) v40 63) v142 62) v1439 55) v1441 54) 64) v233 52) 111) 110) v197 48) v69 128) v126 100) 42) 32) v15 96) 36) v17 40) v14 108) 56
      have v274:= R v5 v664 84
      have v665:= R v127 (R (R v11 (R v29 (R v663 v203 20) 56) 87) v59 23) 31
      have v499:= R v29 (R (R v111 (R (R (R (R v3 (R (R (R v4 (R (R (R (R (R v0 (R (R (R v113 (R (R (R (R v95 (R (R (R v3 (R (R (R v4 (R (R v29 (R (R (R (R v5 (R (R v6 (R v0 (R (R (R (R (R (R v113 (R (R (R v66 (R (R v498 (R (R v665 v125 191) v407 59) 123) v121 122) 58) v274 30) v36 190) 184) v17 40) v16 55) v94 46) v26 54) v40 64) 62) 42) v275 92) 84) v203 20) v204 60) v14 108) 56) v79 116) 63) v18 127) v67 120) 32) v15 96) (R (R (R v183 (R v205 v169 16) 14) v1492 31) v1494 15) 47) 61) v274 30) v36 190) v39 160) 184) v26 54) v94 46) 62) v17 40) v14 108) v40 64) v16 55) 63) v18 127) v67 120) 32) v15 96) v408 50) v336 51) 36) v203 20) 56
      have v278:= R (R v3 (R (R (R v4 (R (R v499 (R (R (R (R v29 (R (R v5 (R (R (R (R (R v3 (R (R (R v4 (R v499 (R (R (R (R v665 v40 64) v16 55) v486 59) v170 128) 126) 63) v18 127) v67 120) 32) v15 96) v14 108) v79 116) v275 92) 84) v203 20) 56) (R v235 v164 48) 47) (R v499 (R v29 (R (R (R v5 (R (R v3 (R (R (R v4 (R (R (R (R (R v113 (R (R (R v3 (R (R v4 (R v29 (R (R (R v215 (R v10 (R v113 v96 54) 22) 38) v16 55) v237 86) 56) 63) v18 127) 32) v15 96) v500 118) 54) v125 184) v17 40) v40 64) v16 55) 63) v18 127) v67 120) 32) v15 96) 84) v203 20) v14 108) 56) 126) 191) v170 128) 126) v14 108) 63) v18 127) v67 120) 32) v15 96
      have v276:= R v6 (R (R v143 (R v184 (R (R (R v439 v325 51) v515 50) v412 2) 35) 34) v666 3) 42
      have v506:= R (R v3 (R (R (R v4 (R v5 (R (R v29 (R (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R v111 (R v5 (R (R (R (R (R v6 (R v0 (R (R (R v199 (R v276 v158 53) 61) v241 57) v26 54) 62) 42) v36 190) v94 46) v125 191) v185 100) 84) 36) v48 164) 184) v278 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v67 120) v17 40) v14 108) 56) v669 31) 84) 63) v18 127) v67 120) 32) v15 96
      have v690:= R v0 (R (R (R (R v3 (R v29 (R (R v6 (R v66 (R v205 (R v675 v340 50) 16) 58) 42) v40 64) 56) 32) v15 96) v39 160) v36 190) 62
      have v687:= R (R v29 (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R v0 (R (R (R (R v506 (R (R (R v42 v7 16) (R v11 (R (R v3 (R (R v10 v288 86) v53 22) 32) v15 96) 87) 30) v505 28) 20) v681 23) (R (R v3 (R v29 (R (R (R v4 (R (R (R (R (R (R v75 (R (R (R v8 (R (R (R (R v6 (R v0 (R (R (R (R (R v111 (R v347 (R v346 (R (R (R (R v506 (R (R (R v506 (R (R v3 (R (R (R v4 (R v29 (R (R (R (R (R (R v75 (R (R v677 v505 28) v39 160) 184) v278 52) v17 40) v14 108) v16 55) v40 64) 56) 63) v18 127) v67 120) 32) v15 96) 20) (R (R (R (R (R (R v672 (R v242 (R v11 (R (R (R (R (R (R (R v9 (R (R v332 (R (R v508 (R v329 (R (R (R (R (R v507 (R (R (R (R v341 (R (R v186 (R (R v601 (R v602 (R v600 (R v748 v749 796) 776) 285) 766) v281 807) 756) v282 827) 735) v283 847) v1692 78) v284 867) 74) v1696 79) v342 93) v173 887) v343 82) 75) 89) v678 897) 18) v489 83) 90) v121 122) v340 50) v410 28) v285 14) v413 94) v19 26) 87) 58) 30) v344 15) v1716 29) v59 23) v679 61) v1720 95) 31) (R v111 (R v8 (R (R (R (R v29 (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R v6 (R v0 (R (R (R (R (R (R (R (R v276 (R v143 (R (R v503 (R (R (R (R (R v672 (R v671 (R (R (R v498 (R (R (R (R (R (R (R v1612 v1613 19) v501 18) v1616 83) v59 23) v410 28) (R (R (R v10 (R v9 v419 90) 86) v53 22) v19 26) 82) v53 22) 116) (R v160 v6668 129) 147) v502 146) 31) 30) v121 122) v411 26) v412 2) v158 61) 58) v673 50) 34) 53) v666 3) v185 100) v125 191) v92 148) v48 164) v241 57) v26 54) 62) 42) v36 190) 184) v278 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v17 40) v14 108) 56) v94 46) v67 120) v118 92) 91) 36) 84) 20) v1727 51) v407 123) v345 60) 713) 692) 36) v92 148) v509 929) v241 57) v26 54) 62) 42) v36 190) v94 46) v118 92) 91) v492 27) v125 191) 184) v278 52) v17 40) v14 108) v16 55) v40 64) 63) v18 127) v67 120) 56) 32) v15 96) 59) v39 160) 62) 184) v278 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v17 40) v14 108) 56) v67 120
      have v686:= R v4 v414 63
      have v159:= R (R (R v3 (R (R (R v687 (R (R v29 (R (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R v111 (R (R (R (R v8 (R (R v687 (R (R (R (R (R v6 (R (R v182 (R (R (R v12 (R (R v209 (R (R v10 (R (R (R v11 v288 87) v681 23) (R v685 (R (R v1942 v514 58) v1944 41) 122) 59) 86) v516 22) 35) v38 34) 38) v23 106) v141 102) 110) (R v83 v243 16) 48) 42) v7972 170) v161 166) v210 176) v170 128) 126) v118 92) 91) v492 27) v686 47) v125 191) 36) v48 164) 184) v278 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v67 120) v17 40) v14 108) 56) (R (R (R v182 (R v6 (R (R (R v0 v147 126) v424 38) v531 62) 42) 48) v170 128) v200 110) 46) 126) v686 47) v18 127) 32) v15 96) v67 120
      have v692:= R v29 (R (R v111 (R (R (R v3 (R (R (R v4 (R (R (R (R v8 (R (R (R (R (R v0 (R (R (R (R v113 (R (R v95 v690 61) v36 190) 184) v274 30) v26 54) v94 46) 62) v17 40) v40 64) v16 55) v31 31) 27) v49 91) v159 43) v14 108) 63) v18 127) v67 120) 32) v15 96) v336 51) 36) v203 20) 56
      have v247:= R (R v3 (R (R (R v4 (R (R (R (R v8 (R (R v13 (R v29 (R (R (R (R (R (R v5 (R (R v692 (R (R (R v80 (R (R (R v127 (R (R v149 (R v652 (R (R v10 (R v9 (R v3237 v3238 18) 26) 22) v237 86) 82) 75) v246 111) 47) (R (R v3 (R (R (R v4 (R (R (R (R v8 (R v29 (R (R v5 (R v692 (R (R (R (R (R v677 v206 160) v40 64) v31 31) (R (R (R (R v9 v694 90) v521 26) v4414 60) v79 116) 28) v170 128) 126) 84) v203 20) 56) 27) v49 91) v159 43) v14 108) 63) v18 127) v67 120) 32) v15 96) 191) v239 59) 123) v694 90) v170 128) 126) v275 92) 84) v203 20) v204 60) v79 116) v40 64) v16 55) 56) 107) v31 31) 27) v49 91) v159 43) v14 108) 63) v18 127) v67 120) 32) v15 96
      have v698:= R v29 (R v0 (R (R (R (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R (R (R v8 (R (R v13 (R v292 (R v199 (R (R (R v455 v239 123) v267 43) (R (R (R v690 (R (R (R (R v105 (R (R v37 (R (R (R v347 (R v346 (R v6333 (R (R v398 v6649 271) (R v430 (R v540 (R v541 (R (R (R (R (R (R (R v934 (R (R (R (R v542 v365 806) v364 826) v532 93) v363 846) 78) v362 866) v173 887) v360 897) v158 53) v255 45) v181 29) 785) 765) 755) 734) 723) 713) 692) (R (R (R v6665 v6666 143) v2636 7) v180 16) 15) v695 11) 39) v285 14) 75) v2106 109) v187 103) v335 79) 30) v239 123) v2112 51) 111) 61) 59) 107) v31 31) 27) v49 91) v159 43) v125 191) 184) v247 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v17 40) v14 108) v94 46) v67 120) v26 54) 62) 56
      have v355:= R v29 (R (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R (R (R (R (R (R (R v8 (R (R v13 (R v111 (R v6 (R v0 (R (R (R v698 (R (R (R v697 (R v149 (R (R v354 (R (R v518 (R (R (R (R (R v3 (R (R (R v4 (R v698 (R (R v697 (R v13 (R v29 (R (R (R v0 (R (R (R (R (R v8 (R (R (R (R v518 (R (R v149 (R (R v9 (R (R v75 (R (R v5 (R (R v652 (R v517 (R (R (R (R v10 (R (R (R v262 (R v41 v580 184) 150) v296 54) v53 30) 22) v352 6) v2141 18) v419 86) 16) 82) v274 30) 84) v39 160) 184) v157 92) 90) v659 26) 75) v696 116) 128) v519 48) v520 59) v31 31) 27) v49 91) v16 55) v40 64) v247 52) 62) v17 40) v14 108) 56) 107) 123) v246 111) 47) 63) v18 127) v67 120) 32) v15 96) v159 43) (R (R (R v143 (R v184 (R v114 (R v353 (R (R (R (R (R (R (R v242 (R v439 v369 57) 61) v503 53) v420 51) v699 58) v2180 3) v515 50) v412 2) 19) 30) 35) 34) v140 28) v700 100) 20) v696 116) 128) v695 11) 61) v519 48) 75) 123) v520 59) v246 111) 47) v26 54) v94 46) 62) 42) 36) 107) v31 31) 27) v49 91) v159 43) v39 160) v36 190) v125 191) v2215 155) v48 164) 184) v247 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v67 120) v17 40) v14 108) 56
      have v702:= R v518 v246 111
      have v706:= R v355 (R (R (R (R v3 (R (R (R v4 (R (R (R (R v8 (R (R v13 (R v29 (R (R (R (R (R v292 (R v702 v519 48) 47) (R v355 (R (R (R v9 (R (R (R (R (R (R (R v8 (R (R v3 (R (R (R v4 (R (R v102 v239 123) v496 60) 63) v18 127) v67 120) 32) v15 96) 27) v49 91) v159 43) v14 108) v170 128) v275 92) v138 122) 90) (R v355 (R v29 (R (R (R (R (R v3 (R (R v4 (R (R (R (R v75 (R (R (R (R (R v8 (R (R v111 (R v6 (R (R v114 (R (R v10 (R (R v12 (R (R v2513 v2514 118) v141 110) 102) v139 38) 86) v248 22) 30) v521 28) 42) 36) v31 31) 27) v49 91) v159 43) v39 160) v48 164) 184) v247 52) v16 55) v40 64) 63) v18 127) 32) v15 96) v67 120) v17 40) v14 108) 56) 126) 26) v185 100) 126) 59) v17 40) v40 64) v16 55) 56) 107) v31 31) 27) v49 91) v159 43) v14 108) 63) v18 127) v67 120) 32) v15 96) v247 52) v170 128) 126
      have v20:= R (R (R v3 (R v29 (R (R (R (R (R v4 (R (R (R (R v13 (R (R v8 (R (R (R v75 (R (R v355 (R (R (R v5 (R (R v57 (R (R (R v355 (R (R (R v13 (R (R (R v3 (R (R (R v4 (R (R v8 (R (R v29 (R (R (R (R (R v75 (R (R (R v5 (R (R v57 (R (R (R v37 (R (R v111 (R v104 (R (R (R (R (R v332 (R v114 (R (R (R (R v292 (R v199 (R v704 (R (R (R (R (R v703 (R v250 v2512 2) 50) v522 45) v2302 53) v2304 29) v2306 57) 37) 61) 59) v125 191) v705 167) (R v902 v140 28) 3) 30) 18) v356 7) v180 15) v169 14) v420 51) 19) 36) v92 148) 39) v334 103) v243 48) 16) v140 28) 20) v706 84) v39 160) 184) v247 52) v16 55) v17 40) v40 64) 56) v31 31) 27) v49 91) 63) v18 127) v67 120) 32) v15 96) v14 108) 107) v159 43) v170 128) 126) v702 47) v243 48) 16) v140 28) 20) v706 84) v170 128) 126) v39 160) 184) v247 52) v31 31) 27) v49 91) 107) v159 43) v16 55) v40 64) 63) v18 127) v67 120) v17 40) v14 108) 56) 32) v15 96) (R (R v6 (R v73 v61 36) 42) v2392 108) 44
      have v887:= R (R (R v720 (R v289 v2517 123) 108) v121 122) v721 60
      have v368:= R (R v6 (R (R v34 (R v27 (R v712 v131 2) 11) 10) v189 14) 42) v20 76
      have v435:= R (R v354 (R v199 (R v13 (R v520 v191 108) 107) 47) 59) v671 43
      have v544:= R v0 (R (R (R v6 (R (R v56 (R (R v0 (R v1 (R v144 (R (R (R v5 v569 84) (R (R (R (R (R (R v746 (R v10 (R v11 (R (R (R (R (R (R (R (R v34 (R v431 (R v95 (R (R (R (R (R v297 (R v8034 (R (R v160 (R v701 v2276 53) 129) v528 3) 21) 7) (R (R v439 v6286 51) v537 3) 19) v2658 53) v745 57) v131 2) 54) 58) 10) v368 61) v151 55) v59 31) v53 30) v101 190) v2670 151) v24 140) 23) 22) 160) v28 87) v44 86) v52 28) v432 50) v433 51) 20) v7 16) 32) 120) 62) v61 44) 36) v79 116) 42) v20 76) v300 46) 62
      have v750:= R v435 v368 61
      have v303:= R (R v1 (R v6 (R (R v544 (R (R v93 (R (R v1 (R v544 (R v93 (R (R (R (R v6 (R (R (R (R (R (R v56 (R v3 (R v5 (R v10 (R v11 (R (R (R (R (R (R (R v746 (R (R (R (R (R (R (R v37 (R (R v217 (R v9 (R (R (R v435 (R (R (R v754 (R (R v212 v272 78) v547 109) 110) (R (R v5670 v5671 125) v527 94) 93) v138 122) 61) v302 79) v437 109) 90) 111) v74 127) 103) (R v776 v605 102) 118) v168 26) v543 39) v206 191) v2759 166) v24 140) 160) v151 55) v59 31) v43 6) v52 28) v7 16) v61 44) 23) 22) 20) 32) 36) v28 87) v44 86) v35 84) v30 96) (R v1 (R v544 (R v93 (R (R v6 (R (R (R (R (R v56 (R v3 (R v5 (R v10 (R v11 (R (R (R (R (R (R (R (R (R v436 (R (R (R (R v750 v74 127) v206 191) v24 140) v543 39) 160) v151 55) v59 31) v43 6) v52 28) v432 50) v433 51) v7 16) v61 44) 23) 22) 20) 32) 36) v28 87) v44 86) v35 84) v30 96) 42) v79 116) 38) 126) 120) 62) 42) v20 76) v79 116) v438 128) 38) 126) 120) (R (R (R (R (R (R (R (R (R (R v56 (R v45 (R v549 (R v3 (R v5 (R v10 (R v11 (R (R (R (R (R (R (R (R (R v436 (R (R v13 (R (R (R (R (R (R v27 (R v331 (R (R (R (R v6 (R (R v127 (R v338 v206 160) 191) (R v127 (R (R (R (R v196 v6662 136) (R v34 (R v27 (R (R (R v250 v131 2) v2735 3) v357 15) 11) 10) 7) v756 140) v2804 29) 191) 30) 42) v7 16) v20 76) v2813 59) 35) 11) v757 100) v414 47) v74 127) v146 164) v24 140) 43) v543 39) 160) v151 55) v59 31) v43 6) v52 28) v7 16) v732 107) v81 40) v61 44) 23) 22) 20) 32) 111) 108) 36) v28 87) v44 86) v35 84) v30 96) v2844 45) v2846 14) v2848 34) v200 110) (R v6 (R (R (R (R v0 (R v12 (R v908 v605 118) 102) 126) v424 38) v842 110) v531 62) 42) 48) 46) 38) v438 128) 126) v79 116) 42) 120) v20 76
      have v423:= R v13 (R v733 (R v105 v732 108) 111) 107
      have v488:= R v298 v122 108
      have v64:= R v6 (R (R v89 v61 36) v793 108) 42
      have v304:= R v1 (R v144 (R v390 v52 20) 32) 120
      have v319:= R v13 (R v836 v191 108) 107
      have v758:= R v171 (R v650 v146 160) 164
      have v762:= R v8 (R (R v57 (R v144 (R (R (R v0 (R v1 (R (R (R (R v6 (R (R (R v34 (R (R v27 (R (R (R (R (R (R v13 (R (R v423 (R (R (R (R v149 (R v759 v246 47) 111) v239 59) v191 108) v305 61) 123) v65 127) 107) v193 75) v530 15) v856 3) v131 2) v198 43) 11) v189 14) 10) v206 191) v24 140) 42) v7 16) v20 76) v64 44) 120) 62) v304 28) v31 31) 32) 160) v31 31) 27
      have v766:= R (R (R v6 (R (R v9 (R v168 v765 140) 26) v207 90) 42) v7 16) v20 76
      have v51:= R (R v1 (R (R (R v144 (R v5 (R (R v1 (R (R v6 (R v0 (R (R (R (R (R v144 (R (R v762 (R (R (R v1 (R (R (R v144 (R (R (R (R (R v56 (R (R (R v0 (R v1 (R (R (R v144 (R (R (R v6 (R (R v42 (R (R (R (R v34 (R (R v27 (R (R (R v6 (R (R v0 (R v1 (R (R (R (R v66 (R v95 (R (R (R (R v712 (R (R v4179 (R v13 v325 43) 35) (R (R v80 v116 123) v191 108) 107) 51) v461 34) v340 50) v462 60) 61) 58) v303 52) v64 44) v69 128) 120) 62) v131 2) 42) v709 54) v171 38) 11) v189 14) 10) v101 190) v146 164) v24 140) 160) (R v0 (R v1 (R v144 v843 32) 120) 62) 30) 42) v303 52) v7 16) 32) v20 76) v64 44) 120) 62) v219 96) v304 28) 36) v488 100) (R (R (R v42 (R (R (R v27 (R (R v319 (R (R v50 (R (R v6 (R v1 (R v144 (R (R (R v34 (R (R v27 (R (R v0 (R (R (R (R (R v95 (R (R (R v338 (R (R v11 (R v318 (R v128 v86 40) 39) 87) v59 23) 31) v539 164) v101 160) 190) v305 61) v308 3) v357 15) v303 52) 62) v189 14) 11) v131 2) 10) v64 44) v7 16) 32) 120) 42) v20 76) 36) v854 54) 43) v171 38) 11) v146 164) v24 140) 160) (R v144 (R (R (R v0 (R v1 (R (R (R (R (R v10 (R v550 v758 38) 86) v53 22) v303 52) v7 16) v64 44) 120) 62) v219 96) v304 28) 32) 30) v119 100) 116) v303 52) v7 16) 32) v20 76) v64 44) 120) v219 96) v304 28) 91) v7 16) 32) v219 96) v304 28) v588 46) (R (R (R v0 (R v1 (R (R v144 (R (R v762 v766 91) v7 16) 32) v64 44) 120) 62) v219 96) v304 28) 92) 62) 42) (R v93 (R (R (R v758 v303 52) v7 16) v64 44) 38) 126) 120) v52 28) 20) 32) (R v583 v122 108) 100) v219 96) 120) v569 84
      have v883:= R v51 (R (R v238 v36 184) v604 55) 56
      have v881:= R v390 v339 20
      have v752:= R v56 v119 116
      have v229:= R v0 (R v6 (R (R (R v0 (R v51 (R (R v120 (R (R (R (R (R v6 (R (R v0 (R v51 (R (R (R (R (R (R v6 (R v50 (R (R (R v238 (R (R (R (R (R v143 (R (R v10 (R (R v66 (R v95 (R (R (R v603 (R v34 (R (R (R v8 v319 91) v256 27) v276 43) 28) 11) v158 53) v461 10) 61) 58) v53 30) 22) v550 86) 34) v171 38) v48 164) v97 140) v241 57) 184) v883 190) v55 40) 36) 42) v604 55) v64 44) v7 16) v20 76) v26 54) 56) 62) (R (R (R (R v5 (R v89 (R (R (R (R (R v238 (R (R (R v110 v119 116) v69 128) (R (R (R (R (R v57 (R (R v34 (R v27 (R v104 (R v242 (R (R (R v305 v551 3) v131 2) v344 15) 61) 19) 11) 10) v189 14) 31) v121 58) v92 148) v97 140) v39 160) 122) 184) v883 190) v5557 60) v55 40) v52 28) 36) 20) (R v752 v5511 36) 96) v122 108) v185 84) 100) 42) v604 55) v64 44) v7 16) v20 76) 32) v26 54) 56) 62) (R v51 v881 56) 52) v588 46) 42) 62
      have v324:= R (R v0 (R v51 (R (R v392 (R (R (R (R v56 (R v5 (R (R v391 (R (R (R (R v205 v669 31) v274 30) (R v0 (R (R v51 (R (R v392 (R (R v56 (R (R v391 (R (R (R (R (R (R v6 (R (R (R (R (R (R (R (R (R v66 (R v95 (R (R (R (R v368 (R v8 (R v289 (R v13 (R (R (R v127 v414 47) v383 59) v5616 31) 43) 123) 91) 28) v887 107) v121 122) (R (R v0 (R v51 (R (R (R v315 (R (R (R v95 v368 61) v101 190) v24 140) 160) v256 28) v31 31) 56) 62) v7 16) 27) 61) 58) (R v51 (R (R (R (R v750 v5609 31) v5611 28) v7 16) v16 55) 56) 30) v70 128) v94 46) v7 16) v18 127) v16 55) (R (R v50 (R (R v789 v648 116) v265 36) 100) v265 36) 60) v61 44) 42) v408 50) v336 51) v36 190) v125 191) v97 140) 184) v55 40) 36) v79 116) 32) v26 54) 56) v229 120) 62) 96) v39 160) 184) v55 40) 84) 36) v339 20) v26 54) v7 16) 32) v79 116) 56) 62) v229 120
      have v359:= R (R (R (R v0 (R v51 (R v347 (R v346 (R v6 (R v3 (R (R (R v124 (R (R (R v51 (R v0 (R (R (R (R v3 (R (R (R v124 (R (R (R v6 (R v301 (R (R (R v46 (R (R v5 (R v10 (R (R v145 (R (R v11 (R (R (R v201 (R (R v5674 (R v8 (R (R v546 v780 109) v7373 78) 91) 110) v888 27) 102) v38 34) v43 6) 23) v55 40) 38) v416 118) 22) 20) v78 87) 36) v54 86) v82 84) 95) 42) v70 128) v161 166) 184) v26 54) v16 55) 96) v324 52) v94 46) v229 120) 62) 56) (R (R v66 (R (R v95 (R (R (R (R v9 (R (R (R (R (R (R v10 (R (R (R (R (R v478 (R v949 v947 724) 270) (R (R v430 (R (R v540 (R (R v541 (R (R v542 (R (R v365 (R (R v364 (R v363 (R v362 (R (R v341 (R (R v46 (R v51 (R v10 (R (R v124 (R v3 (R (R (R v145 (R v11 (R v326 v889 7) 23) 38) v78 87) v55 40) 96) 184) v16 55) 22) 56) 36) (R (R v341 v552 14) v786 15) 16) 15) v743 79) 109) 866) 846) v186 735) 826) v216 756) 806) v190 776) 785) v535 786) 765) v281 807) 755) v282 827) 734) v283 847) (R (R (R (R (R (R (R v676 v504 142) v2886 30) v760 10) v2907 46) v761 6) v552 16) v763 78) 14) v284 867) 22) v173 887) v783 78) v784 93) v890 86) v360 897) 90) v158 53) v181 29) v411 26) 61) v891 45) 58) v892 30) 94) v36 190) 184) v26 54) v16 55) 96) 42) 713) 692) 56) 62) v94 46) v229 120) v324 52
      have v606:= R v0 (R v51 (R (R (R (R v359 (R (R v6 (R (R v124 (R (R (R (R v66 (R v95 (R v46 (R (R v6 (R (R (R (R v51 (R (R (R (R v124 (R (R (R (R (R (R (R (R (R (R (R v102 (R (R v58 (R (R (R (R v6 (R (R (R v143 (R (R (R v13 (R v34 (R (R v8 v256 27) v116 91) 28) 107) v461 10) v276 43) 34) v7 16) v61 44) 42) v20 76) (R (R (R v5 (R v292 (R (R (R (R v34 (R v368 (R v104 (R (R v305 v894 3) v131 2) 19) 51) 10) v189 14) v344 15) v52 28) 31) 20) v5812 59) v185 84) 100) v597 47) 111) (R v4 (R v767 v243 16) 63) 48) 123) (R v6 (R (R (R (R v13 v276 43) v122 100) v191 107) v61 44) 42) 108) v61 44) v55 40) v7 16) v20 76) v18 127) v97 140) v210 176) v92 148) v48 164) 184) v16 55) v26 54) v70 128) 56) v462 60) v340 50) v121 122) 42) v158 53) 36) 61) 58) (R v0 (R v359 (R v280 v53 22) 32) 62) 30) v241 57) v36 190) 184) v16 55) 42) v26 54) 32) v324 52) v94 46) v229 120) 56) 62
      have v898:= R (R v6 (R (R (R v222 v319 11) v897 10) v264 43) 42) v20 76
      have v476:= R v0 (R v51 (R (R v6 (R (R (R (R v359 (R (R (R (R v124 (R (R (R (R (R (R (R (R (R v42 (R v66 (R v95 (R v8 (R (R (R v5 (R (R v50 (R (R (R (R v143 (R (R v603 v461 10) v319 11) 34) v276 43) v61 44) v55 40) 36) v185 100) 84) v158 53) v52 20) 91) 61) 58) 28) v517 27) (R (R v51 (R v0 (R (R (R (R v359 (R (R (R v124 (R (R (R (R (R (R (R v6 (R (R (R (R (R v9 (R (R v50 (R v56 (R (R v5 (R (R (R v273 (R v104 (R v8 (R (R (R v34 (R (R v9 (R (R v6 (R v34 (R v27 (R (R (R (R v299 (R v250 (R (R (R v423 v716 75) v357 43) v470 123) 15) 122) v551 3) v254 74) v131 2) 11) 10) 42) v20 76) 90) (R (R (R v507 (R v242 v121 58) 122) v255 61) v254 74) 45) 10) v898 44) v343 82) 91) 19) 18) v333 27) v52 28) 20) v185 84) 116) 100) (R v0 (R v359 (R (R v10 (R (R v9 (R (R v51 (R (R (R (R (R v6 (R (R v124 (R (R (R (R (R (R (R (R (R (R v242 (R v435 (R (R (R (R (R v8 (R v34 (R v27 (R v319 (R (R (R (R (R v5 v332 20) (R (R (R v501 v502 146) v790 2) v337 82) 18) (R (R v9 (R (R (R v10 (R v299 v419 82) 86) v413 94) v53 22) 90) v19 26) 84) v308 3) v254 74) 43) 11) 10) 91) v410 28) v31 27) v121 122) v340 50) 31) 58) (R (R v6 (R (R (R v51 (R (R (R v124 (R (R (R (R v274 (R (R v57 (R (R v34 (R v27 (R (R v8 (R (R v305 (R v319 v308 43) 3) v131 2) 91) v344 15) 11) 10) v333 27) 31) v52 28) 20) v7 16) v39 160) v97 140) 184) v16 55) v26 54) 56) v285 14) v61 44) 42) v20 76) 61) v61 44) v7 16) v20 76) v18 127) v125 191) v97 140) v92 148) v36 190) 184) v16 55) 42) v26 54) v324 52) v94 46) v229 120) 56) v606 96) 90) v19 26) 86) v53 22) 32) 62) 36) 90) v413 94) v5984 29) v19 26) v285 14) 42) v7 16) v20 76) v39 160) v36 190) v97 140) v92 148) 184) v16 55) v26 54) 32) v324 52) v94 46) v229 120) 62) 56) v606 96) 30) v606 96) v241 57) v48 164) v97 140) v36 190) v39 160) 184) v26 54) v16 55) v7 16) 32) v324 52) v94 46) v229 120) 42) v20 76) 56) 62
      have v904:= R v476 (R v0 (R v51 (R (R v6 (R (R (R v5 (R (R (R (R v56 (R v9 (R v8 (R v3 (R (R (R (R v168 (R v517 v24 160) 140) v7 16) v19 30) v61 44) 32) 27) 26) 36) v386 96) v316 91) v373 90) 84) v339 20) v79 116) 42) v20 76) 56) 62) 92
      have v906:= R v476 (R v0 (R v51 (R (R (R (R v6 (R (R (R (R (R v9 (R v8 (R v5 (R (R (R (R v124 (R (R (R (R (R (R v104 v828 28) (R (R (R v273 (R (R v439 v838 50) v420 51) 18) v839 2) v902 3) 19) v241 57) v503 53) v92 148) v36 190) 184) v94 46) v30 120) v411 58) 20) 27) 26) v386 84) v172 91) v404 90) v903 28) 42) v904 52) v16 55) v26 54) 56) 62) 92
      have v396:= R v51 (R (R v6 (R v0 (R v476 (R (R (R (R (R v3 (R (R (R (R (R v476 (R (R v3 (R (R v51 (R (R (R v0 (R v6 (R (R v8 (R (R v333 (R (R (R v27 (R v34 (R (R (R (R (R (R (R v435 v305 61) v65 127) v131 2) v856 3) v530 15) v189 14) v279 43) 10) 11) v206 191) v24 140) 160) v31 31) 27) v766 91) 42) 62) v16 55) v7 16) 56) v208 28) 32) v906 96) 92) v20 76) (R (R (R (R (R (R v188 (R v13 (R v124 (R (R (R v423 (R v222 (R (R (R v8 v449 27) v6198 79) v898 91) 11) 75) v97 140) v6204 123) 184) 107) 116) v64 120) v897 10) v264 43) v61 36) v793 108) 44) v208 28) v7 16) 32) v906 96) v26 54) v16 55) v904 52) 92) 62) 42) v20 76) 56
      have v614:= R v75 (R v124 (R v351 v137 38) 54) 40
      have v397:= R (R v56 (R v51 (R (R (R v5 (R (R v392 (R (R v396 (R (R (R (R v147 (R v10 (R (R v11 (R (R (R (R v177 (R v113 (R v548 v63 7) 184) 39) v43 6) v166 54) v554 119) 23) v18 127) 22) 38) v167 87) v35 120) v237 86) 126) v7 16) 32) v16 55) 84) v339 20) v55 40) 56) 36) v79 116
      have v616:= R (R v396 (R v51 (R v6 (R v3 (R (R (R (R v10 (R (R (R v614 (R (R (R v46 (R v145 (R (R (R (R (R v171 (R (R (R v45 (R v6390 (R (R v940 v320 47) v33 16) 111) 48) v122 108) v350 110) 100) v43 6) v38 34) v61 44) v55 40) 38) 36) v48 164) v161 166) 184) v120 120) v166 54) 22) v54 86) v16 55) v941 128) 96) 42) 56) 126) v397 52
      have v943:= R v51 (R v616 (R (R v396 (R v93 (R (R (R (R (R (R v5 (R v10 (R v11 (R v177 (R (R (R v436 (R (R v886 v63 7) v400 40) 160) v43 6) v52 28) 39) 23) 22) 20) v6466 119) v28 87) v44 86) v35 84) v30 96) 38) 126) v7 16) 32) 56
      have v90:= R (R v8 (R (R v616 (R (R (R v51 (R (R (R v614 (R (R v333 (R (R v51 (R v46 (R (R (R (R v5 (R v11 v888 23) 20) v55 40) v78 87) v82 84) 36) 56) v397 52) 96) v39 160) 184) v16 55) v397 52) 56) v7 16) v256 28) 32) v943 120) 27) (R (R v396 (R v51 (R (R v6 (R v616 (R (R (R (R v614 (R (R (R (R v46 (R v147 (R (R (R (R v139 (R (R (R (R v9 (R (R (R v5 (R (R v396 (R (R (R (R v6 (R (R (R (R v42 (R (R v34 (R v221 (R (R (R v507 v343 82) v254 74) v658 94) 18) 10) v168 26) 30) v92 148) v97 140) v39 160) 42) v397 52) v7 16) v138 122) 126) v52 28) 20) v20 76) (R (R (R (R v10 (R (R (R v201 (R (R v45 v200 110) v533 128) 46) v43 6) v96 54) 22) v6516 102) v617 48) v54 86) 96) 90) v122 108) v185 84) v168 26) 100) v38 34) v61 44) v55 40) 38) 36) v48 164) v161 166) v97 140) 184) v943 120) v16 55) v7 16) 32) 42) v20 76) 56) 126) v397 52) 91
      have v651:= R (R v5 (R (R v56 v249 36) v231 116) 20) v35 84
      have v328:= R (R v4 (R (R (R (R v144 (R (R v1 (R v0 (R (R v4 (R (R (R v5 (R v10 (R (R v311 (R (R (R v431 (R (R (R (R (R v6 (R (R (R (R v13 (R v8 v198 27) 43) v495 91) v887 107) v121 122) 42) v79 116) v20 76) v64 44) v192 128) 58) v101 190) v24 140) 160) v52 28) 22) 20) v44 86) v35 84) 127) v90 63) 62) 120) v7 16) 32) (R v1 v651 120) 60) v219 96) (R v392 (R v18 v881 120) 32) 56) 127) v90 63
      have v234:= R (R v0 (R (R v4 (R v3 (R (R (R v1 (R (R (R v11 (R v46 (R (R v136 (R v145 (R (R (R v10 (R (R v124 v326 184) v63 7) 22) v55 40) v401 55) 38) 39) v54 86) 36) 23) v78 87) v26 54) 56) v120 120) v327 16) 96) 127) v90 63) 62) v328 52
      have v641:= R (R v4 (R v234 v485 32) 127) v90 63
      have v642:= R v128 v488 100
      have v661:= R (R v4 (R (R (R v234 (R (R v18 (R (R v65 (R v74 (R (R (R (R v4 (R v234 (R v18 (R v74 (R v65 (R (R (R v56 (R (R v642 (R (R v4 (R v234 (R v18 (R v0 (R (R (R v4 (R v65 (R v234 (R v18 (R v74 (R v56 (R (R (R (R v642 (R (R (R v4 (R v234 (R v18 (R (R (R (R (R v42 v640 28) v35 84) (R v234 (R v0 (R v1 v843 120) 62) 32) 30) v146 160) v7 16) 120) 32) 127) v90 63) v641 96) 164) v328 52) v64 44) v86 40) 36) 39) 120) 32) 43) 127) v90 63) (R (R v74 (R v56 (R (R v65 (R (R (R (R (R (R (R (R (R v238 (R v8 (R (R (R (R v11 (R (R (R v491 (R (R (R v329 (R v489 (R v640 v643 84) 28) 83) (R v13 (R v3149 v441 11) 43) 75) v490 79) 111) (R (R v491 v115 123) v259 111) 107) v1115 95) 87) v91 123) v236 23) v1120 119) 91) 55) v198 27) v48 184) v148 148) v156 140) v328 52) v20 76) v64 44) v192 128) 43) v86 40) 36) 39) v26 54) 56) 62) 120) 32) 127) v90 63) 164) v86 40) 36) v328 52) v64 44) 43) 39) 120) 32) 127) v90 63) (R (R (R v5 (R v50 (R (R (R (R (R (R (R v751 (R v184 v148 164) 148) v463 52) v119 100) (R v128 (R (R (R v57 (R (R v27 (R (R v8 (R (R (R v329 (R v358 v713 87) 83) v596 95) v91 123) 91) v441 75) 11) v198 27) 31) v156 140) v146 160) 164) 19) v84 35) v86 40) v52 28) 36) 20) v119 100) v112 84) 116) v641 96) 39) 43) v64 44) 120) v7 16) 32) v328 52) v20 76) 127) v90 63
      have v348:= R (R v4 (R v3 (R (R v10 (R (R v11 (R (R v1 (R (R (R (R v136 (R v145 (R (R (R v41 v326 184) v137 40) v63 7) 38) 39) v327 16) v72 52) v166 54) 56) v120 120) 23) v78 87) 22) v54 86) 96) 127) v90 63
      have v653:= R (R v331 v488 100) v156 164
      have v657:= R v6 (R v18 (R v93 (R (R v56 (R (R v65 (R v74 (R (R (R (R (R v6 (R v18 (R (R v65 (R (R (R (R (R (R v9 (R v8 (R (R v495 v651 60) v138 122) 91) 90) v198 27) v168 26) v7 16) v20 76) v64 44) 43) v79 116) 120) 42) v653 140) v64 44) v421 40) v84 35) 39) 43) v38 34) 36) v79 116) 38) 120) 42
      have v277:= R (R (R v4 (R v661 (R v348 (R (R (R v18 (R v74 (R v93 (R (R v65 (R (R (R (R v6 (R v56 (R (R (R v209 (R (R (R (R (R v9 (R v8 (R (R (R v495 (R (R v27 (R (R (R (R v57 (R (R v329 v596 95) v358 83) 31) v28 87) v35 84) v441 75) 11) v389 28) 60) v91 123) v138 122) 91) 90) v198 27) v168 26) v156 140) v146 160) 164) v38 34) v84 35) 36) 42) v7 16) v20 76) v64 44) 43) v421 40) 38) 39) 120) v485 96) v657 52) 32) 126) 127) v90 63) (R (R v4 (R v661 (R v348 (R (R (R v18 (R v93 (R (R (R (R v6 (R (R (R v5 (R v171 (R (R (R (R (R v42 (R v34 (R v273 (R (R (R v9 (R (R (R v299 v343 82) v658 94) v138 122) 90) v254 74) v168 26) 18) 10) 30) v148 148) v156 140) v146 160) v52 28) 164) 20) v119 100) v112 84) 42) v7 16) v20 76) v64 44) 38) 120) v485 96) v657 52) 32) 126) 127) v90 63) 116
      have v707:= R v348 (R (R v4 (R v18 (R (R v277 (R v348 (R (R (R v0 (R (R v4 (R v65 (R v279 (R (R (R v271 v311 22) (R (R v348 (R (R v277 (R (R (R v4 (R v65 (R v279 (R (R v0 (R (R (R v9 (R v8 (R (R v338 (R v330 v150 23) 31) v19 30) 27) 26) v172 91) v404 90) 62) v24 160) 140) 43) 127) v90 63) v208 28) 92) v7 16) 32) v20 76) 96) v24 160) 140) 43) 127) v90 63) 62) v7 16) v208 28) 32) 92) v20 76) 120) 127) v90 63) 32
      have v218:= R (R (R v4 (R v277 (R (R (R v3 (R (R (R (R (R (R v65 (R v8 (R v5 (R v279 v670 140) 20) 27) 43) v386 84) v172 91) v903 28) v327 16) (R (R v1 (R v3 (R v277 (R (R v5 v386 84) v339 20) 92) 96) 56) v120 120) 52) 96) v18 32) (R v707 (R v277 (R (R v4 (R (R v6 (R (R (R v93 (R v74 (R v65 (R (R v120 (R (R (R v279 (R (R v171 (R (R v89 v668 36) v122 108) 100) v156 164) 140) v208 28) v7 16) 32) v421 40) 43) 39) 38) (R (R (R v707 (R v277 (R (R v4 (R v6 (R (R v93 (R v74 (R v65 (R v56 (R (R (R (R (R v3 (R (R (R v279 v653 140) v208 28) v7 16) 32) v72 96) v84 35) v38 34) v421 40) 36) 43) 39) 38) v79 116) 42) 127) v90 63) 92) 126) v20 76) v64 44) 52) v64 44) 42) v20 76) 127) v90 63) 92) 126) 120) 92) 127) v90 63) v20 76
      have v428:= R v723 (R v360 (R (R (R (R v678 v509 929) v910 57) v6507 51) v722 50) 53) 907
      have v724:= R v186 (R v365 (R v216 (R v364 (R v190 (R v363 (R v535 (R v362 v2539 45) 29) 866) 786) 846) 776) 826) 756
      have v538:= R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v725 (R v427 (R (R (R (R (R (R (R (R (R (R (R v738 (R v427 (R v430 (R v736 v737 29) 755) 15) 734) v186 735) v216 756) v190 776) v361 786) (R v425 v532 78) 93) v186 735) v216 756) v190 776) v361 786) (R v724 v532 93) 806) 735) 78) v726 736) v727 757) v728 777) v729 797) v281 807) v282 827) v283 847) v284 867) v173 887) v428 897) (R (R (R (R (R (R (R (R v738 (R v425 (R v427 (R v430 (R (R v736 v536 93) v742 29) 755) 79) 14) 734) v186 735) v216 756) v190 776) v361 786) (R v425 v724 735) 806) v731 78) v536 93) 79) v281 807) v282 827) v283 847) v284 867) v173 887) v428 897
      have v771:= R v93 (R (R v50 v752 100) v81 36) 38
      have v769:= R v8 (R v218 (R (R v1 (R (R (R v198 (R (R (R (R (R v353 v87 19) v440 31) v1223 155) v267 59) v60 11) 140) v20 76) v64 44) 120) v40 56) 64) 27
      have v370:= R v6 (R v46 (R (R v218 (R (R (R (R (R (R v1 (R v10 (R v11 (R (R (R (R (R (R v165 (R v0 (R v145 (R (R (R (R v171 v757 100) v768 110) v48 164) v161 166) 38) 126) 184) v166 54) v306 48) v253 62) v55 40) v401 55) 23) 22) 56) v72 52) v78 87) v54 86) v30 120) v307 128) 64) v61 44) 36) 42
      have v773:= R (R (R v3 (R v218 (R (R v1 (R (R v5 (R (R (R v10 (R (R (R v6 (R v46 (R (R v168 (R (R v252 v24 160) v248 30) 140) v61 44) 36) 42) v7 16) v772 31) 22) v44 86) v52 28) 20) v35 84) 120) v40 56) 64) 32) v370 96) v20 76
      have v557:= R v46 (R v136 (R (R (R (R (R (R v1 (R v10 (R v11 (R (R (R (R (R v165 (R v145 v326 38) 184) v166 54) v63 7) v236 55) v327 16) 23) 22) 56) v72 52) v78 87) v54 86) v30 120) v86 40) 39) 36
      have v775:= R (R (R v3 (R v18 (R (R v5 (R (R (R v65 (R v6 (R v46 (R (R (R (R (R (R (R (R v27 (R v34 (R (R (R (R (R v6 (R (R v27 (R v34 (R (R (R v429 v538 714) v131 2) (R (R (R (R (R v13 (R v423 (R v8 v2485 91) 123) 107) v716 75) v530 27) v357 43) v20 76) 15) 10) 11) v189 14) 42) v20 76) (R v429 (R (R v744 v2652 78) v2654 93) 714) 109) v131 2) v308 3) 10) 11) v281 807) v282 827) v283 847) v284 867) v173 887) v428 897) v61 44) 36) 42) 43) v7 16) v52 28) 20) v35 84) 120) 32) v557 96) v20 76
      have v779:= R v46 (R v218 (R (R (R v4 (R v136 (R (R (R v3 (R (R v18 (R (R (R (R v5 (R v10 (R v11 (R (R (R v775 (R (R v556 (R (R (R v215 (R v232 (R v0 (R (R (R (R v372 (R v8 (R (R (R v491 (R (R v220 v558 116) v770 108) 111) v91 123) v3123 95) 91) 31) v774 27) v309 60) v555 119) 62) 110) 118) v93 126) v43 38) 6) v24 160) 140) v63 7) v52 28) 23) 22) 20) v28 87) v44 86) v35 84) 120) v7 16) 32) v557 96) v86 40) 39) 127) (R v6 (R v46 (R (R v218 (R (R v3 (R (R (R (R v0 (R v1 (R v93 (R (R (R (R v10 (R v11 (R (R (R (R v218 (R (R v3 (R (R v1 (R (R v11 (R (R (R v0 (R v93 (R (R v10 (R (R (R (R (R v46 (R (R v9 (R (R v110 (R (R v13 (R (R (R v218 (R (R v3 (R (R v0 (R (R v1 (R (R (R v9 (R (R (R v5 (R (R (R (R v11 (R v769 (R (R (R v6 (R v46 (R (R (R (R (R (R (R (R v27 (R (R v34 (R (R (R (R (R v429 (R v299 (R v538 (R v744 v714 78) 109) 94) 714) v254 74) v131 2) v308 3) v189 14) 10) v357 15) 11) v281 807) v282 827) v283 847) v284 867) v173 887) v428 897) v61 44) 36) 42) v7 16) (R (R v526 v527 94) v342 89) 93) 91) 23) v28 87) v52 28) v20 76) 20) v138 122) (R v5 (R v7560 v343 18) 20) 82) 90) v44 86) v35 84) 120) v40 56) 126) v77 62) 32) v370 96) 64) (R (R v556 (R v493 (R (R v371 (R v217 (R (R (R (R v754 v302 79) v437 109) v770 110) v555 118) 111) 119) v63 39) 103) 7) v3008 167) 140) v414 47) 43) v191 107) 108) v138 122) 90) v307 128) 36) v7 16) v3022 60) v771 40) v43 6) 22) v44 86) 38) 126) v77 62) v151 55) 23) v28 87) 120) v40 56) 32) v370 96) 64) (R (R (R (R v171 (R v177 (R v293 v63 7) 39) 164) v3058 119) v119 100) v79 52) 116) v773 26) v43 6) 23) 22) v28 87) v44 86) v771 40) 38) 120) 126) v40 56) v77 62) v7 16) 32) v370 96) 64) v61 44) 36) 42) 63) v307 128) 64) 36
      exact finish (R v46 (R v779 (R (R v779 (R v46 (R v218 (R (R v4 (R (R (R v3 (R v9 (R (R (R (R (R (R (R (R v0 (R v1 (R v8 (R v5 (R v93 (R (R v11 (R (R (R (R v13 (R (R (R (R v45 (R v37 (R (R (R (R v778 (R v777 (R v776 v3158 166) 118) 151) v200 46) v141 102) v3164 119) 39) 110) v334 103) v191 108) (R (R (R (R v751 (R v171 v148 164) 148) v119 100) v79 52) v64 44) 116) 107) v87 19) v769 43) v151 55) 23) v28 87) 38) 20) 27) 120) 126) v373 84) v207 91) v772 31) v40 56) v442 48) v77 62) v208 28) 90) 32) v773 26) v370 96) 63) v307 128) 64) 36) 92) (R v136 (R (R v775 (R (R v3 (R (R (R (R v18 (R (R (R (R (R v5 (R v10 (R v11 (R (R v556 (R (R (R (R v12 (R (R v232 (R v0 (R (R (R v372 (R v8 (R (R (R (R v9 (R v473 (R v429 v537 3) 19) 26) v538 714) v207 90) v3202 15) 91) 31) v774 27) v780 109) 62) 110) v93 126) 102) v761 14) v3213 2) v43 38) 6) v63 7) 23) 22) 20) v28 87) v44 86) v35 84) v208 28) 120) v7 16) v310 148) v24 160) 32) v86 40) 140) v557 96) 39) 127) 92) 36)
    dsimp only
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact p603659
  dsimp only
  intro m hm
  have split : ∀ q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325] : List Nat) ∨ q ∈ ([662247732249915130834586356385012797448] : List Nat) := by decide +kernel
  rcases split m hm with ha|hb
  · exact resultA m ha
  · exact resultB m hb
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro a b z w d h
  dsimp only
  intro m hm
  have split : ∀ q ∈ ([2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,102090218006732679851279382669469133731510428610747356825124872,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448,7028836180875812948,2182900750512,399488,458947] : List Nat), q ∈ ([7028836180875812948,2182900750512] : List Nat) ∨ q ∈ ([399488,458947] : List Nat) ∨ q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat) := by decide +kernel
  rcases split m hm with ha|hb|hc
  · exact a z w d h m ha
  · exact b z w d h m hb
  · exact covered z w d h m hc
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R2
