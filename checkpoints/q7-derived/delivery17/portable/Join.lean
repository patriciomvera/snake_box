import Std
def OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → ¬ (∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,36,56] : List Nat)) → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,6,36,56] : List Nat)) → False
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) → False
def H4 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → ¬ (∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56],[0,20,36,56],[0,6,36,56],[0,5,6,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 rest s q inj adj a b c d e len hb hc hd sh
  let p := q ⟨a,by omega⟩
  let v := q ⟨a+1+b+1,by omega⟩
  let x := q ⟨a+1+b+1+c,by omega⟩
  let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
  let edge := fun i j : Fin 6 → Bool => ∃ k,i k ≠ j k ∧ ∀ l,l≠k → i l=j l
  intro _p _v _x _y _code le zero norm parity old
  by_cases h : ∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,20,36,56],[0,6,36,56],[0,5,6,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t
  · obtain ⟨g,gi,lk,t,mem,occ⟩ := h
    let z := fun i => (s i,g (q i))
    have zi : Function.Injective z := fun i j e => inj i j (congrArg Prod.fst e) (gi (congrArg Prod.snd e))
    have za : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
        ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      intro i j
      simp only [z,lk,gi.eq_iff]
      exact adj i j
    have side (i : Fin 52) : s i = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then false else true := by
      have h := congrArg (fun l : List Bool => l[i.val]?) sh
      simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,List.length_replicate,List.getElem?_replicate] at h
      (repeat' first | split at h | split) <;> simp_all only [Option.some.injEq] <;> first | assumption | omega | contradiction
    have zs : ∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1 := by
      have z0 : (z 0).1 = false := by simpa using side 0
      intro i
      rw [z0]
      exact side i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact h1 z zi za a b c d e len hb hc hd zs occ
    · exact h2 z zi za a b c d e len hb hc hd zs occ
    · exact h3 z zi za a b c d e len hb hc hd zs occ
  apply rest s q inj adj a b c d e len hb hc hd sh le zero norm parity
  rintro ⟨g,gi,ge,t,m,o⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact h ⟨g,gi,ge,_,by simp,o⟩
  · exact h ⟨g,gi,ge,_,by simp,o⟩
  · exact h ⟨g,gi,ge,_,by simp,o⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) → False
def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → ¬ (∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56],[0,20,36,56],[0,6,36,56],[0,5,6,56],[0,17,33,62]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 rest s q inj adj a b c d e len hb hc hd sh
  let p := q ⟨a,by omega⟩
  let v := q ⟨a+1+b+1,by omega⟩
  let x := q ⟨a+1+b+1+c,by omega⟩
  let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
  let edge := fun i j : Fin 6 → Bool => ∃ k,i k ≠ j k ∧ ∀ l,l≠k → i l=j l
  intro _p _v _x _y _code le zero norm parity old
  by_cases h : ∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,17,33,62]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t
  · obtain ⟨g,gi,lk,t,mem,occ⟩ := h
    let z := fun i => (s i,g (q i))
    have zi : Function.Injective z := fun i j e => inj i j (congrArg Prod.fst e) (gi (congrArg Prod.snd e))
    have za : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
        ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      intro i j
      simp only [z,lk,gi.eq_iff]
      exact adj i j
    have side (i : Fin 52) : s i = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then false else true := by
      have h := congrArg (fun l : List Bool => l[i.val]?) sh
      simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,List.length_replicate,List.getElem?_replicate] at h
      (repeat' first | split at h | split) <;> simp_all only [Option.some.injEq] <;> first | assumption | omega | contradiction
    have zs : ∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1 := by
      have z0 : (z 0).1 = false := by simpa using side 0
      intro i
      rw [z0]
      exact side i
    simp only [List.mem_singleton] at mem
    subst t
    exact h1 z zi za a b c d e len hb hc hd zs occ
  apply rest s q inj adj a b c d e len hb hc hd sh le zero norm parity
  rintro ⟨g,gi,ge,t,m,o⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact h ⟨g,gi,ge,_,by simp,o⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.main
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.main

theorem join422
    (a : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1)
    (b : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2)
    (c : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3)
    (d : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1)
    (cover : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.main a b c (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.main d cover)

#print axioms join422
