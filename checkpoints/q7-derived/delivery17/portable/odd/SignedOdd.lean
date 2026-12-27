import Std
def OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 : Prop :=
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
    (b+d) % 2 = 1 → False

namespace DonorProof
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,18,36,56] : List Nat)) → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,54,6,56] : List Nat)) → False
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,3,36,56] : List Nat)) → False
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
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 rest s q inj adj a b c d e len hb hc hd sh
  let p := q ⟨a,by omega⟩
  let v := q ⟨a+1+b+1,by omega⟩
  let x := q ⟨a+1+b+1+c,by omega⟩
  let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
  let edge := fun i j : Fin 6 → Bool => ∃ k,i k ≠ j k ∧ ∀ l,l≠k → i l=j l
  intro _p _v _x _y _code le zero norm parity
  by_cases h : ∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56]] : List (List Nat)), ∀ w,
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
  exact rest s q inj adj a b c d e len hb hc hd sh le zero norm parity h
end DonorProof

namespace DonorProof_H4_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,39,6,56] : List Nat)) → False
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
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → ¬ (∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,39,6,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → DonorProof.H4 := by
  intro h1 rest s q inj adj a b c d e len hb hc hd sh
  let p := q ⟨a,by omega⟩
  let v := q ⟨a+1+b+1,by omega⟩
  let x := q ⟨a+1+b+1+c,by omega⟩
  let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
  let edge := fun i j : Fin 6 → Bool => ∃ k,i k ≠ j k ∧ ∀ l,l≠k → i l=j l
  intro _p _v _x _y _code le zero norm parity old
  by_cases h : ∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,39,6,56]] : List (List Nat)), ∀ w,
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
  exact rest s q inj adj a b c d e len hb hc hd sh le zero norm parity old h
end DonorProof_H4_R1

namespace DonorProof_H4_R1_H2_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,34,36,56] : List Nat)) → False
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
 ∃ t ∈ ([[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56]] : List (List Nat)), ∀ w,
 w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ t) → False
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → DonorProof_H4_R1.H2 := by
  intro h1 rest s q inj adj a b c d e len hb hc hd sh
  let p := q ⟨a,by omega⟩
  let v := q ⟨a+1+b+1,by omega⟩
  let x := q ⟨a+1+b+1+c,by omega⟩
  let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
  let edge := fun i j : Fin 6 → Bool => ∃ k,i k ≠ j k ∧ ∀ l,l≠k → i l=j l
  intro _p _v _x _y _code le zero norm parity old old2
  by_cases h : ∃ g : (Fin 6 → Bool) → Fin 64, Function.Injective g ∧
 (∀ i j, [1,2,4,8,16,32].contains ((g i).val ^^^ (g j).val) ↔ edge i j) ∧
 ∃ t ∈ ([[0,34,36,56]] : List (List Nat)), ∀ w,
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
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old ⟨g,gi,ge,_,by simp,o⟩
  · exact old2 ⟨g,gi,ge,_,by simp,o⟩
  · exact h ⟨g,gi,ge,_,by simp,o⟩
end DonorProof_H4_R1_H2_R1

namespace DonorProof_H4_R1_H2_R1_H2_R1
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
theorem main : H1 → H2 → H3 → H4 → DonorProof_H4_R1_H2_R1.H2 := by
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
end DonorProof_H4_R1_H2_R1_H2_R1

namespace DonorProof_H4_R1_H2_R1_H2_R1_H4_R1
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
theorem main : H1 → H2 → DonorProof_H4_R1_H2_R1_H2_R1.H4 := by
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
end DonorProof_H4_R1_H2_R1_H2_R1_H4_R1

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

end Wedge
namespace Nine
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem parity (p : Path) (ord : Good p) : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
  have col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  exact parity

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem pairParity (p : Path) (ord : Good p) (i j : Fin 52) (eq : (p i).1 = (p j).1) :
    (odd6 (col p i) != odd6 (col p j)) = decide (i.val%2 ≠ j.val%2) := by
  have a := parity p ord i.val i.isLt
  have b := parity p ord j.val j.isLt
  change color p i = _ at a
  change color p j = _ at b
  have t : (color p i != color p j) = decide (i.val%2 ≠ j.val%2) := by
    rw [a,b]
    split <;> split <;> simp <;> omega
  rw [←t]
  unfold color
  rw [eq]
  cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide

def apart (i j : Nat) := i != j && !adjacent i j
def rows : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, k => (List.range 8).flatMap fun i =>
      if k ≤ i then (rows n i).map (i :: ·) else []

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem listed (l : List Nat) (k : Nat) (hp : l.Pairwise (· ≤ ·))
    (hl : ∀ i ∈ l, k ≤ i) (hu : ∀ i ∈ l, i < 8) : l ∈ rows l.length k := by
  induction l generalizing k with
  | nil => exact List.mem_cons_self
  | cons i l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
    rw [List.length_cons,rows,List.mem_flatMap]
    refine ⟨i,List.mem_range.mpr (hu i (by simp)),?_⟩
    rw [if_pos (hl i (by simp))]
    exact List.mem_map.mpr ⟨l,ih i h2 h1 (fun j hj => hu j (by simp [hj])),rfl⟩

def value (l : List Nat) (n : Nat) := (BitVec.ofBoolListLE (l.map (·.testBit n))).toNat
def readRow (l : List Nat) := [0,value l 0,value l 1,value l 2]
def digit (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat

def oddTest : List Nat → Bool
  | [0,v,x,y] =>
    apart 0 v && apart 0 x && apart 0 y && apart v x && apart v y && apart x y &&
    ((odd6 0 != odd6 v) != (odd6 x != odd6 y))
  | _ => false
def hits (i j k : Nat) (z : Nat) := adjacent i z || adjacent j z || adjacent k z
def trim : List Nat → Bool
  | [0,v,x,y] =>
    if odd6 v then
      if odd6 x then decide ((columns false).countP (hits v x y) ≤ 14)
      else decide ((columns true).countP (hits 0 x y) ≤ 14)
    else if odd6 x then decide ((columns true).countP (hits 0 v y) ≤ 14)
      else decide ((columns true).countP (hits 0 v x) ≤ 14)
  | _ => false

def raw : List (List Nat) := [[0, 28, 40, 48], [0, 24, 44, 48], [0, 20, 36, 56], [0, 44, 52, 56], [0, 38, 40, 48], [0, 22, 40, 48], [0, 14, 40, 48], [0, 62, 40, 48], [0, 34, 44, 48], [0, 18, 44, 48], [0, 42, 12, 48], [0, 10, 44, 48], [0, 58, 44, 48], [0, 42, 60, 48], [0, 34, 36, 56], [0, 18, 36, 56], [0, 50, 52, 56], [0, 42, 52, 56], [0, 62, 12, 48], [0, 30, 44, 48], [0, 14, 60, 48], [0, 6, 36, 56], [0, 54, 36, 56], [0, 38, 52, 56], [0, 30, 36, 56], [0, 14, 52, 56], [0, 62, 52, 56], [0, 42, 48, 60], [0, 14, 48, 60], [0, 40, 14, 48], [0, 40, 62, 48], [0, 60, 14, 48], [0, 28, 46, 48], [0, 12, 62, 48], [0, 36, 6, 56], [0, 52, 38, 56], [0, 36, 54, 56], [0, 28, 38, 56], [0, 12, 54, 56], [0, 52, 62, 56], [0, 40, 50, 60], [0, 12, 50, 60], [0, 54, 6, 56], [0, 22, 38, 56], [0, 6, 54, 56], [0, 62, 38, 56], [0, 46, 54, 56], [0, 38, 62, 56], [0, 26, 34, 60], [0, 10, 50, 60], [0, 46, 50, 60], [0, 38, 58, 60], [0, 40, 48, 62], [0, 12, 48, 62], [0, 52, 56, 62], [0, 38, 56, 62], [0, 7, 40, 48], [0, 55, 40, 48], [0, 47, 40, 48], [0, 31, 40, 48], [0, 35, 12, 48], [0, 3, 44, 48], [0, 51, 44, 48], [0, 35, 60, 48], [0, 11, 12, 48], [0, 43, 44, 48], [0, 59, 12, 48], [0, 27, 44, 48], [0, 11, 60, 48], [0, 59, 60, 48], [0, 3, 36, 56], [0, 51, 36, 56], [0, 35, 52, 56], [0, 27, 36, 56], [0, 11, 52, 56], [0, 59, 52, 56], [0, 47, 12, 48], [0, 15, 44, 48], [0, 63, 44, 48], [0, 47, 60, 48], [0, 39, 36, 56], [0, 23, 36, 56], [0, 7, 52, 56], [0, 55, 52, 56], [0, 63, 36, 56], [0, 47, 52, 56], [0, 35, 48, 60], [0, 11, 48, 60], [0, 59, 48, 60], [0, 47, 48, 60], [0, 33, 14, 48], [0, 33, 62, 48], [0, 9, 14, 48], [0, 41, 46, 48], [0, 57, 14, 48], [0, 25, 46, 48], [0, 9, 62, 48], [0, 57, 62, 48], [0, 33, 6, 56], [0, 49, 38, 56], [0, 33, 54, 56], [0, 25, 38, 56], [0, 9, 54, 56], [0, 49, 62, 56], [0, 45, 14, 48], [0, 13, 46, 48], [0, 61, 46, 48], [0, 45, 62, 48], [0, 5, 6, 56], [0, 37, 38, 56], [0, 53, 6, 56], [0, 21, 38, 56], [0, 5, 54, 56], [0, 53, 54, 56], [0, 61, 38, 56], [0, 45, 54, 56], [0, 37, 62, 56], [0, 61, 62, 56], [0, 49, 34, 60], [0, 33, 50, 60], [0, 25, 34, 60], [0, 9, 50, 60], [0, 57, 50, 60], [0, 49, 58, 60], [0, 45, 50, 60], [0, 37, 58, 60], [0, 63, 14, 48], [0, 31, 46, 48], [0, 15, 62, 48], [0, 39, 6, 56], [0, 7, 38, 56], [0, 55, 38, 56], [0, 39, 54, 56], [0, 63, 6, 56], [0, 31, 38, 56], [0, 15, 54, 56], [0, 63, 54, 56], [0, 7, 62, 56], [0, 55, 62, 56], [0, 19, 34, 60], [0, 3, 50, 60], [0, 59, 34, 60], [0, 43, 50, 60], [0, 35, 58, 60], [0, 31, 34, 60], [0, 15, 50, 60], [0, 63, 50, 60], [0, 7, 58, 60], [0, 55, 58, 60], [0, 33, 48, 62], [0, 9, 48, 62], [0, 57, 48, 62], [0, 49, 56, 62], [0, 45, 48, 62], [0, 37, 56, 62], [0, 61, 56, 62], [0, 15, 48, 62], [0, 7, 56, 62], [0, 55, 56, 62], [0, 40, 47, 48], [0, 24, 47, 48], [0, 44, 15, 48], [0, 12, 47, 48], [0, 60, 47, 48], [0, 44, 63, 48], [0, 36, 39, 56], [0, 52, 7, 56], [0, 20, 39, 56], [0, 52, 55, 56], [0, 44, 55, 56], [0, 36, 63, 56], [0, 48, 35, 60], [0, 24, 35, 60], [0, 48, 59, 60], [0, 36, 59, 60], [0, 62, 15, 48], [0, 30, 47, 48], [0, 14, 63, 48], [0, 38, 7, 56], [0, 6, 39, 56], [0, 54, 39, 56], [0, 38, 55, 56], [0, 62, 7, 56], [0, 30, 39, 56], [0, 14, 55, 56], [0, 62, 55, 56], [0, 6, 63, 56], [0, 54, 63, 56], [0, 50, 3, 60], [0, 18, 35, 60], [0, 58, 35, 60], [0, 42, 51, 60], [0, 34, 59, 60], [0, 30, 35, 60], [0, 14, 51, 60], [0, 6, 59, 60], [0, 54, 59, 60], [0, 50, 63, 60], [0, 48, 33, 62], [0, 24, 33, 62], [0, 56, 49, 62], [0, 48, 57, 62], [0, 44, 49, 62], [0, 36, 57, 62], [0, 56, 61, 62], [0, 14, 49, 62], [0, 6, 57, 62], [0, 50, 61, 62], [0, 55, 7, 56], [0, 23, 39, 56], [0, 7, 55, 56], [0, 63, 39, 56], [0, 47, 55, 56], [0, 39, 63, 56], [0, 59, 3, 60], [0, 27, 35, 60], [0, 11, 51, 60], [0, 3, 59, 60], [0, 63, 35, 60], [0, 47, 51, 60], [0, 39, 59, 60], [0, 35, 63, 60], [0, 17, 33, 62], [0, 57, 33, 62], [0, 41, 49, 62], [0, 33, 57, 62], [0, 29, 33, 62], [0, 13, 49, 62], [0, 61, 49, 62], [0, 5, 57, 62], [0, 53, 57, 62], [0, 49, 61, 62], [0, 47, 49, 62], [0, 39, 57, 62], [0, 35, 61, 62], [0, 59, 61, 62], [0, 44, 48, 63], [0, 36, 56, 63], [0, 14, 48, 63], [0, 6, 56, 63], [0, 54, 56, 63], [0, 50, 60, 63], [0, 39, 56, 63], [0, 35, 60, 63]]
def oddRows : List (List Nat) := [[0, 28, 40, 48], [0, 24, 44, 48], [0, 20, 36, 56], [0, 44, 52, 56], [0, 38, 40, 48], [0, 22, 40, 48], [0, 14, 40, 48], [0, 62, 40, 48], [0, 34, 44, 48], [0, 18, 44, 48], [0, 42, 12, 48], [0, 10, 44, 48], [0, 58, 44, 48], [0, 42, 60, 48], [0, 34, 36, 56], [0, 18, 36, 56], [0, 50, 52, 56], [0, 42, 52, 56], [0, 62, 12, 48], [0, 14, 60, 48], [0, 6, 36, 56], [0, 54, 36, 56], [0, 38, 52, 56], [0, 62, 52, 56], [0, 42, 48, 60], [0, 14, 48, 60], [0, 40, 14, 48], [0, 40, 62, 48], [0, 60, 14, 48], [0, 12, 62, 48], [0, 36, 6, 56], [0, 52, 38, 56], [0, 36, 54, 56], [0, 52, 62, 56], [0, 40, 50, 60], [0, 12, 50, 60], [0, 54, 6, 56], [0, 6, 54, 56], [0, 62, 38, 56], [0, 38, 62, 56], [0, 40, 48, 62], [0, 12, 48, 62], [0, 52, 56, 62], [0, 38, 56, 62], [0, 7, 40, 48], [0, 55, 40, 48], [0, 47, 40, 48], [0, 31, 40, 48], [0, 35, 12, 48], [0, 3, 44, 48], [0, 51, 44, 48], [0, 35, 60, 48], [0, 11, 12, 48], [0, 59, 12, 48], [0, 11, 60, 48], [0, 59, 60, 48], [0, 3, 36, 56], [0, 59, 52, 56], [0, 47, 12, 48], [0, 47, 60, 48], [0, 39, 36, 56], [0, 55, 52, 56], [0, 35, 48, 60], [0, 11, 48, 60], [0, 59, 48, 60], [0, 47, 48, 60], [0, 33, 14, 48], [0, 33, 62, 48], [0, 9, 14, 48], [0, 57, 14, 48], [0, 9, 62, 48], [0, 57, 62, 48], [0, 33, 6, 56], [0, 49, 62, 56], [0, 5, 6, 56], [0, 61, 62, 56], [0, 39, 6, 56], [0, 55, 62, 56], [0, 33, 48, 62], [0, 9, 48, 62], [0, 57, 48, 62], [0, 49, 56, 62], [0, 61, 56, 62], [0, 55, 56, 62], [0, 40, 47, 48], [0, 24, 47, 48], [0, 12, 47, 48], [0, 60, 47, 48], [0, 36, 39, 56], [0, 52, 55, 56], [0, 48, 35, 60], [0, 24, 35, 60], [0, 48, 59, 60], [0, 36, 59, 60], [0, 6, 39, 56], [0, 62, 55, 56], [0, 48, 33, 62], [0, 24, 33, 62], [0, 56, 49, 62], [0, 48, 57, 62], [0, 56, 61, 62], [0, 50, 61, 62], [0, 17, 33, 62], [0, 57, 33, 62], [0, 33, 57, 62], [0, 61, 49, 62], [0, 49, 61, 62], [0, 59, 61, 62]]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem checkedRaw : ((rows 6 0).map readRow).filter oddTest = raw := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem checkedOdd : raw.filter trim = oddRows := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem sizes : raw.length = 244 ∧ oddRows.length = 108 ∧ oddRows.Nodup := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem tripleBound (w : List Nat) (i j k : Nat) (b : Bool)
    (bal : missing w (columns b) = 8) (d : w.countP (adjacent i) ≤ 2)
    (e : w.countP (adjacent j) ≤ 2) (f : w.countP (adjacent k) ≤ 2) :
    (columns b).countP (hits i j k) ≤ 14 := by
  have cover (l : List Nat) :
      l.countP (hits i j k) ≤ missing w l +
      (l.filter w.contains).countP (adjacent i) + (l.filter w.contains).countP (adjacent j) +
      (l.filter w.contains).countP (adjacent k) := by
    unfold missing
    induction l with
    | nil => simp
    | cons z l ih =>
      cases hz : w.contains z <;> cases a : adjacent i z <;> cases c : adjacent j z <;>
        cases t : adjacent k z <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,hits,hz,a,c,t,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true,Bool.true_or,Bool.false_or] at * <;> omega
  have sub (p : Nat → Bool) : ((columns b).filter w.contains).countP p ≤ w.countP p := by
    have nd : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro x hx
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have a := cover (columns b)
  have x := sub (adjacent i)
  have y := sub (adjacent j)
  have z := sub (adjacent k)
  omega


end Nine
namespace Nine
def targets : List (List Nat) := [[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56],[0,20,36,56],[0,6,36,56],[0,5,6,56],[0,17,33,62]]
abbrev Cert := List Nat × List (Fin 6) × List (Fin 6) × Nat
def certs : List Cert := [
([0, 28, 40, 48], [0, 1, 5, 2, 3, 4], [0, 1, 3, 4, 5, 2], 0),
([0, 24, 44, 48], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], 0),
([0, 20, 36, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 44, 52, 56], [0, 1, 4, 5, 3, 2], [0, 1, 5, 4, 2, 3], 56),
([0, 38, 40, 48], [0, 3, 4, 1, 2, 5], [0, 3, 4, 1, 2, 5], 0),
([0, 22, 40, 48], [0, 3, 5, 1, 2, 4], [0, 3, 4, 1, 5, 2], 0),
([0, 14, 40, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 62, 40, 48], [0, 5, 3, 1, 2, 4], [0, 3, 4, 2, 5, 1], 6),
([0, 34, 44, 48], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], 0),
([0, 18, 44, 48], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], 0),
([0, 42, 12, 48], [0, 2, 4, 1, 3, 5], [0, 3, 1, 4, 2, 5], 0),
([0, 10, 44, 48], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], 0),
([0, 58, 44, 48], [0, 5, 1, 2, 4, 3], [0, 2, 3, 5, 4, 1], 18),
([0, 42, 60, 48], [0, 5, 2, 1, 4, 3], [0, 3, 2, 5, 4, 1], 18),
([0, 34, 36, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 18, 36, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 50, 52, 56], [0, 2, 3, 4, 5, 1], [0, 5, 1, 2, 3, 4], 56),
([0, 42, 52, 56], [0, 1, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], 56),
([0, 62, 12, 48], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], 6),
([0, 14, 60, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 6, 36, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 54, 36, 56], [0, 5, 1, 3, 2, 4], [0, 2, 4, 3, 5, 1], 18),
([0, 38, 52, 56], [0, 1, 3, 5, 4, 2], [0, 1, 5, 2, 4, 3], 56),
([0, 62, 52, 56], [0, 1, 3, 4, 5, 2], [0, 1, 5, 2, 3, 4], 56),
([0, 42, 48, 60], [0, 5, 2, 1, 4, 3], [0, 3, 2, 5, 4, 1], 18),
([0, 14, 48, 60], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 40, 14, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 40, 62, 48], [0, 5, 3, 1, 2, 4], [0, 3, 4, 2, 5, 1], 6),
([0, 60, 14, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 12, 62, 48], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], 6),
([0, 36, 6, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 52, 38, 56], [0, 1, 3, 5, 4, 2], [0, 1, 5, 2, 4, 3], 56),
([0, 36, 54, 56], [0, 5, 1, 3, 2, 4], [0, 2, 4, 3, 5, 1], 18),
([0, 52, 62, 56], [0, 1, 3, 4, 5, 2], [0, 1, 5, 2, 3, 4], 56),
([0, 40, 50, 60], [0, 5, 2, 1, 3, 4], [0, 3, 2, 4, 5, 1], 18),
([0, 12, 50, 60], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], 0),
([0, 54, 6, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 6, 54, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 62, 38, 56], [0, 3, 4, 5, 1, 2], [0, 4, 5, 1, 2, 3], 56),
([0, 38, 62, 56], [0, 3, 4, 5, 1, 2], [0, 4, 5, 1, 2, 3], 56),
([0, 40, 48, 62], [0, 5, 3, 1, 2, 4], [0, 3, 4, 2, 5, 1], 6),
([0, 12, 48, 62], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], 6),
([0, 52, 56, 62], [0, 1, 3, 4, 5, 2], [0, 1, 5, 2, 3, 4], 56),
([0, 38, 56, 62], [0, 3, 4, 5, 1, 2], [0, 4, 5, 1, 2, 3], 56),
([0, 7, 40, 48], [3, 4, 5, 0, 1, 2], [3, 4, 5, 0, 1, 2], 0),
([0, 55, 40, 48], [5, 3, 4, 0, 1, 2], [3, 4, 5, 1, 2, 0], 5),
([0, 47, 40, 48], [5, 4, 3, 0, 1, 2], [3, 4, 5, 2, 1, 0], 5),
([0, 31, 40, 48], [5, 0, 1, 2, 3, 4], [1, 2, 3, 4, 5, 0], 0),
([0, 35, 12, 48], [2, 3, 4, 0, 1, 5], [3, 4, 0, 1, 2, 5], 0),
([0, 3, 44, 48], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], 0),
([0, 51, 44, 48], [0, 1, 5, 2, 3, 4], [0, 1, 3, 4, 5, 2], 36),
([0, 35, 60, 48], [2, 3, 5, 0, 1, 4], [3, 4, 0, 1, 5, 2], 36),
([0, 11, 12, 48], [4, 5, 2, 0, 1, 3], [3, 4, 2, 5, 0, 1], 0),
([0, 59, 12, 48], [2, 4, 5, 0, 1, 3], [3, 4, 0, 5, 1, 2], 6),
([0, 11, 60, 48], [2, 4, 5, 0, 1, 3], [3, 4, 0, 5, 1, 2], 0),
([0, 59, 60, 48], [4, 5, 2, 0, 1, 3], [3, 4, 2, 5, 0, 1], 3),
([0, 3, 36, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 59, 52, 56], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 56),
([0, 47, 12, 48], [4, 2, 3, 0, 1, 5], [3, 4, 1, 2, 0, 5], 6),
([0, 47, 60, 48], [5, 2, 3, 0, 1, 4], [3, 4, 1, 2, 5, 0], 39),
([0, 39, 36, 56], [0, 1, 5, 3, 4, 2], [0, 1, 5, 3, 4, 2], 36),
([0, 55, 52, 56], [0, 1, 3, 4, 5, 2], [0, 1, 5, 2, 3, 4], 56),
([0, 35, 48, 60], [2, 3, 5, 0, 1, 4], [3, 4, 0, 1, 5, 2], 36),
([0, 11, 48, 60], [2, 4, 5, 0, 1, 3], [3, 4, 0, 5, 1, 2], 0),
([0, 59, 48, 60], [4, 5, 2, 0, 1, 3], [3, 4, 2, 5, 0, 1], 3),
([0, 47, 48, 60], [5, 2, 3, 0, 1, 4], [3, 4, 1, 2, 5, 0], 39),
([0, 33, 14, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 33, 62, 48], [5, 0, 4, 1, 2, 3], [1, 3, 4, 5, 2, 0], 5),
([0, 9, 14, 48], [4, 5, 0, 1, 2, 3], [2, 3, 4, 5, 0, 1], 0),
([0, 57, 14, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 0),
([0, 9, 62, 48], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 6),
([0, 57, 62, 48], [4, 5, 0, 1, 2, 3], [2, 3, 4, 5, 0, 1], 3),
([0, 33, 6, 56], [1, 2, 0, 3, 4, 5], [2, 0, 1, 3, 4, 5], 0),
([0, 49, 62, 56], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 56),
([0, 5, 6, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 61, 62, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 56),
([0, 39, 6, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 55, 62, 56], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 56),
([0, 33, 48, 62], [5, 0, 4, 1, 2, 3], [1, 3, 4, 5, 2, 0], 5),
([0, 9, 48, 62], [0, 4, 5, 1, 2, 3], [0, 3, 4, 5, 1, 2], 6),
([0, 57, 48, 62], [4, 5, 0, 1, 2, 3], [2, 3, 4, 5, 0, 1], 3),
([0, 49, 56, 62], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 56),
([0, 61, 56, 62], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 56),
([0, 55, 56, 62], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 56),
([0, 40, 47, 48], [5, 4, 3, 0, 1, 2], [3, 4, 5, 2, 1, 0], 5),
([0, 24, 47, 48], [4, 0, 1, 2, 3, 5], [1, 2, 3, 4, 0, 5], 0),
([0, 12, 47, 48], [4, 2, 3, 0, 1, 5], [3, 4, 1, 2, 0, 5], 6),
([0, 60, 47, 48], [5, 2, 3, 0, 1, 4], [3, 4, 1, 2, 5, 0], 39),
([0, 36, 39, 56], [0, 1, 5, 3, 4, 2], [0, 1, 5, 3, 4, 2], 36),
([0, 52, 55, 56], [0, 1, 3, 4, 5, 2], [0, 1, 5, 2, 3, 4], 56),
([0, 48, 35, 60], [2, 3, 5, 0, 1, 4], [3, 4, 0, 1, 5, 2], 36),
([0, 24, 35, 60], [2, 3, 4, 0, 1, 5], [3, 4, 0, 1, 2, 5], 0),
([0, 48, 59, 60], [4, 5, 2, 0, 1, 3], [3, 4, 2, 5, 0, 1], 3),
([0, 36, 59, 60], [5, 3, 4, 0, 1, 2], [3, 4, 5, 1, 2, 0], 39),
([0, 6, 39, 56], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 62, 55, 56], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 56),
([0, 48, 33, 62], [5, 0, 4, 1, 2, 3], [1, 3, 4, 5, 2, 0], 5),
([0, 24, 33, 62], [0, 3, 4, 1, 2, 5], [0, 3, 4, 1, 2, 5], 6),
([0, 56, 49, 62], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 56),
([0, 48, 57, 62], [4, 5, 0, 1, 2, 3], [2, 3, 4, 5, 0, 1], 3),
([0, 56, 61, 62], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 56),
([0, 50, 61, 62], [0, 2, 3, 4, 5, 1], [0, 5, 1, 2, 3, 4], 56),
([0, 17, 33, 62], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0),
([0, 57, 33, 62], [5, 3, 4, 1, 2, 0], [5, 3, 4, 1, 2, 0], 39),
([0, 33, 57, 62], [5, 3, 4, 1, 2, 0], [5, 3, 4, 1, 2, 0], 39),
([0, 61, 49, 62], [1, 2, 3, 4, 5, 0], [5, 0, 1, 2, 3, 4], 56),
([0, 49, 61, 62], [1, 2, 3, 4, 5, 0], [5, 0, 1, 2, 3, 4], 56),
([0, 59, 61, 62], [2, 3, 4, 5, 1, 0], [5, 4, 0, 1, 2, 3], 62)]
def r (c : Cert) (i : Fin 6) : Fin 6 := c.2.1[i.val]!
def t (c : Cert) (i : Fin 6) : Fin 6 := c.2.2.1[i.val]!
def shift (c : Cert) (i : Fin 6) := c.2.2.2.testBit (t c i).val
def move (c : Cert) (x : Wedge.Word 6) (i : Fin 6) := shift c (r c i) != x (r c i)
def image (c : Cert) (x : Nat) := Wedge.pack (move c (fun i => x.testBit i.val))
def dest (c : Cert) := c.1.map (image c)
def valid (c : Cert) := decide (∀ i, t c (r c i) = i) && decide (∀ i, r c (t c i) = i) &&
  targets.any (fun l => (l.all (dest c).contains && (dest c).all l.contains))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem tables : certs.map Prod.fst = oddRows ∧ certs.all valid = true := by decide +kernel

def idx (x : Wedge.Word 6) : Fin 64 := ⟨Wedge.pack x, Wedge.pack_lt x⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem link (p v x y : Wedge.Word 6)
    (u : [Wedge.pack p,Wedge.pack y,Wedge.pack x,Wedge.pack v] ∈ oddRows) :
    ∃ g : Wedge.Word 6 → Fin 64, Function.Injective g ∧
      (∀ i j, adjacent (g i).val (g j).val ↔ Wedge.wordAdj i j) ∧
      ∃ l ∈ targets, ∀ w, w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ l := by
  rw [← tables.1] at u
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp u
  have h := List.all_eq_true.mp tables.2 c hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,hl,he⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at he
  have iso := Wedge.isometry (shift c) (r c) (t c) h.1.1 h.1.2
  let g := fun z => idx (move c z)
  refine ⟨g,fun i j e => (iso.1 i j).mp (Wedge.pack_injective (congrArg Fin.val e)), ?_,l,hl,?_⟩
  · intro i j
    exact (Wedge.adj_pack (move c i) (move c j)).trans (iso.2 i j)
  have act (z : Wedge.Word 6) : image c (Wedge.pack z) = (g z).val := by
    have eqb : (fun i : Fin 6 => (Wedge.pack z).testBit i.val) = z := by funext i; exact Wedge.pack_bit z i
    unfold image
    rw [eqb]
    rfl
  intro w
  rw [show w ∈ l ↔ w ∈ dest c from ⟨he.1 w, he.2 w⟩,dest,eq]
  simp only [List.map_cons,List.map_nil,act,List.mem_cons,List.not_mem_nil,or_false]
  omega
end Nine
namespace Nine

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem separate {z : Path} (ord : Good z) (i j : Fin 52)
    (sideEq : (z i).1 = (z j).1) (far : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    apart (col z i) (col z j) := by
  simp only [apart,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  constructor
  · intro e
    have h := ord.1 (Prod.ext sideEq (Fin.ext e))
    omega
  · apply Bool.eq_false_iff.mpr
    intro a
    have b := (ord.2 i j).mp (Or.inl ⟨sideEq,a⟩)
    omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem listedWords (v x y : Wedge.Word 6)
    (sorted : ∀ i j, i < j → digit (y i) (x i) (v i) ≤ digit (y j) (x j) (v j)) :
    [0,Wedge.pack y,Wedge.pack x,Wedge.pack v] ∈ (rows 6 0).map readRow := by
  let r := List.ofFn fun i => digit (y i) (x i) (v i)
  have hp : r.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [r,List.length_ofFn] at hi hj
    simp only [r,List.getElem_ofFn]
    exact sorted _ _ ij
  have mem := listed r 0 hp (by simp) (by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have aux : ∀ a b c, digit a b c < 8 := by decide
    exact aux _ _ _)
  rw [show r.length = 6 from List.length_ofFn] at mem
  refine List.mem_map.mpr ⟨r,mem,?_⟩
  have bits : ∀ a b c, (digit a b c).testBit 0 = a ∧
      (digit a b c).testBit 1 = b ∧ (digit a b c).testBit 2 = c := by decide
  have e0 : r.map (·.testBit 0) = List.ofFn y := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).1
  have e1 : r.map (·.testBit 1) = List.ofFn x := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).2.1
  have e2 : r.map (·.testBit 2) = List.ofFn v := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).2.2
  unfold readRow value
  rw [e0,e1,e2]
  rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem admitRow (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=1)
    (v x y : Nat) (eq : Ports p a b c d e len = [0,v,x,y]) :
    oddTest [0,y,x,v] ∧ trim [0,y,x,v] := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  have s := sides p a b c d e len sh
  have si : (p i).1 = (p 0).1 := by rw [s,side,if_pos (by simp [i])]
  have sj : (p j).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [j];omega)]
  have sk : (p k).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [k];omega)]
  have sl : (p l).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [l];omega)]
  have par : (odd6 (col p i) != odd6 (col p j)) ≠ (odd6 (col p k) != odd6 (col p l)) := by
    rw [pairParity p ord i j (si.trans sj.symm),pairParity p ord k l (sk.trans sl.symm)]
    simp only [i,j,k,l]; simp only [ne_eq,decide_eq_decide]; omega

  have s1 := separate ord i l (si.trans sl.symm) (by simp only [i,l];omega)
  have s2 := separate ord i k (si.trans sk.symm) (by simp only [i,k];omega)
  have s3 := separate ord i j (si.trans sj.symm) (by simp only [i,j];omega)
  have s4 := separate ord l k (sl.trans sk.symm) (by simp only [l,k];omega)
  have s5 := separate ord l j (sl.trans sj.symm) (by simp only [l,j];omega)
  have s6 := separate ord k j (sk.trans sj.symm) (by simp only [k,j];omega)
  have ee := eq
  change [col p i,col p j,col p k,col p l] = _ at ee
  simp only [List.cons.injEq,and_true] at ee
  simp only [ee.1,ee.2.1,ee.2.2.1,ee.2.2.2] at par s1 s2 s3 s4 s5 s6
  constructor
  · simp only [oddTest,Bool.and_eq_true,bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨s1,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,?_⟩
    revert par
    cases odd6 0 <;> cases odd6 v <;> cases odd6 x <;> cases odd6 y <;> decide
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,s⟩
  have bounds : ∀ z ∈ walk (cutsOf a b c d e len hb hc hd) p, z < 64 := by
    intro z hz
    obtain ⟨t,rfl⟩ := (h.mem z).mp hz
    exact pack_lt _
  have deg (z : Nat) (hz : z ∈ [0,v,x,y]) := h.degree z (port_double h z (by rw [eq];exact hz))
  have bound (colr : Bool) (i j k : Nat) (hi : i ∈ [0,v,x,y]) (hj : j ∈ [0,v,x,y])
      (hk : k ∈ [0,v,x,y]) := tripleBound _ i j k colr (balanceBoth _ bounds h.nd List.length_ofFn h.pairs colr)
        (deg i hi) (deg j hj) (deg k hk)
  simp only [trim]
  repeat' first | split | (apply decide_eq_true; apply bound <;> simp)

end Nine
open Nine
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem DonorProof.coverage : DonorProof_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro s q inj adj a b c d e len hb hc hd sh p v x y code _ zero sorted par no
  let z : Nine.Path := fun i => (s i, idx (q i))
  have ord : Good z := by
    constructor
    · intro i j h
      exact inj i j (congrArg Prod.fst h) (Wedge.pack_injective (congrArg Fin.val (congrArg Prod.snd h)))
    intro i j
    have eq : (z i).2=(z j).2 ↔ q i=q j :=
      ⟨fun e => Wedge.pack_injective (congrArg Fin.val e),fun e => congrArg idx e⟩
    rw [eq, show adjacent (col z i) (col z j) = true ↔ Wedge.wordAdj (q i) (q j) from Wedge.adj_pack _ _]
    exact adj i j
  have sideEq (i : Fin 52) : s i = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then false else true := by
    have h := congrArg (fun l : List Bool => l[i.val]?) sh
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,List.length_replicate,List.getElem?_replicate] at h
    (repeat' first | split at h | split) <;> simp_all only [Option.some.injEq] <;> first | assumption | omega | contradiction
  have shape : Shape z a b c d e := by
    intro i
    have z0 : (z 0).1 = false := by simpa [z] using sideEq 0
    unfold side
    rw [z0]
    exact sideEq i
  have null : Wedge.pack p = 0 := by
    rw [show p = fun _ => false from funext zero]
    decide
  have ports : Ports z a b c d e len = [0,Wedge.pack v,Wedge.pack x,Wedge.pack y] := by
    rw [←null]
    rfl
  have checks := admitRow z a b c d e len ord shape hb hc hd par _ _ _ ports
  have member := listedWords v x y (by
    intro i j ij
    have cmp := sorted i j ij
    unfold code at cmp
    unfold digit
    omega)
  apply no
  apply link p v x y
  rw [null,←checkedOdd,←checkedRaw,List.mem_filter,List.mem_filter]
  exact ⟨⟨member,checks.1⟩,checks.2⟩

theorem DonorProof.assemble (h0 : DonorProof.H1) (h1 : DonorProof.H2) (h2 : DonorProof.H3) (h3 : DonorProof_H4_R1.H1) (h4 : DonorProof_H4_R1_H2_R1.H1) (h5 : DonorProof_H4_R1_H2_R1_H2_R1.H1) (h6 : DonorProof_H4_R1_H2_R1_H2_R1.H2) (h7 : DonorProof_H4_R1_H2_R1_H2_R1.H3) (h8 : DonorProof_H4_R1_H2_R1_H2_R1_H4_R1.H1) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 :=
  (DonorProof.main h0 h1 h2 (DonorProof_H4_R1.main h3 (DonorProof_H4_R1_H2_R1.main h4 (DonorProof_H4_R1_H2_R1_H2_R1.main h5 h6 h7 (DonorProof_H4_R1_H2_R1_H2_R1_H4_R1.main h8 DonorProof.coverage)))))
#print axioms DonorProof.assemble
#print axioms DonorProof.coverage
