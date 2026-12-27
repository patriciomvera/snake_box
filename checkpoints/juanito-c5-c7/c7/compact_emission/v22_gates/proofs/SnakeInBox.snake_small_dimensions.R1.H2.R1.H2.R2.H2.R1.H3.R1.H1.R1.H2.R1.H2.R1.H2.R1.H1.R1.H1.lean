import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace V36Whole
def H1 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H2 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ True) →
False
def H3 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H4 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A B C D z inj adj ends l holes seen dbl _s _n orient
  by_cases e0 : (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1)
  · by_cases e1 : (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1)
    · exact D z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
    · exact C z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
  · by_cases e1 : (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1)
    · exact B z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
    · exact A z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
end V36Whole

namespace Q7.Orbit001247
def adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1≠(p j).1
end Q7.Orbit001247
namespace Higher
open Q7.Orbit001247
structure Sheet (p : Path) (_ : Nat) (t d : List Nat) : Prop where
  holes : ((List.range 64).filter fun y => !t.contains y).length = 19
  seen : ∀ x, x ∈ t ↔ ∃ i, col p i=x
  ports : ∀ x, x ∈ d ↔ Double p x
theorem close {p : Path} (h : Good p) {i j} (e : col p i=col p j) :
    i=j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases b : (p i).1=(p j).1
  · exact .inl (h.1 (Prod.ext b (Fin.ext e)))
  exact .inr ((h.2 i j).mp (.inr ⟨b,Fin.ext e⟩))
namespace Slack
def side (b : Bool) := (List.range 64).filter (fun x => (x.testBit |> (List.range 6).countP) % 2 == b.toNat)
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
end Slack
end Higher
section
namespace Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
end Higher.Glued
end
section
namespace Higher.Glued
open  Q7.Orbit001247
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
end Higher.Glued
end
section
namespace CertV
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertV

namespace CertV
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

abbrev columns := Higher.Slack.side
abbrev mult := Higher.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertV

open Q7.Orbit001247
namespace Q7.VReach
open  CertV
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Higher.Sheet p 7 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z
end Q7.VReach
end
section
namespace Higher.Glued.VCount
open Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+20*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%20+1 ≤ miss w ((n-409)/20))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤20 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+20*x+j-409)%20+1=j by omega,show (408+20*x+j-409)/20=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤20) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤20) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 7 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 20)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+7 := s.holes
  omega
end Higher.Glued.VCount
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1708 then Higher.Glued.VCount.counter t (start p d) n else Higher.Glued.phase p (n-1708)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Higher.Glued.extend p (middle p d t) 1836
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1708) :
    total t p d n = Higher.Glued.VCount.counter t (start p d) n := by
  unfold total Higher.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos b]
theorem counters : Higher.Glued.VCount.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Higher.Glued.VCount.hole;omega)]
    exact (Higher.Glued.VCount.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Higher.Glued.VCount.threshold;omega)]
  exact (Higher.Glued.VCount.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Higher.Glued.inside x) : middle p d t x = Higher.Glued.assign p x := by
  unfold Higher.Glued.inside at b
  rw [middle,if_pos (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Higher.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Higher.Glued.Labels (total t p d) (Higher.Glued.ind 1836) p 3 ∧
    Higher.Glued.Labels (total t p d) (Higher.Glued.ind 2220) p 5 :=
  (Higher.Glued.extendLabels (n:=1836) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Higher.Glued.VCount.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Higher.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)
end Q7.VReach
end
section
namespace Higher.Glued
open Q7.Orbit001247
open Q7.VReach (middle basePhysical)
variable {p : Path}
theorem phaseV (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.VReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1708+x,1708+z]) := by
  let f := Q7.VReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.VReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1708+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.VReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1708+x) (by simp) (negOk h)
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+x) (by simp) (posOk h)
          · exact anyOk (x:=1708+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem mustExit (S : Nat → Prop)
    (a : ∃ i, S (idAt p i)) (b : ∃ i, ¬ S (idAt p i)) :
    ∃ i j, S (idAt p i) ∧ ¬ S (idAt p j) ∧ near (idAt p i) (idAt p j) := by
  apply Classical.byContradiction
  intro no
  have same (i j : Fin 52) (e : i.val + 1 = j.val) : S (idAt p i) ↔ S (idAt p j) := by
    constructor
    · intro mem
      exact Classical.byContradiction fun n => no ⟨i,j,mem,n,(edge h _ _).mpr (.inl e)⟩
    · intro mem
      exact Classical.byContradiction fun n => no ⟨j,i,mem,n,(edge h _ _).mpr (.inr e)⟩
  have flat (n : Nat) (l : n < 52) : S (idAt p 0) ↔ S (idAt p ⟨n,l⟩) := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (ih (by omega)).trans (same ⟨n,by omega⟩ _ rfl)
  obtain ⟨i,si⟩ := a
  obtain ⟨j,sj⟩ := b
  exact sj ((flat j.val j.isLt).mp ((flat i.val i.isLt).mpr si))
include h in
theorem leavePort (x : Nat) (a : x ∈ d) (ys : List Nat)
    (cover : ∀ v : Fin 128, project (v.val+1) ≠ x →
      (near (slot x 0) (v.val+1) ∨ near (slot x 1) (v.val+1)) → v.val+1 ∈ ys) :
    Valid (total t p d) (lits pos ys) := by
  have z : ∃ i, project (idAt p i) = x := by
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports x).mp a
    exact ⟨i,(proj p i).trans e⟩
  have out : ∃ i, project (idAt p i) ≠ x := by
    by_cases eq : x = 0
    · obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 48).mp (h.sub (by decide))
      exact ⟨i,by rw [proj,e,eq]; decide⟩
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 0).mp (h.sub (by decide))
    exact ⟨i,by rw [proj,e];exact Ne.symm eq⟩
  obtain ⟨i,j,u,v,b⟩ := mustExit h (fun y => project y = x) z out
  have l := bounds p j
  unfold inside at l
  have e : idAt p i = slot x (sheet (idAt p i)) := by rw [←u,inv (bounds _ _)]
  rw [e] at b
  have w := layer_lt p i
  rw [←side] at w
  have mem : idAt p j ∈ ys := by
    have q := cover ⟨idAt p j - 1,by omega⟩
    simp only [Nat.sub_add_cancel l.1] at q
    apply q v
    rcases (show sheet (idAt p i) = 0 ∨ sheet (idAt p i) = 1 by omega) with c|c
    · exact .inl (by rw [←c];exact b)
    exact .inr (by rw [←c];exact b)
  apply anyOk (g:=pos) mem
  apply posOk
  rw [beforeF (by omega)]
  exact (hit (bounds _ _)).mpr ⟨j,rfl⟩
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV Higher
variable {p : Path}
set_option maxHeartbeats 5000000 in
def N0 : List Nat := [1,2,4,8,16,32]
set_option maxHeartbeats 5000000 in
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
set_option maxHeartbeats 5000000 in
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t r : List Nat} {ps : List (Nat × Nat)}
set_option maxHeartbeats 3000000 in
def Fit (r : List Nat) (ps : List (Nat × Nat)) (d : List Nat) :=
  ∃ a ∈ ps, ∀ x, x ∈ d ↔ x ∈ r ++ [a.1,a.2]
set_option maxHeartbeats 3000000 in
theorem pc (fit : Fit r ps d) (xs ys : List Nat)
    (ok : ∀ a ∈ ps, (∃ x ∈ xs, x<64 ∧ x ∉ r++[a.1,a.2]) ∨
      (∃ y ∈ ys, y<64 ∧ y ∈ r++[a.1,a.2])) :
    Valid (total t p d) (lits (fun x => neg (D x)) xs ||| lits (fun x => pos (D x)) ys) := by
  obtain ⟨a,b,e⟩ := fit
  rcases ok a b with ⟨x,u,l,v⟩|⟨x,u,l,v⟩
  · apply left;apply anyOk (g:=fun x => neg (D x)) u
    exact negOk (fun h => v ((e x).mp ((delta x l).mp h)))
  apply right;apply anyOk (g:=fun x => pos (D x)) u
  exact posOk ((delta x l).mpr ((e x).mpr v))
variable (h : Physical d t p)
include h in
set_option maxHeartbeats 3000000 in
theorem bothC (x : Nat) (b : x<64) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| pos (D x)) := by
  by_cases a : x ∈ d
  · exact right (posOk ((delta x b).mpr a))
  exact left (absent h x b a)
include h in
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.VCount.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))
end Q7.VReach
end
section
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^5722-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
end
section
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
end
section
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
end
section
open Replay

set_option maxRecDepth 150000 in
set_option maxHeartbeats 60000000 in
def mask : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| mask n (v/8192)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 60000000 in
def tip (v : Nat) : Store := .tip (mask 12 v)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 60000000 in
def node := Store.fork
set_option maxRecDepth 150000 in
set_option maxHeartbeats 60000000 in
def a0 : Store := (node (node (node (node (node (node (node (node (node (node (node (tip 2) (tip 177859863307)) (tip 4456903)) (node (tip 70925010329689) (tip 71143744189))) (node (node (node (tip 106107234623521) (tip 27659529)) (tip 141303419363565)) (node (tip 4407683) (tip 14976765)))) (node (node (node (node (tip 4210967) (tip 24365943)) (tip 4424157)) (node (tip 65428660183123) (tip 95708586703))) (node (node (tip 4309323) (tip 585)) (node (tip 123708011454609) (tip 19286283))))) (node (node (node (node (node (tip 37934560485379) (tip 191149040405)) (tip 4456913)) (node (tip 891386950410734484999266664520) (tip 47648522262))) (node (node (tip 109406709145607) (tip 4440571)) (node (tip 985462536780692576485103419406) (tip 136649990893)))) (node (node (node (node (tip 727958917284660587363893002246) (tip 25988157)) (tip 1193447346517305449837751713954)) (node (tip 4243837) (tip 48856629288))) (node (node (tip 51132995625029) (tip 683)) (node (tip 106115557171265) (tip 169134646021)))))) (node (node (node (node (node (node (tip 72020360486915) (tip 183229227791)) (tip 129206240501835)) (node (tip 124802288082979) (tip 76781576897))) (node (node (tip 108308674027589) (tip 1242968575382764907675556429942)) (node (tip 92919001391241) (tip 130877924073)))) (node (node (node (node (tip 18144022421519) (tip 25021383)) (tip 141302345474257)) (node (tip 931005867666333557036501762136) (tip 48588161060))) (node (node (tip 116006194946131) (tip 641)) (node (tip 97318524510375) (tip 161214833407))))) (node (node (node (node (node (tip 4309265) (tip 196384170777)) (tip 119311307530437)) (node (tip 4260207) (tip 10994967))) (node (node (tip 111606537756747) (tip 140204578889967)) (node (tip 1010224360840251973481320841240) (tip 17991789)))) (node (node (node (node (tip 777463219196383572383053987866) (tip 26676369)) (tip 4456937)) (node (tip 70927023743041) (tip 114635596509))) (node (node (tip 50033349713947) (tip 63089697463)) (node (tip 125908377182277) (tip 21318147))))))) (node (node (node (node (node (node (node (tip 68) (tip 22039131)) (tip 120410282221643)) (node (tip 124801751228515) (tip 73962660543))) (node (node (tip 45634766282819) (tip 135805995344083)) (node (tip 4538755) (tip 15320871)))) (node (node (node (node (tip 4210971) (tip 202156237597)) (tip 4522463)) (node (tip 4211063) (tip 48453926946))) (node (node (tip 61028197556295) (tip 607)) (node (tip 1049843277800734667185996464168) (tip 51407077454))))) (node (node (node (node (node (tip 41233498071043) (tip 23661345)) (tip 133605361344595)) (node (tip 58830516477995) (tip 47782756376))) (node (node (tip 4211015) (tip 141304224653533)) (node (tip 116008477155459) (tip 17303577)))) (node (node (node (node (tip 31339638579237) (tip 215579648807)) (tip 134705544192197)) (node (tip 945862961489598557730858844222) (tip 111816680155))) (node (node (tip 851768033450251791294591041608) (tip 9328181252)) (node (tip 141300197630017) (tip 20990427)))))) (node (node (node (node (node (node (tip 4235779) (tip 22989519)) (tip 130305886871749)) (node (tip 57731139264581) (tip 47514288148))) (node (node (tip 4227397) (tip 136905775325305)) (node (tip 111611906973827) (tip 16336803)))) (node (node (node (node (tip 35736342732817) (tip 25644051)) (tip 133606032564323)) (node (tip 70926889607261) (tip 48722395174))) (node (node (tip 836881924263577371784019197970) (tip 671)) (node (tip 106115557187757) (tip 20023653))))) (node (node (node (node (node (tip 683387635040034771392100712452) (tip 53286355050)) (tip 1168690358751333830316596461656)) (node (tip 70926084186193) (tip 11339073))) (node (node (tip 111607611482123) (tip 141304358772929)) (node (tip 121506840682637) (tip 18663615)))) (node (node (node (node (tip 106107234672689) (tip 54494462076)) (tip 4440557)) (node (tip 80823433879683) (tip 49393565744))) (node (node (tip 866625127531766708720460546126) (tip 8340435)) (node (tip 118211393151047) (tip 52212482138)))))))) (node (node (node (node (node (node (node (node (tip 82) (tip 22006359)) (tip 119310502125765)) (node (tip 53332555800609) (tip 47111585806))) (node (node (node (tip 106111529656353) (tip 229271528241)) (tip 141303419347153)) (node (tip 4473219) (tip 15009537)))) (node (node (node (node (tip 31337759301653) (tip 201887769373)) (tip 1183547452611514839356069757022)) (node (tip 4227445) (tip 98259034833))) (node (node (tip 59928551710789) (tip 597)) (node (tip 124806583574659) (tip 158261682941))))) (node (node (node (node (node (tip 39034206347267) (tip 53017886822)) (tip 117112149532755)) (node (tip 4309353) (tip 10355913))) (node (node (tip 807167736395659413314345648134) (tip 141304224768237)) (node (tip 88520417992841) (tip 16992243)))) (node (node (node (node (tip 742816009595297080363077369868) (tip 26020929)) (tip 4506083)) (node (tip 70927023824991) (tip 109266232025))) (node (node (tip 52232641470535) (tip 5161585)) (node (tip 106115288670273) (tip 169403114245)))))) (node (node (node (node (node (node (tip 74225826193411) (tip 22678185)) (tip 4489675)) (node (tip 4243811) (tip 79332025027))) (node (node (tip 110514139635781) (tip 4522487)) (node (tip 4424073) (tip 50064736314)))) (node (node (node (node (tip 4210975) (tip 25332717)) (tip 4456929)) (node (tip 935958232212611422703374385242) (tip 12682725))) (node (node (tip 116004315881491) (tip 655)) (node (tip 106114751766697) (tip 19990881))))) (node (node (node (node (node (tip 45631544647683) (tip 196652639001)) (tip 119311441748167)) (node (tip 70926084202605) (tip 11027739))) (node (node (tip 111607611514955) (tip 4432411)) (node (tip 4538777) (tip 18335895)))) (node (node (node (node (tip 35738221912093) (tip 26987703)) (tip 138004481728715)) (node (tip 70926889394241) (tip 14304939))) (node (node (tip 4243805) (tip 8029101)) (node (tip 113812943986759) (tip 21350919))))))) (node (node (node (node (node (node (node (tip 72019286728707) (tip 182960759567)) (tip 129206509461579)) (node (tip 124802288115811) (tip 9339981))) (node (node (tip 108306794848261) (tip 4440565)) (node (tip 109410601984131) (tip 15648591)))) (node (node (node (node (tip 703197093815532108165379424268) (tip 24988611)) (tip 123710025179345)) (node (tip 70926621122665) (tip 101077951187))) (node (node (tip 4260177) (tip 5120192)) (node (tip 4555179) (tip 160946365183))))) (node (node (node (node (node (tip 673463561658670717739598970888) (tip 194102190871)) (tip 4407763)) (node (tip 4292973) (tip 10683633))) (node (node (tip 48933166964805) (tip 141304358985951)) (node (tip 1005271995260933923337441165334) (tip 144569803507)))) (node (node (node (node (tip 31339772796967) (tip 215848117031)) (tip 135805190037703)) (node (tip 4292991) (tip 112085148379))) (node (node (tip 4325721) (tip 7357109)) (node (tip 117111478853701) (tip 21023199)))))) (node (node (node (node (node (node (tip 4366867) (tip 23300853)) (tip 131405532717255)) (node (tip 57731273482311) (tip 10028193))) (node (node (tip 109408319774791) (tip 4424185)) (node (tip 97318390079629) (tip 16648137)))) (node (node (node (node (tip 4243749) (tip 210344518435)) (tip 127008828055651)) (node (tip 70926889492573) (tip 13010445))) (node (node (tip 4243795) (tip 679)) (node (tip 106115691388993) (tip 20334987))))) (node (node (node (node (node (tip 4276501) (tip 24333171)) (tip 122610245066955)) (node (tip 4260209) (tip 48185458718))) (node (node (tip 129206240239691) (tip 141303956250817)) (node (tip 123708011454623) (tip 18974949)))) (node (node (node (node (tip 106107234656305) (tip 223902163757)) (tip 4407791)) (node (tip 80823433846787) (tip 14665431))) (node (node (tip 4325727) (tip 68593296059)) (node (tip 118210855755847) (tip 21678639))))))))) (node (node (node (node (node (node (node (node (node (tip 74) (tip 21989973)) (tip 4506055)) (node (tip 70925010329681) (tip 71277978301))) (node (node (node (tip 106107234557985) (tip 54762930304)) (tip 141303419363537)) (node (tip 4440451) (tip 14993151)))) (node (node (node (node (tip 4276503) (tip 53420589164)) (tip 4489693)) (node (tip 63228563054643) (tip 11978127))) (node (node (tip 44535388921925) (tip 591)) (node (tip 124805778268291) (tip 158127448829))))) (node (node (node (node (node (tip 39033266823171) (tip 191283274517)) (tip 120410819158099)) (node (tip 4260201) (tip 10339527))) (node (node (tip 109407246016519) (tip 4588027)) (node (tip 88520417992845) (tip 16975857)))) (node (node (node (node (tip 732911281978543932467369508872) (tip 26004543)) (tip 4440547)) (node (tip 4292989) (tip 13321779))) (node (node (tip 46734814781461) (tip 685)) (node (tip 106115556974657) (tip 169268880133)))))) (node (node (node (node (node (node (tip 72020360519683) (tip 22645413)) (tip 4407755)) (node (tip 127008827564131) (tip 9667701))) (node (node (tip 108308673896453) (tip 4456951)) (node (tip 970605442699177659059233914888) (tip 131012158185)))) (node (node (node (node (tip 52229017165839) (tip 53689057392)) (tip 1188499817268455153417691201632)) (node (tip 4260217) (tip 12666339))) (node (node (tip 116004584349779) (tip 653)) (node (tip 106114751783085) (tip 51541311568))))) (node (node (node (node (node (tip 45631141994499) (tip 196518404889)) (tip 134704470319301)) (node (tip 4309359) (tip 11011353))) (node (node (tip 111605598216203) (tip 140204578824415)) (node (tip 4424089) (tip 18303123)))) (node (node (node (node (tip 4243771) (tip 54360227962)) (tip 130307900334283)) (node (tip 70926889590849) (tip 114769830621))) (node (node (tip 861672762837928402911926845516) (tip 8012715)) (node (tip 4424133) (tip 21334533))))))) (node (node (node (node (node (node (node (tip 72018481422339) (tip 22317693)) (tip 112713566085195)) (node (tip 124801348558883) (tip 74096894655))) (node (node (tip 108307600187461) (tip 1238016210762704572061983604852)) (node (tip 4571523) (tip 15337257)))) (node (node (node (node (tip 51129505521691) (tip 202290471709)) (tip 123710025212113)) (node (tip 70926621139049) (tip 100943717075))) (node (node (tip 831958574674898568059919368264) (tip 613)) (node (tip 1054795642051833100826722779178) (tip 160812131071))))) (node (node (node (node (node (tip 673482905652448238364382035976) (tip 23677731)) (tip 133604823949395)) (node (tip 4227437) (tip 10667247))) (node (node (tip 4309319) (tip 141304358985975)) (node (tip 116008879808643) (tip 17336349)))) (node (node (node (node (tip 4227381) (tip 215713882919)) (tip 128108608643271)) (node (tip 4211071) (tip 111950914267))) (node (node (tip 4260185) (tip 734096635537178628)) (node (tip 116012101443779) (tip 21006813)))))) (node (node (node (node (node (node (tip 4301323) (tip 23022291)) (tip 114912858300615)) (node (tip 64328209031237) (tip 10011807))) (node (node (tip 109406709162055) (tip 141303956283609)) (node (tip 980510172677150081035275370508) (tip 50198970428)))) (node (node (node (node (tip 29140078370853) (tip 210210284323)) (tip 129208120270947)) (node (tip 70926889558125) (tip 12994059))) (node (node (tip 133604823687251) (tip 673)) (node (tip 106115691405471) (tip 20302215))))) (node (node (node (node (node (tip 4227349) (tip 24316785)) (tip 4456921)) (node (tip 911196409186092210184164016208) (tip 11355459))) (node (node (tip 113813077221451) (tip 141304224686273)) (node (tip 4571549) (tip 153026552569)))) (node (node (node (node (tip 106111529656383) (tip 27315423)) (tip 4506093)) (node (tip 80823165411331) (tip 14649045))) (node (node (tip 4260191) (tip 68459061947)) (node (tip 113812809244743) (tip 21662253)))))))) (node (node (node (node (node (node (node (node (tip 98) (tip 22022745)) (tip 110514274869385)) (node (tip 70925010280529) (tip 73828426431))) (node (node (tip 141300197236801) (tip 4456945)) (node (tip 4505987) (tip 49662033972)))) (node (node (node (node (tip 48930482233365) (tip 202022003485)) (tip 4456927)) (node (tip 4276597) (tip 98393268945))) (node (node (tip 44535523139655) (tip 601)) (node (tip 4407719) (tip 158395917053))))) (node (node (node (node (node (tip 41232558546947) (tip 23644959)) (tip 133605092909139)) (node (tip 61030076801099) (tip 10372299))) (node (node (tip 118210855362631) (tip 141304224719085)) (node (tip 88520417976457) (tip 17008629)))) (node (node (node (node (tip 757673105447726451012919377938) (tip 54091759734)) (tip 128108474425541)) (node (tip 70927023792223) (tip 48990863402))) (node (node (tip 47834326425623) (tip 133)) (node (tip 141300197695553) (tip 51944013910)))))) (node (node (node (node (node (node (tip 80822896058371) (tip 22694571)) (tip 114912724082885)) (node (tip 4309347) (tip 79466259139))) (node (node (tip 117111209500741) (tip 141303956300009)) (node (tip 111610027925635) (tip 16320417)))) (node (node (node (node (tip 35736342749201) (tip 207659836193)) (tip 127008962797667)) (node (tip 4243835) (tip 12699111))) (node (node (tip 116004584316947) (tip 657)) (node (tip 4424117) (tip 20007267))))) (node (node (node (node (node (tip 29139004497941) (tip 196786873113)) (tip 135804116164807)) (node (tip 70926084202577) (tip 48051224604))) (node (node (tip 111607611613259) (tip 141304358969537)) (node (tip 4407707) (tip 18630843)))) (node (node (node (node (tip 106107234672701) (tip 27004089)) (tip 1218209169838954549289179250796)) (node (tip 70926620958785) (tip 117320278751))) (node (node (tip 4325725) (tip 65908613817)) (node (tip 127007083520071) (tip 21367305))))))) (node (node (node (node (node (node (node (tip 72018749874179) (tip 183094993679)) (tip 129207314767947)) (node (tip 124802288148579) (tip 76647342785))) (node (node (tip 108308673962053) (tip 4588021)) (node (tip 109411541508227) (tip 49930502200)))) (node (node (node (node (tip 18144022454295) (tip 25004997)) (tip 141302345490641)) (node (tip 70926621024345) (tip 101212185299))) (node (node (tip 116004315897939) (tip 5169350)) (node (tip 103915460059277) (tip 161080599295))))) (node (node (node (node (node (tip 4260113) (tip 53152120936)) (tip 4473299)) (node (tip 906244044492249402425136169038) (tip 10700019))) (node (node (tip 40136939708425) (tip 141304358953183)) (node (tip 119309428007049) (tip 144838271731)))) (node (node (node (node (tip 34638307581975) (tip 26643597)) (tip 1208304440598833875863278780520)) (node (tip 70927023841345) (tip 13977219))) (node (node (tip 52232909905995) (tip 7684995)) (node (tip 117111747289157) (tip 172356264711)))))) (node (node (node (node (node (node (tip 37933755179011) (tip 191014806293)) (tip 1148880900271092483464258715728)) (node (tip 65427854876743) (tip 10044579))) (node (node (tip 109407246082119) (tip 1252872095844639916863203786874)) (node (tip 4571533) (tip 16664523)))) (node (node (node (node (tip 727958917284696619459446849542) (tip 53957525620)) (tip 129207851311203)) (node (tip 940910596906454230462402232412) (tip 13026831))) (node (node (tip 4325715) (tip 681)) (node (tip 106115691192385) (tip 51809779796))))) (node (node (node (node (node (tip 688339999733990169691568619526) (tip 24349557)) (tip 120410684874907)) (node (tip 4334095) (tip 11666793))) (node (node (tip 4243787) (tip 141303419248833)) (node (tip 123708011454621) (tip 19007721)))) (node (node (node (node (tip 106111529656381) (tip 27643143)) (tip 4489711)) (node (tip 89620063739907) (tip 120273429217))) (node (node (tip 70925010329693) (tip 8668155)) (node (tip 1124119076801887445821395845254) (tip 21695025)))))))))) (node (node (node (node (node (node (node (node (node (node (tip 130) (tip 52346716252)) (tip 4473287)) (node (tip 53332690018337) (tip 8700927))) (node (node (node (tip 106111529656377) (tip 226586845999)) (tip 141303419363561)) (node (tip 4432411) (tip 122689643235)))) (node (node (node (node (tip 4260119) (tip 199605789467)) (tip 4440541)) (node (tip 67627683438675) (tip 48319692832))) (node (node (tip 4342091) (tip 39595532319)) (node (tip 124805644050563) (tip 19302669))))) (node (node (node (node (node (tip 37935634227203) (tip 23350011)) (tip 118211795902547)) (node (tip 4227433) (tip 10323141))) (node (node (tip 109408319889479) (tip 4489723)) (node (tip 4407695) (tip 50333204542)))) (node (node (node (node (tip 4210983) (tip 212894966565)) (tip 4407779)) (node (tip 4268551) (tip 13305393))) (node (node (tip 64327135158341) (tip 45904535677)) (node (tip 106115557105729) (tip 20662707)))))) (node (node (node (node (node (node (tip 72019286777859) (tip 52615184480)) (tip 1134023806189564057438731649162)) (node (tip 876496006111077417330701516834) (tip 47380054034))) (node (node (tip 108307600154629) (tip 4407799)) (node (tip 970605443289473469417939566600) (tip 15992697)))) (node (node (node (node (tip 52229017165847) (tip 204975153951)) (tip 1188490447982663666200514658400)) (node (tip 4227449) (tip 12649953))) (node (node (tip 116004181663763) (tip 43756789853)) (node (tip 105015105904783) (tip 161349067519))))) (node (node (node (node (node (tip 4374801) (tip 23989065)) (tip 121510330785989)) (node (tip 4292975) (tip 90070753995))) (node (node (tip 111607611498571) (tip 140204578889951)) (node (tip 1010214688548219814063071363096) (tip 18008175)))) (node (node (node (node (tip 4211003) (tip 218532799273)) (tip 138004616012003)) (node (tip 70927023611969) (tip 14009991))) (node (node (tip 861672761804897222335639683100) (tip 46708883464)) (node (tip 1119166712108040133912984830084) (tip 174638244617))))))) (node (node (node (node (node (node (node (tip 196) (tip 52480950366)) (tip 129206375243851)) (node (tip 124802288099427) (tip 9045033))) (node (node (tip 108307063316549) (tip 138005018599635)) (node (tip 4563499) (tip 125508559589)))) (node (node (node (node (tip 18143888236565) (tip 24693663)) (tip 123710025212121)) (node (tip 4276599) (tip 12322233))) (node (node (tip 43435743043599) (tip 41072107573)) (node (tip 4424105) (tip 19630389))))) (node (node (node (node (node (tip 41234571812867) (tip 193833722647)) (tip 120410684416083)) (node (tip 901291679798411096616602468428) (tip 10650861))) (node (node (tip 4260167) (tip 4465183)) (node (tip 116008611373187) (tip 17319963)))) (node (node (node (node (tip 762625470141591779518863261732) (tip 26332263)) (tip 125909316706469)) (node (tip 945862961526514566075975057502) (tip 13665885))) (node (node (tip 4227417) (tip 80814775779332)) (node (tip 141300197498945) (tip 171953562375)))))) (node (node (node (node (node (node (tip 4268551) (tip 23005905)) (tip 112713566560397)) (node (tip 59930162520133) (tip 9995421))) (node (node (tip 4309317) (tip 141303956283625)) (node (tip 980510172677204124230803816460) (tip 133831074539)))) (node (node (node (node (tip 35736342700049) (tip 25660437)) (tip 125909316427875)) (node (tip 68727732084829) (tip 12977673))) (node (node (tip 118211660669011) (tip 45099130993)) (node (tip 106115557187741) (tip 164033749761))))) (node (node (node (node (node (tip 33538661654549) (tip 24300399)) (tip 4424153)) (node (tip 70926084153425) (tip 92889670349))) (node (node (tip 817072465783336024931681452042) (tip 141304224751809)) (node (tip 1020129090227915072650104373276) (tip 152892318457)))) (node (node (node (node (tip 106107234672673) (tip 27299037)) (tip 4489709)) (node (tip 76425118900227) (tip 14632659))) (node (node (tip 4211039) (tip 8356821)) (node (tip 127007486173255) (tip 21645867)))))))) (node (node (node (node (node (node (node (node (tip 210) (tip 180276077325)) (tip 128106595147973)) (node (tip 70925010313297) (tip 9012261))) (node (node (node (tip 792320313167227029817276104736) (tip 3417)) (tip 1228113899115955198964373520496)) (node (tip 4497955) (tip 122958111459)))) (node (node (node (node (tip 48930482233367) (tip 24660891)) (tip 4407775)) (node (tip 4243829) (tip 12010899))) (node (node (tip 42336231399437) (tip 40266702889)) (node (tip 1044890912811712427400822308902) (tip 19335441))))) (node (node (node (node (node (tip 39035280089091) (tip 23628573)) (tip 120410953375827)) (node (tip 59930565173323) (tip 84835623623))) (node (node (tip 113812808785991) (tip 141304224768221)) (node (tip 97316511015049) (tip 139200439023)))) (node (node (node (node (tip 4227373) (tip 213163434789)) (tip 4555235)) (node (tip 70927023792239) (tip 13354551))) (node (node (tip 65426781003847) (tip 2163392811492445440261135065858036871672676356)) (node (tip 106115288539201) (tip 169537348357)))))) (node (node (node (node (node (node (tip 76424849481731) (tip 185779675921)) (tip 4506059)) (node (tip 4276579) (tip 9700473))) (node (node (tip 112713162924101) (tip 141303956300021)) (node (tip 111609893707907) (tip 16304031)))) (node (node (node (node (tip 35736342749213) (tip 25349103)) (tip 4563499)) (node (tip 4211067) (tip 103896867541))) (node (node (tip 116006194995283) (tip 44025258081)) (node (tip 1079540540559590555808458506292) (tip 163765281537))))) (node (node (node (node (node (tip 45633155260419) (tip 24021837)) (tip 122609976631495)) (node (tip 70926084202601) (tip 90339222219))) (node (node (tip 111605732433931) (tip 141304359002305)) (node (tip 1015176724501054596763341635610) (tip 51004375112)))) (node (node (node (node (tip 35738356211743) (tip 221083247403)) (tip 129207851638955)) (node (tip 70926621089857) (tip 14321325))) (node (node (tip 4292957) (tip 65774379705)) (node (tip 118210990497863) (tip 174906712841))))))) (node (node (node (node (node (node (node (tip 72020360470531) (tip 22350465)) (tip 113813077712971)) (node (tip 124801482776611) (tip 9356367))) (node (node (tip 108307600220229) (tip 4473333)) (node (tip 109411004637315) (tip 15664977)))) (node (node (node (node (tip 4292893) (tip 204706685727)) (tip 141302345490649)) (node (tip 70926621122649) (tip 12355005))) (node (node (tip 4292945) (tip 5169222)) (node (tip 97318390292645) (tip 19663161))))) (node (node (node (node (node (tip 4227345) (tip 194236424983)) (tip 4440531)) (node (tip 4309357) (tip 87520305865))) (node (node (tip 57729259987013) (tip 141304358953199)) (node (tip 4407703) (tip 144704037619)))) (node (node (node (node (tip 31339772698647) (tip 54225993848)) (tip 127008828350631)) (node (tip 4325759) (tip 49125097516))) (node (node (tip 51133398278219) (tip 46574649350)) (node (tip 125907571875909) (tip 172222030599)))))) (node (node (node (node (node (node (tip 4399639) (tip 23317239)) (tip 113813078204559)) (node (tip 61029808365639) (tip 82150941381))) (node (node (tip 109406306492423) (tip 4497955)) (node (tip 4440461) (tip 136381522669)))) (node (node (node (node (tip 30239724216359) (tip 210478752547)) (tip 133606435217507)) (node (tip 68727329366109) (tip 106581549783))) (node (node (tip 4276563) (tip 45636067449)) (node (tip 106115691323457) (tip 20351373))))) (node (node (node (node (node (tip 4325653) (tip 199337321243)) (tip 138003407855819)) (node (tip 4292977) (tip 11650407))) (node (node (tip 4211019) (tip 141303956119745)) (node (tip 106113677893785) (tip 18991335)))) (node (node (node (node (tip 106107234656289) (tip 54628696190)) (tip 4456943)) (node (tip 89619526868995) (tip 120139195105))) (node (node (tip 4391263) (tip 46977351692)) (node (tip 127006948778055) (tip 177591395083))))))))) (node (node (node (node (node (node (node (node (node (tip 202) (tip 180141843213)) (tip 114912455614661)) (node (tip 70925010313305) (tip 71412212413))) (node (node (node (tip 106111529656369) (tip 27987249)) (tip 141303419347177)) (node (tip 4465183) (tip 122823877347)))) (node (node (node (node (tip 18143619768341) (tip 24644505)) (tip 4522461)) (node (tip 921101138278652443468940214356) (tip 11994513))) (node (node (tip 51132458688581) (tip 39998234661)) (node (tip 124806046703747) (tip 19319055))))) (node (node (node (node (node (tip 39033669476355) (tip 191417508629)) (tip 133604958691411)) (node (tip 4276585) (tip 84701389511))) (node (node (tip 109408319758343) (tip 141304224768245)) (node (tip 97316511015053) (tip 139066204911)))) (node (node (node (node (tip 4276521) (tip 213029200677)) (tip 4473315)) (node (tip 70927023825007) (tip 13338165))) (node (node (tip 48934106587207) (tip 624)) (node (tip 141300197728321) (tip 20679093)))))) (node (node (node (node (node (node (tip 72020360585219) (tip 22661799)) (tip 4440523)) (node (tip 4211043) (tip 9684087))) (node (node (tip 802215371701812101405934632964) (tip 4473335)) (node (tip 88520954880137) (tip 131146392297)))) (node (node (node (node (tip 708130114515538858400140148750) (tip 25316331)) (tip 4424161)) (node (tip 4301323) (tip 103762633429))) (node (node (tip 116006194962515) (tip 43891023967)) (node (tip 106114751783057) (tip 163631047425))))) (node (node (node (node (node (tip 45631276212227) (tip 24005451)) (tip 117112149942421)) (node (tip 4391279) (tip 90204988107))) (node (node (tip 111606537773131) (tip 140204310388959)) (node (tip 4456857) (tip 18319509)))) (node (node (node (node (tip 35738221977629) (tip 26971317)) (tip 131407411962059)) (node (tip 70926889525313) (tip 49259331630))) (node (node (tip 4227421) (tip 8012473)) (node (tip 4587973) (tip 174772478729))))))) (node (node (node (node (node (node (node (tip 72018749857795) (tip 22334079)) (tip 120410416439371)) (node (tip 124801751244899) (tip 47245819920))) (node (node (tip 108308673929285) (tip 4424181)) (node (tip 4596271) (tip 15632205)))) (node (node (node (node (tip 51129505521685) (tip 53554823278)) (tip 141302345490653)) (node (tip 70926621139033) (tip 12338619))) (node (node (tip 4227409) (tip 5120064)) (node (tip 4407723) (tip 19646775))))) (node (node (node (node (node (tip 673482905652448230117843501064) (tip 193967956759)) (tip 1153833264669805404291069395090)) (node (tip 4243821) (tip 87386071753))) (node (node (tip 44535120453701) (tip 141304358985967)) (node (tip 116010490421379) (tip 50601672770)))) (node (node (node (node (tip 4243765) (tip 26348649)) (tip 131407143526599)) (node (tip 4235779) (tip 13682271))) (node (node (tip 4276569) (tip 46440415236)) (node (tip 112713432342597) (tip 172087796487)))))) (node (node (node (node (node (node (tip 4334095) (tip 52883652708)) (tip 122609439695047)) (node (tip 55531981545509) (tip 82016707269))) (node (node (tip 109407246032967) (tip 1247920940039696207939779362936)) (node (tip 980510172086854270676569718796) (tip 16631751)))) (node (node (node (node (tip 723006552590849306451524206596) (tip 25676823)) (tip 133606166782051)) (node (tip 70926889558109) (tip 106447315671))) (node (node (tip 4211027) (tip 45501833335)) (node (tip 106115691421761) (tip 20318601))))) (node (node (node (node (node (tip 4243733) (tip 199203087131)) (tip 121510733439179)) (node (tip 4227441) (tip 93023904461))) (node (node (tip 120410147086411) (tip 141304224555201)) (node (tip 106113677910173) (tip 18958563)))) (node (node (node (node (tip 106107234656313) (tip 27331809)) (tip 1223161534459014884902752075886)) (node (tip 89619258433539) (tip 120004960993))) (node (node (tip 4292959) (tip 8373207)) (node (tip 127008023044167) (tip 177457160971)))))))) (node (node (node (node (node (node (node (node (tip 226) (tip 180410311437)) (tip 113813212454987)) (node (tip 124801482793059) (tip 9028647))) (node (node (tip 4325697) (tip 134706483716307)) (node (tip 4530727) (tip 15304485)))) (node (node (node (node (tip 698244729121558694917847531530) (tip 24677277)) (tip 4489695)) (node (tip 926053502972490749277473914966) (tip 98527503057))) (node (node (tip 52232104534087) (tip 40669405231)) (node (tip 97318121824393) (tip 158530151165))))) (node (node (node (node (node (tip 41232692764675) (tip 193699488535)) (tip 118211661160531)) (node (tip 67627146567755) (tip 84969857735))) (node (node (tip 127006948515911) (tip 141304224719069)) (node (tip 97316510998665) (tip 139334673135)))) (node (node (node (node (tip 4210995) (tip 26315877)) (tip 130307497681093)) (node (tip 70927023726687) (tip 13649499))) (node (node (tip 851768032564776548909739212824) (tip 1105924)) (node (tip 106114751668289) (tip 20974041)))))) (node (node (node (node (node (node (tip 89618989211651) (tip 22973133)) (tip 121509793849541)) (node (tip 4358499) (tip 79600493251))) (node (node (tip 125907302654021) (tip 141303956299993)) (node (tip 111610833232003) (tip 133696840427)))) (node (node (node (node (tip 35736342732825) (tip 53823291506)) (tip 129207986053219)) (node (tip 70926889607277) (tip 104031101653))) (node (node (tip 116006194929683) (tip 44964896879)) (node (tip 136905775063223) (tip 163899515649))))) (node (node (node (node (node (tip 683387635040142857783157604356) (tip 24038223)) (tip 118211661586583)) (node (tip 70926084186217) (tip 11322687))) (node (node (tip 111606537740299) (tip 141304358904001)) (node (tip 86322065875085) (tip 18647229)))) (node (node (node (node (tip 106107234672697) (tip 221217481515)) (tip 4424173)) (node (tip 70926084087873) (tip 14337711))) (node (node (tip 866625126424957557949212508190) (tip 46843117578)) (node (tip 110514274361415) (tip 175040946953))))))) (node (node (node (node (node (node (node (tip 72019286745091) (tip 22366851)) (tip 120410147479627)) (node (tip 124801751212067) (tip 9372753))) (node (node (tip 108307063283717) (tip 1242968575345848894931856703606)) (node (tip 109412615250051) (tip 15976311)))) (node (node (node (node (tip 52229017165851) (tip 204840919839)) (tip 141302345474265)) (node (tip 136897318690905) (tip 101346419411))) (node (node (tip 116004584333395) (tip 42951385169)) (node (tip 97318390243469) (tip 19679547))))) (node (node (node (node (node (tip 4292881) (tip 23972679)) (tip 4522451)) (node (tip 4211055) (tip 47916990490))) (node (node (tip 111605732450379) (tip 141304358887647)) (node (tip 1010224360840251973481186525208) (tip 17975403)))) (node (node (node (node (tip 35737953542185) (tip 26659983)) (tip 4424169)) (node (tip 70927023808577) (tip 13993605))) (node (node (tip 67626072694859) (tip 7684791)) (node (tip 125907840311365) (tip 52078248024)))))) (node (node (node (node (node (node (tip 37934023614467) (tip 23333625)) (tip 4424145)) (node (tip 56631493189671) (tip 82285175493))) (node (node (tip 109408319823943) (tip 4407803)) (node (tip 985462537370988386843809071118) (tip 136515756781)))) (node (node (node (node (tip 727958917284696616160911966214) (tip 25971771)) (tip 133605897822307)) (node (tip 4227453) (tip 106715783895))) (node (node (tip 48933972369477) (tip 45770301563)) (node (tip 141300197744705) (tip 20646321))))) (node (node (node (node (node (tip 688339999733882083300511727622) (tip 199471555355)) (tip 1178595087991454503742496931932)) (node (tip 64329148555347) (tip 11683179))) (node (node (tip 4292939) (tip 39192829977)) (node (tip 123708011454617) (tip 51272843340)))) (node (node (node (node (tip 106107234623537) (tip 226452611887)) (tip 4506095)) (node (tip 955748349207967563039883952259) (tip 49527799858))) (node (node (tip 53332690051105) (tip 8684541)) (node (tip 4407751) (tip 177725629195)))))))))))
end
section
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 40 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
end
section
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
end
section
namespace Q7.VReach.PackedPin
open Replay
open CertV Q7.Orbit001247
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 2) (tip 177859863307)) (tip 4456903)) (node (tip 70925010329689) (tip 71143744189))) (node (node (node (tip 106107234623521) (tip 27659529)) (tip 141303419363565)) (node (tip 4407683) (tip 14976765)))) (node (node (node (node (tip 4210967) (tip 24365943)) (tip 4424157)) (node (tip 65428660183123) (tip 95708586703))) (node (node (tip 4309323) (tip 585)) (node (tip 123708011454609) (tip 19286283))))) :=
  ⟨⟨⟨⟨⟨(portPin h 0 0 (sub (by decide)) (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 44 17 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 62 20 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 52 19 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(pc (p:=p) (t:=t) fit [11] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 37934560485379) (tip 191149040405)) (tip 4456913)) (node (tip 891386950410734484999266664520) (tip 47648522262))) (node (node (tip 109406709145607) (tip 4440571)) (node (tip 985462536780692576485103419406) (tip 136649990893)))) (node (node (node (node (tip 727958917284660587363893002246) (tip 25988157)) (tip 1193447346517305449837751713954)) (node (tip 4243837) (tip 48856629288))) (node (node (tip 51132995625029) (tip 683)) (node (tip 106115557171265) (tip 169134646021))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(missingC h 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(missingC h 19 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),(pc (p:=p) (t:=t) fit [60] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72020360486915) (tip 183229227791)) (tip 129206240501835)) (node (tip 124802288082979) (tip 76781576897))) (node (node (tip 108308674027589) (tip 1242968575382764907675556429942)) (node (tip 92919001391241) (tip 130877924073)))) (node (node (node (node (tip 18144022421519) (tip 25021383)) (tip 141302345474257)) (node (tip 931005867666333557036501762136) (tip 48588161060))) (node (node (tip 116006194946131) (tip 641)) (node (tip 97318524510375) (tip 161214833407))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 46 17 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [117, 69, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 54 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(missingC h 17 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 57, 105] (by decide)),(pc (p:=p) (t:=t) fit [39] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4309265) (tip 196384170777)) (tip 119311307530437)) (node (tip 4260207) (tip 10994967))) (node (node (tip 111606537756747) (tip 140204578889967)) (node (tip 1010224360840251973481320841240) (tip 17991789)))) (node (node (node (node (tip 777463219196383572383053987866) (tip 26676369)) (tip 4456937)) (node (tip 70927023743041) (tip 114635596509))) (node (node (tip 50033349713947) (tip 63089697463)) (node (tip 125908377182277) (tip 21318147))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25, 21, 13, 61] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 59 20 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 2 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 68) (tip 22039131)) (tip 120410282221643)) (node (tip 124801751228515) (tip 73962660543))) (node (node (tip 45634766282819) (tip 135805995344083)) (node (tip 4538755) (tip 15320871)))) (node (node (node (node (tip 4210971) (tip 202156237597)) (tip 4522463)) (node (tip 4211063) (tip 48453926946))) (node (node (tip 61028197556295) (tip 607)) (node (tip 1049843277800734667185996464168) (tip 51407077454))))) :=
  ⟨⟨⟨⟨⟨(portPin h 33 0 (sub (by decide)) (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 45 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 37, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(missingC h 16 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(pc (p:=p) (t:=t) fit [22] [] (by decide +kernel))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(missingC h 38 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 41233498071043) (tip 23661345)) (tip 133605361344595)) (node (tip 58830516477995) (tip 47782756376))) (node (node (tip 4211015) (tip 141304224653533)) (node (tip 116008477155459) (tip 17303577)))) (node (node (node (node (tip 31339638579237) (tip 215579648807)) (tip 134705544192197)) (node (tip 945862961489598557730858844222) (tip 111816680155))) (node (node (tip 851768033450251791294591041608) (tip 9328181252)) (node (tip 141300197630017) (tip 20990427))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [109, 121, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(missingC h 11 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 118, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 65, 105] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55, 47, 31, 127] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4235779) (tip 22989519)) (tip 130305886871749)) (node (tip 57731139264581) (tip 47514288148))) (node (node (tip 4227397) (tip 136905775325305)) (node (tip 111611906973827) (tip 16336803)))) (node (node (node (node (tip 35736342732817) (tip 25644051)) (tip 133606032564323)) (node (tip 70926889607261) (tip 48722395174))) (node (node (tip 836881924263577371784019197970) (tip 671)) (node (tip 106115557187757) (tip 20023653))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(missingC h 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 85, 101] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(missingC h 18 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45, 33, 57, 9] (by decide)),(pc (p:=p) (t:=t) fit [54] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 683387635040034771392100712452) (tip 53286355050)) (tip 1168690358751333830316596461656)) (node (tip 70926084186193) (tip 11339073))) (node (node (tip 111607611482123) (tip 141304358772929)) (node (tip 121506840682637) (tip 18663615)))) (node (node (node (node (tip 106107234672689) (tip 54494462076)) (tip 4440557)) (node (tip 80823433879683) (tip 49393565744))) (node (node (tip 866625127531766708720460546126) (tip 8340435)) (node (tip 118211393151047) (tip 52212482138))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(missingC h 52 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [53, 5, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [80, 70, 110] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(missingC h 61 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 73] (by decide)),(missingC h 23 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 4 1 (by decide) (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 35] (by decide)),(missingC h 44 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 82) (tip 22006359)) (tip 119310502125765)) (node (tip 53332555800609) (tip 47111585806))) (node (node (node (tip 106111529656353) (tip 229271528241)) (tip 141303419347153)) (node (tip 4473219) (tip 15009537)))) (node (node (node (node (tip 31337759301653) (tip 201887769373)) (tip 1183547452611514839356069757022)) (node (tip 4227445) (tip 98259034833))) (node (node (tip 59928551710789) (tip 597)) (node (tip 124806583574659) (tip 158261682941))))) :=
  ⟨⟨⟨⟨⟨(portPin h 40 0 (sub (by decide)) (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(missingC h 6 (by decide))⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 63 20 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)),(pc (p:=p) (t:=t) fit [17] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 39034206347267) (tip 53017886822)) (tip 117112149532755)) (node (tip 4309353) (tip 10355913))) (node (node (tip 807167736395659413314345648134) (tip 141304224768237)) (node (tip 88520417992841) (tip 16992243)))) (node (node (node (node (tip 742816009595297080363077369868) (tip 26020929)) (tip 4506083)) (node (tip 70927023824991) (tip 109266232025))) (node (node (tip 52232641470535) (tip 5161585)) (node (tip 106115288670273) (tip 169403114245))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(missingC h 50 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 57 20 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(pc (p:=p) (t:=t) fit [31] [34] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 74225826193411) (tip 22678185)) (tip 4489675)) (node (tip 4243811) (tip 79332025027))) (node (node (tip 110514139635781) (tip 4522487)) (node (tip 4424073) (tip 50064736314)))) (node (node (node (node (tip 4210975) (tip 25332717)) (tip 4456929)) (node (tip 935958232212611422703374385242) (tip 12682725))) (node (node (tip 116004315881491) (tip 655)) (node (tip 106114751766697) (tip 19990881))))) :=
  ⟨⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 98, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(missingC h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 125] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 9, 105] (by decide)),(pc (p:=p) (t:=t) fit [46] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 45631544647683) (tip 196652639001)) (tip 119311441748167)) (node (tip 70926084202605) (tip 11027739))) (node (node (tip 111607611514955) (tip 4432411)) (node (tip 4538777) (tip 18335895)))) (node (node (node (node (tip 35738221912093) (tip 26987703)) (tip 138004481728715)) (node (tip 70926889394241) (tip 14304939))) (node (node (tip 4243805) (tip 8029101)) (node (tip 113812943986759) (tip 21350919))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 53, 101] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 60 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide) (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72019286728707) (tip 182960759567)) (tip 129206509461579)) (node (tip 124802288115811) (tip 9339981))) (node (node (tip 108306794848261) (tip 4440565)) (node (tip 109410601984131) (tip 15648591)))) (node (node (node (node (tip 703197093815532108165379424268) (tip 24988611)) (tip 123710025179345)) (node (tip 70926621122665) (tip 101077951187))) (node (node (tip 4260177) (tip 5120192)) (node (tip 4555179) (tip 160946365183))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 117, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6, 30, 46, 78] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(dblC h 31 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 673463561658670717739598970888) (tip 194102190871)) (tip 4407763)) (node (tip 4292973) (tip 10683633))) (node (node (tip 48933166964805) (tip 141304358985951)) (node (tip 1005271995260933923337441165334) (tip 144569803507)))) (node (node (node (node (tip 31339772796967) (tip 215848117031)) (tip 135805190037703)) (node (tip 4292991) (tip 112085148379))) (node (node (tip 4325721) (tip 7357109)) (node (tip 117111478853701) (tip 21023199))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 50 18 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 58 20 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(Higher.Glued.VCount.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4366867) (tip 23300853)) (tip 131405532717255)) (node (tip 57731273482311) (tip 10028193))) (node (node (tip 109408319774791) (tip 4424185)) (node (tip 97318390079629) (tip 16648137)))) (node (node (node (node (tip 4243749) (tip 210344518435)) (tip 127008828055651)) (node (tip 70926889492573) (tip 13010445))) (node (node (tip 4243795) (tip 679)) (node (tip 106115691388993) (tip 20334987))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 86, 88] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 56 19 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 54, 46] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(pc (p:=p) (t:=t) fit [58] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4276501) (tip 24333171)) (tip 122610245066955)) (node (tip 4260209) (tip 48185458718))) (node (node (tip 129206240239691) (tip 141303956250817)) (node (tip 123708011454623) (tip 18974949)))) (node (node (node (node (tip 106107234656305) (tip 223902163757)) (tip 4407791)) (node (tip 80823433846787) (tip 14665431))) (node (node (tip 4325727) (tip 68593296059)) (node (tip 118210855755847) (tip 21678639))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(missingC h 14 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 53, 101, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 61 20 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 67, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 74) (tip 21989973)) (tip 4506055)) (node (tip 70925010329681) (tip 71277978301))) (node (node (node (tip 106107234557985) (tip 54762930304)) (tip 141303419363537)) (node (tip 4440451) (tip 14993151)))) (node (node (node (node (tip 4276503) (tip 53420589164)) (tip 4489693)) (node (tip 63228563054643) (tip 11978127))) (node (node (tip 44535388921925) (tip 591)) (node (tip 124805778268291) (tip 158127448829))))) :=
  ⟨⟨⟨⟨⟨(portPin h 36 0 (sub (by decide)) (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide))⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(missingC h 63 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(missingC h 53 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34] (by decide)),(pc (p:=p) (t:=t) fit [14] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 39033266823171) (tip 191283274517)) (tip 120410819158099)) (node (tip 4260201) (tip 10339527))) (node (node (tip 109407246016519) (tip 4588027)) (node (tip 88520417992845) (tip 16975857)))) (node (node (node (node (tip 732911281978543932467369508872) (tip 26004543)) (tip 4440547)) (node (tip 4292989) (tip 13321779))) (node (node (tip 46734814781461) (tip 685)) (node (tip 106115556974657) (tip 169268880133))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 57 19 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(pc (p:=p) (t:=t) fit [61] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72020360519683) (tip 22645413)) (tip 4407755)) (node (tip 127008827564131) (tip 9667701))) (node (node (tip 108308673896453) (tip 4456951)) (node (tip 970605442699177659059233914888) (tip 131012158185)))) (node (node (node (node (tip 52229017165839) (tip 53689057392)) (tip 1188499817268455153417691201632)) (node (tip 4260217) (tip 12666339))) (node (node (tip 116004584349779) (tip 653)) (node (tip 106114751783085) (tip 51541311568))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 7, 47] (by decide)),(missingC h 55 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 105] (by decide)),(pc (p:=p) (t:=t) fit [45] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(missingC h 39 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 45631141994499) (tip 196518404889)) (tip 134704470319301)) (node (tip 4309359) (tip 11011353))) (node (node (tip 111605598216203) (tip 140204578824415)) (node (tip 4424089) (tip 18303123)))) (node (node (node (node (tip 4243771) (tip 54360227962)) (tip 130307900334283)) (node (tip 70926889590849) (tip 114769830621))) (node (node (tip 861672762837928402911926845516) (tip 8012715)) (node (tip 4424133) (tip 21334533))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 1, 41] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 5, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 1 (by decide)),(missingC h 60 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72018481422339) (tip 22317693)) (tip 112713566085195)) (node (tip 124801348558883) (tip 74096894655))) (node (node (tip 108307600187461) (tip 1238016210762704572061983604852)) (node (tip 4571523) (tip 15337257)))) (node (node (node (node (tip 51129505521691) (tip 202290471709)) (tip 123710025212113)) (node (tip 70926621139049) (tip 100943717075))) (node (node (tip 831958574674898568059919368264) (tip 613)) (node (tip 1054795642051833100826722779178) (tip 160812131071))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 69, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 53 19 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(pc (p:=p) (t:=t) fit [25] [] (by decide +kernel))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 81, 69, 117, 21] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 673482905652448238364382035976) (tip 23677731)) (tip 133604823949395)) (node (tip 4227437) (tip 10667247))) (node (node (tip 4309319) (tip 141304358985975)) (node (tip 116008879808643) (tip 17336349)))) (node (node (node (node (tip 4227381) (tip 215713882919)) (tip 128108608643271)) (node (tip 4211071) (tip 111950914267))) (node (node (tip 4260185) (tip 734096635537178628)) (node (tip 116012101443779) (tip 21006813))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 58 19 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)),(orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 101, 105] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4301323) (tip 23022291)) (tip 114912858300615)) (node (tip 64328209031237) (tip 10011807))) (node (node (tip 109406709162055) (tip 141303956283609)) (node (tip 980510172677150081035275370508) (tip 50198970428)))) (node (node (node (node (tip 29140078370853) (tip 210210284323)) (tip 129208120270947)) (node (tip 70926889558125) (tip 12994059))) (node (node (tip 133604823687251) (tip 673)) (node (tip 106115691405471) (tip 20302215))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 48 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 86, 102, 6] (by decide)),(missingC h 29 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 57, 105, 121] (by decide)),(pc (p:=p) (t:=t) fit [55] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 79] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4227349) (tip 24316785)) (tip 4456921)) (node (tip 911196409186092210184164016208) (tip 11355459))) (node (node (tip 113813077221451) (tip 141304224686273)) (node (tip 4571549) (tip 153026552569)))) (node (node (node (node (tip 106111529656383) (tip 27315423)) (tip 4506093)) (node (tip 80823165411331) (tip 14649045))) (node (node (tip 4260191) (tip 68459061947)) (node (tip 113812809244743) (tip 21662253))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 39, 101, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 61 19 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 67, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 98) (tip 22022745)) (tip 110514274869385)) (node (tip 70925010280529) (tip 73828426431))) (node (node (tip 141300197236801) (tip 4456945)) (node (tip 4505987) (tip 49662033972)))) (node (node (node (node (tip 48930482233365) (tip 202022003485)) (tip 4456927)) (node (tip 4276597) (tip 98393268945))) (node (node (tip 44535523139655) (tip 601)) (node (tip 4407719) (tip 158395917053))))) :=
  ⟨⟨⟨⟨⟨(portPin h 48 0 (sub (by decide)) (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [32, 64, 96, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(missingC h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35] (by decide)),(pc (p:=p) (t:=t) fit [19] [] (by decide +kernel))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 41232558546947) (tip 23644959)) (tip 133605092909139)) (node (tip 61030076801099) (tip 10372299))) (node (node (tip 118210855362631) (tip 141304224719085)) (node (tip 88520417976457) (tip 17008629)))) (node (node (node (node (tip 757673105447726451012919377938) (tip 54091759734)) (tip 128108474425541)) (node (tip 70927023792223) (tip 48990863402))) (node (node (tip 47834326425623) (tip 133)) (node (tip 141300197695553) (tip 51944013910))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 37] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 121, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 43, 99, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 17, 9, 57, 89] (by decide)),(missingC h 58 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 47] (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(orientC (d:=d) (t:=t) ori 1 [] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),(missingC h 42 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 80822896058371) (tip 22694571)) (tip 114912724082885)) (node (tip 4309347) (tip 79466259139))) (node (node (tip 117111209500741) (tip 141303956300009)) (node (tip 111610027925635) (tip 16320417)))) (node (node (node (node (tip 35736342749201) (tip 207659836193)) (tip 127008962797667)) (node (tip 4243835) (tip 12699111))) (node (node (tip 116004584316947) (tip 657)) (node (tip 4424117) (tip 20007267))))) :=
  ⟨⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [1, 9, 65, 73] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 47 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 42, 98, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 101] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 55 19 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [45, 9, 105] (by decide)),(pc (p:=p) (t:=t) fit [47] [] (by decide +kernel))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 29139004497941) (tip 196786873113)) (tip 135804116164807)) (node (tip 70926084202577) (tip 48051224604))) (node (node (tip 111607611613259) (tip 141304358969537)) (node (tip 4407707) (tip 18630843)))) (node (node (node (node (tip 106107234672701) (tip 27004089)) (tip 1218209169838954549289179250796)) (node (tip 70926620958785) (tip 117320278751))) (node (node (tip 4325725) (tip 65908613817)) (node (tip 127007083520071) (tip 21367305))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 51 18 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(missingC h 13 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [45, 53, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 60 20 (by decide) (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 3 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72018749874179) (tip 183094993679)) (tip 129207314767947)) (node (tip 124802288148579) (tip 76647342785))) (node (node (tip 108308673962053) (tip 4588021)) (node (tip 109411541508227) (tip 49930502200)))) (node (node (node (node (tip 18144022454295) (tip 25004997)) (tip 141302345490641)) (node (tip 70926621024345) (tip 101212185299))) (node (node (tip 116004315897939) (tip 5169350)) (node (tip 103915460059277) (tip 161080599295))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [109, 117, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(missingC h 27 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 105] (by decide)),(dblC h 34 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 70] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4260113) (tip 53152120936)) (tip 4473299)) (node (tip 906244044492249402425136169038) (tip 10700019))) (node (node (tip 40136939708425) (tip 141304358953183)) (node (tip 119309428007049) (tip 144838271731)))) (node (node (node (node (tip 34638307581975) (tip 26643597)) (tip 1208304440598833875863278780520)) (node (tip 70927023841345) (tip 13977219))) (node (node (tip 52232909905995) (tip 7684995)) (node (tip 117111747289157) (tip 172356264711))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(missingC h 51 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 37] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 34] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 42 16 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 37933755179011) (tip 191014806293)) (tip 1148880900271092483464258715728)) (node (tip 65427854876743) (tip 10044579))) (node (node (tip 109407246082119) (tip 1252872095844639916863203786874)) (node (tip 4571533) (tip 16664523)))) (node (node (node (node (tip 727958917284696619459446849542) (tip 53957525620)) (tip 129207851311203)) (node (tip 940910596906454230462402232412) (tip 13026831))) (node (node (tip 4325715) (tip 681)) (node (tip 106115691192385) (tip 51809779796))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(missingC h 57 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58, 54, 46, 126] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(pc (p:=p) (t:=t) fit [59] [] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(missingC h 41 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 688339999733990169691568619526) (tip 24349557)) (tip 120410684874907)) (node (tip 4334095) (tip 11666793))) (node (node (tip 4243787) (tip 141303419248833)) (node (tip 123708011454621) (tip 19007721)))) (node (node (node (node (tip 106111529656381) (tip 27643143)) (tip 4489711)) (node (tip 89620063739907) (tip 120273429217))) (node (node (tip 70925010329693) (tip 8668155)) (node (tip 1124119076801887445821395845254) (tip 21695025))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 62 19 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 67] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 130) (tip 52346716252)) (tip 4473287)) (node (tip 53332690018337) (tip 8700927))) (node (node (node (tip 106111529656377) (tip 226586845999)) (tip 141303419363561)) (node (tip 4432411) (tip 122689643235)))) (node (node (node (node (tip 4260119) (tip 199605789467)) (tip 4440541)) (node (tip 67627683438675) (tip 48319692832))) (node (node (tip 4342091) (tip 39595532319)) (node (tip 124805644050563) (tip 19302669))))) :=
  ⟨⟨⟨⟨⟨(portPin h 0 1 (sub (by decide)) (by decide)),(missingC h 45 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide) (by decide))⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 62 20 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 52 19 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(missingC h 15 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bothC h 14 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 37935634227203) (tip 23350011)) (tip 118211795902547)) (node (tip 4227433) (tip 10323141))) (node (node (tip 109408319889479) (tip 4489723)) (node (tip 4407695) (tip 50333204542)))) (node (node (node (node (tip 4210983) (tip 212894966565)) (tip 4407779)) (node (tip 4268551) (tip 13305393))) (node (node (tip 64327135158341) (tip 45904535677)) (node (tip 106115557105729) (tip 20662707))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(missingC h 30 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),(bothC h 61 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72019286777859) (tip 52615184480)) (tip 1134023806189564057438731649162)) (node (tip 876496006111077417330701516834) (tip 47380054034))) (node (node (tip 108307600154629) (tip 4407799)) (node (tip 970605443289473469417939566600) (tip 15992697)))) (node (node (node (node (tip 52229017165847) (tip 204975153951)) (tip 1188490447982663666200514658400)) (node (tip 4227449) (tip 12649953))) (node (node (tip 116004181663763) (tip 43756789853)) (node (tip 105015105904783) (tip 161349067519))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)),(missingC h 47 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(missingC h 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 47] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 54 19 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 9, 105] (by decide)),(bothC h 45 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4374801) (tip 23989065)) (tip 121510330785989)) (node (tip 4292975) (tip 90070753995))) (node (node (tip 111607611498571) (tip 140204578889951)) (node (tip 1010214688548219814063071363096) (tip 18008175)))) (node (node (node (node (tip 4211003) (tip 218532799273)) (tip 138004616012003)) (node (tip 70927023611969) (tip 14009991))) (node (node (tip 861672761804897222335639683100) (tip 46708883464)) (node (tip 1119166712108040133912984830084) (tip 174638244617))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 53, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 59 20 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(missingC h 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 66] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 196) (tip 52480950366)) (tip 129206375243851)) (node (tip 124802288099427) (tip 9045033))) (node (node (tip 108307063316549) (tip 138005018599635)) (node (tip 4563499) (tip 125508559589)))) (node (node (node (node (tip 18143888236565) (tip 24693663)) (tip 123710025212121)) (node (tip 4276599) (tip 12322233))) (node (node (tip 43435743043599) (tip 41072107573)) (node (tip 4424105) (tip 19630389))))) :=
  ⟨⟨⟨⟨⟨(portPin h 33 1 (sub (by decide)) (by decide)),(missingC h 46 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 117, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 53 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(bothC h 25 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 41234571812867) (tip 193833722647)) (tip 120410684416083)) (node (tip 901291679798411096616602468428) (tip 10650861))) (node (node (tip 4260167) (tip 4465183)) (node (tip 116008611373187) (tip 17319963)))) (node (node (node (node (tip 762625470141591779518863261732) (tip 26332263)) (tip 125909316706469)) (node (tip 945862961526514566075975057502) (tip 13665885))) (node (node (tip 4227417) (tip 80814775779332)) (node (tip 141300197498945) (tip 171953562375))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 21, 37] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [109, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 65, 105] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 58 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59, 55, 47, 127] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)),(orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4268551) (tip 23005905)) (tip 112713566560397)) (node (tip 59930162520133) (tip 9995421))) (node (node (tip 4309317) (tip 141303956283625)) (node (tip 980510172677204124230803816460) (tip 133831074539)))) (node (node (node (node (tip 35736342700049) (tip 25660437)) (tip 125909316427875)) (node (tip 68727732084829) (tip 12977673))) (node (node (tip 118211660669011) (tip 45099130993)) (node (tip 106115557187741) (tip 164033749761))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 48 16 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 43, 105, 107] (by decide)),(bothC h 55 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 78] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 33538661654549) (tip 24300399)) (tip 4424153)) (node (tip 70926084153425) (tip 92889670349))) (node (node (tip 817072465783336024931681452042) (tip 141304224751809)) (node (tip 1020129090227915072650104373276) (tip 152892318457)))) (node (node (node (node (tip 106107234672673) (tip 27299037)) (tip 4489709)) (node (tip 76425118900227) (tip 14632659))) (node (node (tip 4211039) (tip 8356821)) (node (tip 127007486173255) (tip 21645867))))) :=
  ⟨⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 14, 26, 30] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70, 94, 110, 14] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 23 5 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide) (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 210) (tip 180276077325)) (tip 128106595147973)) (node (tip 70925010313297) (tip 9012261))) (node (node (node (tip 792320313167227029817276104736) (tip 3417)) (tip 1228113899115955198964373520496)) (node (tip 4497955) (tip 122958111459)))) (node (node (node (node (tip 48930482233367) (tip 24660891)) (tip 4407775)) (node (tip 4243829) (tip 12010899))) (node (node (tip 42336231399437) (tip 40266702889)) (node (tip 1044890912811712427400822308902) (tip 19335441))))) :=
  ⟨⟨⟨⟨⟨(portPin h 40 1 (sub (by decide)) (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide))⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(Higher.Glued.VCount.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩,(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(bothC h 19 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 39035280089091) (tip 23628573)) (tip 120410953375827)) (node (tip 59930565173323) (tip 84835623623))) (node (node (tip 113812808785991) (tip 141304224768221)) (node (tip 97316511015049) (tip 139200439023)))) (node (node (node (node (tip 4227373) (tip 213163434789)) (tip 4555235)) (node (tip 70927023792239) (tip 13354551))) (node (node (tip 65426781003847) (tip 2163392811492445440261135065858036871672676356)) (node (tip 106115288539201) (tip 169537348357))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 99, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 88] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 57 20 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)),(leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 41 15 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 76424849481731) (tip 185779675921)) (tip 4506059)) (node (tip 4276579) (tip 9700473))) (node (node (tip 112713162924101) (tip 141303956300021)) (node (tip 111609893707907) (tip 16304031)))) (node (node (node (node (tip 35736342749213) (tip 25349103)) (tip 4563499)) (node (tip 4211067) (tip 103896867541))) (node (node (tip 116006194995283) (tip 44025258081)) (node (tip 1079540540559590555808458506292) (tip 163765281537))))) :=
  ⟨⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide) (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 98, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 101] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 55 19 (by decide) (by decide))⟩,(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [45, 57, 105] (by decide)),(bothC h 47 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 45633155260419) (tip 24021837)) (tip 122609976631495)) (node (tip 70926084202601) (tip 90339222219))) (node (node (tip 111605732433931) (tip 141304359002305)) (node (tip 1015176724501054596763341635610) (tip 51004375112)))) (node (node (node (node (tip 35738356211743) (tip 221083247403)) (tip 129207851638955)) (node (tip 70926621089857) (tip 14321325))) (node (node (tip 4292957) (tip 65774379705)) (node (tip 118210990497863) (tip 174906712841))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [1, 25, 41] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 51 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 5, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 109, 13] (by decide)),(missingC h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 60 19 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72020360470531) (tip 22350465)) (tip 113813077712971)) (node (tip 124801482776611) (tip 9356367))) (node (node (tip 108307600220229) (tip 4473333)) (node (tip 109411004637315) (tip 15664977)))) (node (node (node (node (tip 4292893) (tip 204706685727)) (tip 141302345490649)) (node (tip 70926621122649) (tip 12355005))) (node (node (tip 4292945) (tip 5169222)) (node (tip 97318390292645) (tip 19663161))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 69, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(dblC h 34 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4227345) (tip 194236424983)) (tip 4440531)) (node (tip 4309357) (tip 87520305865))) (node (node (tip 57729259987013) (tip 141304358953199)) (node (tip 4407703) (tip 144704037619)))) (node (node (node (node (tip 31339772698647) (tip 54225993848)) (tip 127008828350631)) (node (tip 4325759) (tip 49125097516))) (node (node (tip 51133398278219) (tip 46574649350)) (node (tip 125907571875909) (tip 172222030599))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 50 19 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 11] (by decide)),(missingC h 59 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(missingC h 21 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 37] (by decide)),(missingC h 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 34] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4399639) (tip 23317239)) (tip 113813078204559)) (node (tip 61029808365639) (tip 82150941381))) (node (node (tip 109406306492423) (tip 4497955)) (node (tip 4440461) (tip 136381522669)))) (node (node (node (node (tip 30239724216359) (tip 210478752547)) (tip 133606435217507)) (node (tip 68727329366109) (tip 106581549783))) (node (node (tip 4276563) (tip 45636067449)) (node (tip 106115691323457) (tip 20351373))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 3, 99] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 56 20 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(bothC h 59 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4325653) (tip 199337321243)) (tip 138003407855819)) (node (tip 4292977) (tip 11650407))) (node (node (tip 4211019) (tip 141303956119745)) (node (tip 106113677893785) (tip 18991335)))) (node (node (node (node (tip 106107234656289) (tip 54628696190)) (tip 4456943)) (node (tip 89619526868995) (tip 120139195105))) (node (node (tip 4391263) (tip 46977351692)) (node (tip 127006948778055) (tip 177591395083))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 125] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(missingC h 62 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(missingC h 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [115, 67, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 202) (tip 180141843213)) (tip 114912455614661)) (node (tip 70925010313305) (tip 71412212413))) (node (node (node (tip 106111529656369) (tip 27987249)) (tip 141303419347177)) (node (tip 4465183) (tip 122823877347)))) (node (node (node (node (tip 18143619768341) (tip 24644505)) (tip 4522461)) (node (tip 921101138278652443468940214356) (tip 11994513))) (node (node (tip 51132458688581) (tip 39998234661)) (node (tip 124806046703747) (tip 19319055))))) :=
  ⟨⟨⟨⟨⟨(portPin h 36 1 (sub (by decide)) (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide))⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 63 20 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(bothC h 17 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 39033669476355) (tip 191417508629)) (tip 133604958691411)) (node (tip 4276585) (tip 84701389511))) (node (node (tip 109408319758343) (tip 141304224768245)) (node (tip 97316511015053) (tip 139066204911)))) (node (node (node (node (tip 4276521) (tip 213029200677)) (tip 4473315)) (node (tip 70927023825007) (tip 13338165))) (node (node (tip 48934106587207) (tip 624)) (node (tip 141300197728321) (tip 20679093))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 49 18 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 121, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [51, 3, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 88] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 57 19 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35] (by decide)),(pc (p:=p) (t:=t) fit [] [31] (by decide +kernel))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72020360585219) (tip 22661799)) (tip 4440523)) (node (tip 4211043) (tip 9684087))) (node (node (tip 802215371701812101405934632964) (tip 4473335)) (node (tip 88520954880137) (tip 131146392297)))) (node (node (node (node (tip 708130114515538858400140148750) (tip 25316331)) (tip 4424161)) (node (tip 4301323) (tip 103762633429))) (node (node (tip 116006194962515) (tip 43891023967)) (node (tip 106114751783057) (tip 163631047425))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide) (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11, 7, 31, 47] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 57, 105] (by decide)),(bothC h 46 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 45631276212227) (tip 24005451)) (tip 117112149942421)) (node (tip 4391279) (tip 90204988107))) (node (node (tip 111606537773131) (tip 140204310388959)) (node (tip 4456857) (tip 18319509)))) (node (node (node (node (tip 35738221977629) (tip 26971317)) (tip 131407411962059)) (node (tip 70926889525313) (tip 49259331630))) (node (node (tip 4227421) (tip 8012473)) (node (tip 4587973) (tip 174772478729))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 1, 41] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 14] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(missingC h 22 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(Higher.Glued.VCount.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72018749857795) (tip 22334079)) (tip 120410416439371)) (node (tip 124801751244899) (tip 47245819920))) (node (node (tip 108308673929285) (tip 4424181)) (node (tip 4596271) (tip 15632205)))) (node (node (node (node (tip 51129505521685) (tip 53554823278)) (tip 141302345490653)) (node (tip 70926621139033) (tip 12338619))) (node (node (tip 4227409) (tip 5120064)) (node (tip 4407723) (tip 19646775))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(missingC h 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 46] (by decide)),(missingC h 54 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(dblC h 31 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 673482905652448230117843501064) (tip 193967956759)) (tip 1153833264669805404291069395090)) (node (tip 4243821) (tip 87386071753))) (node (node (tip 44535120453701) (tip 141304358985967)) (node (tip 116010490421379) (tip 50601672770)))) (node (node (node (node (tip 4243765) (tip 26348649)) (tip 131407143526599)) (node (tip 4235779) (tip 13682271))) (node (node (tip 4276569) (tip 46440415236)) (node (tip 112713432342597) (tip 172087796487))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [65, 89, 105] (by decide)),(missingC h 32 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 58 20 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(missingC h 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 34] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4334095) (tip 52883652708)) (tip 122609439695047)) (node (tip 55531981545509) (tip 82016707269))) (node (node (tip 109407246032967) (tip 1247920940039696207939779362936)) (node (tip 980510172086854270676569718796) (tip 16631751)))) (node (node (node (node (tip 723006552590849306451524206596) (tip 25676823)) (tip 133606166782051)) (node (tip 70926889558109) (tip 106447315671))) (node (node (tip 4211027) (tip 45501833335)) (node (tip 106115691421761) (tip 20318601))))) :=
  ⟨⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(missingC h 49 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 56 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bothC h 58 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4243733) (tip 199203087131)) (tip 121510733439179)) (node (tip 4227441) (tip 93023904461))) (node (node (tip 120410147086411) (tip 141304224555201)) (node (tip 106113677910173) (tip 18958563)))) (node (node (node (node (tip 106107234656313) (tip 27331809)) (tip 1223161534459014884902752075886)) (node (tip 89619258433539) (tip 120004960993))) (node (node (tip 4292959) (tip 8373207)) (node (tip 127008023044167) (tip 177457160971))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 45, 101, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 61 20 (by decide) (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide) (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 226) (tip 180410311437)) (tip 113813212454987)) (node (tip 124801482793059) (tip 9028647))) (node (node (tip 4325697) (tip 134706483716307)) (node (tip 4530727) (tip 15304485)))) (node (node (node (node (tip 698244729121558694917847531530) (tip 24677277)) (tip 4489695)) (node (tip 926053502972490749277473914966) (tip 98527503057))) (node (node (tip 52232104534087) (tip 40669405231)) (node (tip 97318121824393) (tip 158530151165))))) :=
  ⟨⟨⟨⟨⟨(portPin h 48 1 (sub (by decide)) (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 45, 77] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(bothC h 22 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 41232692764675) (tip 193699488535)) (tip 118211661160531)) (node (tip 67627146567755) (tip 84969857735))) (node (node (tip 127006948515911) (tip 141304224719069)) (node (tip 97316510998665) (tip 139334673135)))) (node (node (node (node (tip 4210995) (tip 26315877)) (tip 130307497681093)) (node (tip 70927023726687) (tip 13649499))) (node (node (tip 851768032564776548909739212824) (tip 1105924)) (node (tip 106114751668289) (tip 20974041))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 37] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 73, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 51, 99, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 88] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 55, 47] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(orientC (d:=d) (t:=t) ori 2 [1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 89618989211651) (tip 22973133)) (tip 121509793849541)) (node (tip 4358499) (tip 79600493251))) (node (node (tip 125907302654021) (tip 141303956299993)) (node (tip 111610833232003) (tip 133696840427)))) (node (node (node (node (tip 35736342732825) (tip 53823291506)) (tip 129207986053219)) (node (tip 70926889607277) (tip 104031101653))) (node (node (tip 116006194929683) (tip 44964896879)) (node (tip 136905775063223) (tip 163899515649))))) :=
  ⟨⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 50, 98, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(missingC h 56 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [57, 9, 105] (by decide)),(bothC h 54 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 683387635040142857783157604356) (tip 24038223)) (tip 118211661586583)) (node (tip 70926084186217) (tip 11322687))) (node (node (tip 111606537740299) (tip 141304358904001)) (node (tip 86322065875085) (tip 18647229)))) (node (node (node (node (tip 106107234672697) (tip 221217481515)) (tip 4424173)) (node (tip 70926084087873) (tip 14337711))) (node (node (tip 866625126424957557949212508190) (tip 46843117578)) (node (tip 110514274361415) (tip 175040946953))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 51 19 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [45, 5, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 60 20 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),(missingC h 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 67, 35] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 72019286745091) (tip 22366851)) (tip 120410147479627)) (node (tip 124801751212067) (tip 9372753))) (node (node (tip 108307063283717) (tip 1242968575345848894931856703606)) (node (tip 109412615250051) (tip 15976311)))) (node (node (node (node (tip 52229017165851) (tip 204840919839)) (tip 141302345474265)) (node (tip 136897318690905) (tip 101346419411))) (node (node (tip 116004584333395) (tip 42951385169)) (node (tip 97318390243469) (tip 19679547))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 46 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 101 [109, 69, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 124] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 105] (by decide)),(bothC h 39 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 70] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 4292881) (tip 23972679)) (tip 4522451)) (node (tip 4211055) (tip 47916990490))) (node (node (tip 111605732450379) (tip 141304358887647)) (node (tip 1010224360840251973481186525208) (tip 17975403)))) (node (node (node (node (tip 35737953542185) (tip 26659983)) (tip 4424169)) (node (tip 70927023808577) (tip 13993605))) (node (node (tip 67626072694859) (tip 7684791)) (node (tip 125907840311365) (tip 52078248024))))) :=
  ⟨⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(missingC h 12 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 119, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 59 19 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 61] (by decide)),(Higher.Glued.VCount.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 34] (by decide)),(missingC h 43 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 37934023614467) (tip 23333625)) (tip 4424145)) (node (tip 56631493189671) (tip 82285175493))) (node (node (tip 109408319823943) (tip 4407803)) (node (tip 985462537370988386843809071118) (tip 136515756781)))) (node (node (node (node (tip 727958917284696616160911966214) (tip 25971771)) (tip 133605897822307)) (node (tip 4227453) (tip 106715783895))) (node (node (tip 48933972369477) (tip 45770301563)) (node (tip 141300197744705) (tip 20646321))))) :=
  ⟨⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide) (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 87, 103, 7] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34] (by decide)),(bothC h 60 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem termXRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) (node (node (node (node (node (tip 688339999733882083300511727622) (tip 199471555355)) (tip 1178595087991454503742496931932)) (node (tip 64329148555347) (tip 11683179))) (node (node (tip 4292939) (tip 39192829977)) (node (tip 123708011454617) (tip 51272843340)))) (node (node (node (node (tip 106107234623537) (tip 226452611887)) (tip 4506095)) (node (tip 955748349207967563039883952259) (tip 49527799858))) (node (node (tip 53332690051105) (tip 8684541)) (node (tip 4407751) (tip 177725629195))))) :=
  ⟨⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide))⟩,(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bothC h 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(missingC h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 62 19 (by decide))⟩,(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(missingC h 24 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(Higher.Glued.VCount.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(Higher.Glued.VCount.incC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide))⟩⟩⟩⟩
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem assemble {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 36, 40, 48, 33] ⊆ d) (fit : Fit [0, 36, 40, 48, 33] [(31, 34)] d) : Replay.Claims (total t p d) a0 :=
  ⟨⟨⟨⟨⟨⟨termXLLLLLL h ori sub fit,termXLLLLLR h ori sub fit⟩,⟨termXLLLLRL h ori sub fit,termXLLLLRR h ori sub fit⟩⟩,⟨⟨termXLLLRLL h ori sub fit,termXLLLRLR h ori sub fit⟩,⟨termXLLLRRL h ori sub fit,termXLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨termXLLRLLL h ori sub fit,termXLLRLLR h ori sub fit⟩,⟨termXLLRLRL h ori sub fit,termXLLRLRR h ori sub fit⟩⟩,⟨⟨termXLLRRLL h ori sub fit,termXLLRRLR h ori sub fit⟩,⟨termXLLRRRL h ori sub fit,termXLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨termXLRLLLL h ori sub fit,termXLRLLLR h ori sub fit⟩,⟨termXLRLLRL h ori sub fit,termXLRLLRR h ori sub fit⟩⟩,⟨⟨termXLRLRLL h ori sub fit,termXLRLRLR h ori sub fit⟩,⟨termXLRLRRL h ori sub fit,termXLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨termXLRRLLL h ori sub fit,termXLRRLLR h ori sub fit⟩,⟨termXLRRLRL h ori sub fit,termXLRRLRR h ori sub fit⟩⟩,⟨⟨termXLRRRLL h ori sub fit,termXLRRRLR h ori sub fit⟩,⟨termXLRRRRL h ori sub fit,termXLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨termXRLLLLL h ori sub fit,termXRLLLLR h ori sub fit⟩,⟨termXRLLLRL h ori sub fit,termXRLLLRR h ori sub fit⟩⟩,⟨⟨termXRLLRLL h ori sub fit,termXRLLRLR h ori sub fit⟩,⟨termXRLLRRL h ori sub fit,termXRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨termXRLRLLL h ori sub fit,termXRLRLLR h ori sub fit⟩,⟨termXRLRLRL h ori sub fit,termXRLRLRR h ori sub fit⟩⟩,⟨⟨termXRLRRLL h ori sub fit,termXRLRRLR h ori sub fit⟩,⟨termXRLRRRL h ori sub fit,termXRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨termXRRLLLL h ori sub fit,termXRRLLLR h ori sub fit⟩,⟨termXRRLLRL h ori sub fit,termXRRLLRR h ori sub fit⟩⟩,⟨⟨termXRRLRLL h ori sub fit,termXRRLRLR h ori sub fit⟩,⟨termXRRLRRL h ori sub fit,termXRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨termXRRRLLL h ori sub fit,termXRRRLLR h ori sub fit⟩,⟨termXRRRLRL h ori sub fit,termXRRRLRR h ori sub fit⟩⟩,⟨⟨termXRRRRLL h ori sub fit,termXRRRRLR h ori sub fit⟩,⟨termXRRRRRL h ori sub fit,termXRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
end Q7.VReach.PackedPin
end

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast


namespace VSplitA
open Replay
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
def s0 := a0
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (q (q (q (q (w 0x8e00080230005 0x9600080250005 0x9e00080270005 0xb6000802d0005) (q (w 0xbe000802f0005 0x136000804d0009 0x13e000804f0009 0x14600080510009) (w 0x14e00080530009 0x19600080650011 0x19e00080670011 0x1a600080690011))) (q (q (w 0x1ae000806b0011 0x4400281110011 0x4408980128223 0x4408a80128227) (w 0x4408b8012822b 0x4408d8012822f 0x4408e80128237 0x440908012823b)) (q (w 0x4408881268243 0x440948012824f 0x4409580128253 0x4409680128257) (w 0x440978012825b 0x5260888148825f 0x420abc1570021 0x56c008415982b2)))) (q (q (q (w 0x5760ae801082b7 0x57e002815f000d 0x58e0028163000d 0x5960028165000d) (w 0x59e0028167000d 0x5a60028169000d 0x5ae002816b000d 0x5b6002816d000d)) (q (w 0x5be002816f000d 0x5c60028171000d 0x5ce002811102e5 0x5d60028175000d) (w 0x5de0028177000d 0x5e60028179000d 0x61600281850021 0x61e00281870021))) (q (q (w 0x62600281890021 0x120c6c18d0009 0x644002418f831e 0x64e0c980048323) (w 0x676004819d0015 0x67e004819f0015 0x68600481a10015 0x68e00481a30015)) (q (w 0x69600481a50015 0x69e00481a70015 0x6a600481a90015 0x6ae00481ab0015) (w 0x6b600481ad0015 0x6be00481af0015 0x6c600481110361 0x6ce00481b30015))))) (q (q (q (w 0x6d600481b50015 0x6fe00481bf0021 0x70600481c10021 0x70e00481c30021) (q (w 0x71600481c50021 0x220e3c1c70011 0x72c00441c98392 0x7360e680088397) (w 0x76e00481db0009 0x77600481dd0009 0x77e00481df0009 0x83e006820f001d))) (q (q (w 0x8460068211001d 0x84e0068213001d 0x8560068215001d 0x85e0068217001d) (w 0x8660068219001d 0x86e006821b001d 0x876006821d001d 0x87e006821f001d)) (q (w 0x8860068221001d 0x88e00681110445 0x8960068225001d 0x8c600682310021) (w 0x8ce00682330021 0x8d600682350021 0x8de00682370021 0x3211cc2390019)))) (q (q (q (w 0x8f4006423b8476 0x8fe11f800c847b 0x92e006824b0009 0x936006824d0009) (w 0x93e006824f0009 0x94600682510009 0x9fe006827f0011 0xa0600682810011)) (q (w 0xa0e00682830011 0xa1600682850011 0xbce00182f30001 0xbd600182f50001) (w 0xbde00182f70001 0xbe600182f90001 0xbee00182fb0001 0xbf600182fd0001))) (q (q (w 0xa17fc2ff0005 0xd44005431f863e 0xd4c00543518006 0xd5400543538006) (w 0xd5c00543558006 0xe0c00743578006 0xe1400743838006 0xe1c00743858006)) (q (w 0xe2400743878006 0xf5400540038006 0x421eac013000e 0x421ebc01307ae) (w 0x421ecc01307b2 0x421edc01307b6 0x421eec01307ba 0x421efc01307be)))))) (q (q (q (q (w 0xf8a1f0c01307c2 0xff21f1c01307aa 0x101c00943fd87aa 0x10262048012880f) (q (w 0x4a205c40b0025 0x103c002440d881a 0x1044002440f800e 0x104c0024411800e) (w 0x10540024413800e 0x105c0024415800e 0x10640024417800e 0x106c0024419800e))) (q (q (w 0x1074002441b800e 0x107c002441d800e 0x1084002441f800e 0xf542114005800e) (w 0x10b40094423800e 0x10bc009442d800e 0x10c4009442f800e 0x10cc0094431800e)) (q (w 0x10d40034433800e 0x10de21b8006886b 0x1a21cc439000d 0x110c004443b8876) (w 0x111400444438016 0x111c00444458016 0x112400444478016 0x112c00444498016)))) (q (q (q (w 0x1134004444b8016 0x113c004444d8016 0x1144004444f8016 0x114c00444518016) (w 0x115400444538016 0xf5422b40098016 0x118400944578016 0x118c00944618016)) (q (w 0x119400944638016 0x119c00944658016 0x11a400544678016 0x11ae235800a88d3) (w 0x2a236c46d0015 0x11dc003446f88de 0x11e400344778016 0x11ec00344798016))) (q (q (w 0x11f4003447b8016 0x12b4006447d8016 0x12bc00644ad801e 0x12c400644af801e) (w 0x12cc00644b1801e 0x12d400644b3801e 0x12dc00644b5801e 0x12e400644b7801e)) (q (w 0x12ec00644b9801e 0x12f400644bb801e 0x12fc00644bd801e 0xf5426044bf801e) (w 0x133400944c1801e 0x133c00944cd801e 0x134400944cf801e 0x134c00944d1801e))))) (q (q (q (q (w 0x135400744d3801e 0x135e26b800e89ab 0x3a26cc4d9001d 0x139400344db89b6) (w 0x139c00344e5801e 0x13a400344e7801e 0x13ac00344e9801e 0x143c00544eb801e)) (q (w 0x1444005450f801e 0x144c0054511801e 0x165c2e3400f801e 0x16662cc85c68b2f) (w 0x166c2e4c5c90b8d 0x16762ce85c88b37 0x172e08883d50b95 0x1d5a2ebc5cd0bad))) (q (q (w 0x1d64088c11107aa 0x1d6e3ad81108eb3 0x241a3aec75d0221 0x23de47b89011216) (w 0x238647088ed91da 0x232646488d791ae 0x1304214853b098d 0x240617c82fd0846)) (q (w 0xbec1fe83d70845 0x10a426484c105ee 0xc1c185830f0802 0x167422d845d08be) (w 0x10042a984c488bb 0xbf4262c3fd0982 0xf5c1ee845705ea 0x1312264c59d08ba)))) (q (q (q (w 0x13162ce82f305f6 0x131c1fe82f70981 0x10a4183830b0802 0xf642628423084e) (w 0x1174264890108ae 0x1c8438e445d8b3a 0x1bc438783c90e2e 0x1c1c37986f70e06)) (q (w 0x166438f87190e22 0x17842ed44c58b2e 0xedc3a144c78bd2 0x1cdc39d87470e6a) (w 0x1d162cb85990e8a 0x60c1118039045d 0x14c2ea8173035e 0x8dc36a823f0d9a))) (q (q (w 0x1aec35086c50d62 0xbc35286ab0d6a 0x1ae41c383850706 0x60e2cd86d30d8e) (w 0x22e445e827f115d 0x8be45988c5118e 0x6f40b980230361 0x8b401a803702fe)) (q (w 0x45c08a82230456 0x166c2ce8139026e 0x1d2c39c872c8073 0x1cde38e87430e4a) (w 0x40c07a83c1076e 0x1c723a3c5970b32 0x1cb43a187250772 0x1cd439d873f0e96))))))) (q (q (q (q (q (w 0x3d407e81030e8e 0x16643a4871f0e56 0x1bec37840fd8b2e 0x1c5407f81038e16) (q (w 0x1c8c392871b0e3a 0xf4439a873f0e5a 0x1c4438c83c7079a 0x16642cb86f50e0e) (w 0x219c447887e8e8f 0x210444b88571146 0x209c4098831059e 0x1fec4048817103a))) (q (q (w 0x1edc3df87d30fce 0x1de43c487970f56 0x1d6c3b087670ede 0x10e421b80fd0ea6) (w 0x216442288331052 0x2284449888310d6 0x1c5438549078b3a 0x1bc439386fb0e36)) (q (w 0x3bc07881118e3a 0x1d3c3a087430e62 0xefc3a687470e6a 0x165c1e883cd078e) (w 0x1c9c38d474d8b32 0x1c2c39e87150e62 0x1bc43a186fb0e9e 0x3dc07c80ed0e3a)))) (q (q (q (w 0xefc1e683d10e9a 0xf921dfc5990b2e 0xf8c22c83cd8ad2 0x52222cc5cd08ae) (w 0x49c098803102a2 0xf462cd823102b6 0x6c4116827d0379 0x1d3611a827f0446)) (q (w 0x6e401981530291 0x6e62cd80390362 0x18242f986110bfd 0x17542f0804f0bd2) (w 0x176421d83f50bb6 0x1d3e2cd859d0bae 0x1d1e0188131024d 0x5240be82c302a5))) (q (q (w 0x8c0d781730072 0xb5c0db417d8b36 0x6de09381b10262 0x3c437847418046) (w 0xf0c1db86fb0e86 0x1c543a587350e16 0x1cb438d87390e7e 0x1c4438c87250e4e)) (q (w 0x1cf439886f50e0e 0x1d5e2cc85970e92 0x1bc438a870b0df5 0x1c8c1dd85c98e36) (w 0x1cfc3a5872d0e86 0x1c6438f872b0e76 0x3fc37a87070e22 0x165c2cc874901de))))) (q (q (q (q (w 0x1cb4391871a8b8f 0x1d2c38587390e2a 0xedc37887430df6 0x3fc2e387350786) (w 0x171e2cb859901de 0xf8426b843908b9 0x167422384450886 0x1c8c07885c88e17)) (q (w 0x1cfc3a5872d0e86 0xee41e087350e76 0x1d5c2e3871d0792 0x1c6438f872b0e92) (w 0x165c37a87070e22 0x20c441347578b32 0x205c2e4c8410b8f 0x144e41388188017))) (q (q (w 0x1722003c8131062 0x22a444f45c990ae 0x21ec46c888b045e 0x13644388897119a) (w 0x119422384b509ae 0x22a2009c59d11c2 0x237c44f88d3045e 0x239443c88ef1116)) (q (w 0x139c2748867112e 0x4c424845d10ae 0x110c1f0885110c6 0x23dc2328447088a) (w 0x1c2e273870a8027 0x10941fe84b50845 0xbd417c830307fe 0x16741f1845907ca)))) (q (q (q (w 0x231445b400d8b9a 0x233445188d91156 0x117443f84d9111e 0x11562ce88e110e2) (w 0x2032210c8b71155 0x20cc3ff88291036 0x1fc43ff87e88023 0x11e43f843898fb6)) (q (w 0x1f943eb87cc8003 0x204c3fd846b1207 0x4f440b88191012 0x1f843fb8805031e) (w 0x23fe2cd859d0fa2 0x10b425683f70019 0x23ee2cd859d080e 0x204a47cc2c304ad))) (q (q (w 0x63c40c88ff0002 0x9f40f640018b36 0x1f3213ec1e504b6 0x1fa43f887db0896) (w 0x1f543f287f90ff6 0x11e41c487cc91e7 0x202440e881308d6 0x20340c7813d11e6)) (q (w 0xe262cd859d1036 0x201422587f51205 0x4f447f80010fe2 0x227247fc59b0b3a) (w 0x21fc117888f1152 0x108c17d84c08003 0xf9418184250986 0x2364462490387c6)))))) (q (q (q (q (w 0x22ac23688b7119a 0x103c1ef88a308aa 0x21c443f888f0822 0x11562ce88e10826) (q (w 0x224c46284211141 0x1086466888311b2 0x167422e83ed0019 0x130c26048f18b36) (w 0x11641f282fd0606 0x23c41f983e907c6 0x23c62e6859d0b36 0xbfc1f183cd0601))) (q (q (w 0x241fa841b07d2 0x16741ea85cd097e 0x144c40243cd8b36 0x1f9c42087f51062) (w 0x102442487df10ae 0x16740e3814307da 0x114426045138b36 0xbcc17b842311cf)) (q (w 0xffc21284c307fa 0x16741f183e50606 0x23bc46f43ff8b9a 0x109646688e511aa) (w 0x88c0a982c30451 0xc52261c59b0292 0x113c1f382ff062e 0x173400683e307f2)))) (q (q (q (w 0xf9e2cd859d07aa 0xc5622e840f11e1 0x1e421e6c40f0799 0x20643d08813086e) (w 0x1fd43dc88050f5a 0x1f5c3ed87e50f92 0x1edc3e281dd02ce 0x1fe43f4879b0f52)) (q (w 0x23462ce88171012 0x21c444d84e7112d 0x222c43a887b110e 0x133441b48bf9132) (w 0x2194266885c9113 0x20ec420884d106e 0x1f943eb87c49103 0x1dfa439c7f50f6e))) (q (q (w 0x202c3c68803085e 0x23460ed881711a2 0x1dac3c6877b0ee5 0x1e4420783e90efe) (w 0x166c2ce879b0f3a 0x10bc3c6877e90df 0x202c3d688030f42 0x1f943e487f50f72)) (q (w 0x1fe43f487d70fb6 0x1734481485b9012 0x11ac00388069207 0x20dc22e88031082) (w 0x211e2ce83df085e 0x167422e83eb1205 0x211444449038b36 0x219c434885510ba))))) (q (q (q (q (w 0xf32444c83f10a2 0x22ec45784470962 0x21fc44788a31156 0x106421c8871112e) (w 0x1092421c59d1192 0x109647b8511001e 0x2334273846d08b9 0x231445188d9112e)) (q (w 0x22bc45d88b91156 0x22a445988c1084a 0x2324470859d113a 0x17342ea85ca906b) (w 0x5bc0d685d30b97 0x20b62e8821b0b9e 0x231447788df11a5 0x22a423d88b911ca))) (q (q (w 0x21fc447889d106a 0x8f411d814f1086 0x85c25e88710966 0x23dc10c84bf115e) (w 0x2392410c59d0b36 0x234c23d88df11de 0x22e421c88c5106a 0x227445188a9112e)) (q (w 0x12cc11e823b029e 0x12fc45788bb1156 0x23242ce88f70432 0x205c405481f8b36) (w 0x20c43f388270fea 0x21443df88410fa6 0x21743d488690f6e 0x1024205886f0fbe)))) (q (q (q (w 0x1f341ff88030f12 0x104422584770efe 0x8e40a7876f0ef2 0x12f40a1813f0272) (w 0x167410784b3106e 0xb7412948118b36 0xcc0f9825703e2 0x6540cb81990062)) (q (w 0x20064828271040a 0x23a447a88fd1212 0x221446088d511be 0x21ec4538891116a) (w 0x21441df8863117e 0x20c43ae88410eaa 0x1da441388130ec6 0x202c3ba8817103a))) (q (q (w 0x1f8c3c587f70efa 0x1ebc3e787a10f4a 0x1edc3dc87bf0f5a 0x21bc3e887a90f86) (w 0x1dec3fd87870fce 0x1dac4018773101e 0x10bc21887df119a 0x11ac23683eb085a)) (q (w 0x1fc418a890308d2 0x8ec0a787911022 0x6fc096813f047a 0x4e40b287410382) (w 0x12cc41b882d0286 0x22bc10b84bd10e2 0x20a440d8219097e 0x8e441088891066)))))))) (q (q (q (q (q (q (w 0x242c2cb881f041e 0xc5240fc59b0b3a 0x12f425983f1082e 0x1ff62cd859d097e) (q (w 0x9543f7c2d703e5 0x814164825303e2 0x242448282af04e2 0x23d43aa88fd077e) (w 0x237c3b188e90eba 0x23043ba88d50ed2 0x1e2c45a88850efa 0x1e843d288a71122))) (q (q (w 0x1eb43d788bf10f6 0x1f0c42887b910c6 0x1f9c41887d11082 0x20743fd88271026) (w 0x206c405880f102e 0x20cc3f188290fee 0x21fc3df88890f9e 0x22743d4888f0f6e)) (q (w 0x22e43c388a910de 0x23643b988c50ef6 0x1f7c466876b1006 0xfac216842f0862) (w 0x240c234846b08da 0x8ec11c87f1062a 0x20dc0e081bf047a 0x85c25e88710966)))) (q (q (q (w 0x4fc3c884bf115e 0x1d0409687fd103e 0x50c09c821902ca 0x242c0a7882d041e) (w 0x1fb62cd859d11c2 0xab40ca82e70551 0x7d40188033032e 0x81416481f103e6)) (q (w 0x1d743aa83bf120a 0x1dec3b887690ec6 0x1ebc3d087a50f1a 0x1f5c3e187b90f5a) (w 0x23f440987eb1212 0x203c47a881d0ff2 0x1fd440d88e91016 0x234c3f3882911be))) (q (q (w 0x211446287d31066 0x1edc42a88b90f7e 0x22743d4886d1152 0x223c43787df10ba) (w 0x1e2420384090816 0x1f341ff880310fe 0x11dc23c88110efe 0x16fc3f684110896)) (q (w 0x220c3fe8791103e 0x22ec45588a11126 0x12fc41b8871115e 0x1dbc3bc84b3097a) (w 0x4fc11c8217029e 0x1d040e081bf025a 0x50c09c821902ca 0x242c2cb882d041e))))) (q (q (q (q (w 0x166c46485c10b3a 0x239e20e88e68b83 0x108c22683d707f9 0x207e2ce88e70982) (w 0x12ec1f183eb08ad 0x17342cd859d0826 0x13041e6881e8b7f 0xc0c1f288e70b7e)) (q (w 0xc1418384010602 0x117c184830b0852 0xc4c265830d061e 0x17341ea82ff0622) (w 0x108c1f8845691cf 0xff22dfc59b0b3a 0x16fe2df84170896 0xf6c1ef84af0962))) (q (q (w 0x1004214845f11ce 0xc34183830b061e 0x170417f83050612 0x173c0b28741025a) (w 0x4e410c820f029e 0x167441685d10286 0x17062cd83d50b9a 0x1004214845f0b7d)) (q (w 0xc34183830b061e 0x12cc17f83050612 0xf7c1f084af0962 0xf542e6859d07b6) (w 0x5ec16b81308b7f 0x83c40fc173024e 0x20b409f8139042e 0xaa23f6c59b0b3a)))) (q (q (q (w 0x74c15681d105ca 0x7cc0fa80310066 0x2414164820103e2 0x23a447a88fd1212) (w 0x22e446288d311be 0xefc447889d1152 0x21a43aa887f1042 0x21043b188510eba)) (q (w 0x204c3b888310ed2 0x205c40e877b104e 0x1f7c3ce880b0f0e 0x1f943f587af0fea) (w 0x1f143e487d70f72 0x203c3db87f911e6 0x206c3d288030f56 0x215442288331052))) (q (q (w 0x2284449888310da 0x102c45d885d1156 0x22bc3cc84070812 0x1ef447387cd07fe) (w 0x11e423d879110e2 0x1114225845108ee 0x1e0c2088417083a 0x86410b876f0ef2)) (q (w 0x50c09f81390472 0x53c2df8837105a 0x1fb40c38185041e 0x173c10d85cb0346) (w 0x242c2cb85c10ba2 0x10762cd859d1192 0x1f7622e84431205 0x2414100829b03a1)))))) (q (q (q (q (w 0x23a447a88fd1212 0x232c46988bd11be 0x227c45488b9045e 0x21ec3aa888b077e) (q (w 0x21443b188630eba 0x20c43ba88410ed2 0x1e2c41388130efa 0x202c3cd8817103a) (w 0x1ee43fb87df0f5e 0x1f4c3e187e10fce 0x1edc3f287bf0fae 0x1e5c40787ab0ff6))) (q (q (w 0x1dec41487871036 0x11943b988331006 0x1dac444846108c6 0x1f3418a87a5112e) (w 0x10dc21c83e91086 0x22bc3ee83f1086a 0x4e411d82390432 0x53c2df88370286)) (q (w 0x4ac0c38185041e 0x86c2e581a30fda 0x1fc42e085d10b9e 0x85c438882d083a) (w 0x166c2ce88d71216 0x111c25f88e68fb3 0x10041fe47cb8b7e 0xc141ec8443060e)))) (q (q (q (w 0x106425e82ff11ce 0xf542e6859d0b7e 0x7c416e8286860b 0x242448282010536) (w 0x237c47488f511fa 0x8bc46588d3117a 0xefc44f88a91172 0x1d7443d87551116)) (q (w 0x1da4428876310c6 0x1df441887751082 0x20743c588271026 0x1ebc405879b102e) (w 0x1f9c3dc87f70fbe 0x1f5c3e987c30fc2 0x1fec3db87e50f7e 0x206c3cb880f0f56))) (q (q (w 0x200c3bd88290f0e 0x118c23287731066 0x22240f9828b08c2 0xc543d288970ed6) (w 0x210c01880330f9a 0x10d421b843907d2 0x1f740e981d507e2 0x22bc18288710fb2)) (q (w 0x107409587f10f96 0x20dc3f68185030e 0x17042e581a30b7e 0x85c107814f0b9e) (w 0x8ec11c821b0432 0x17440a1813f0272 0x235c4858597105a 0x65210dc59b0b3a))))) (q (q (q (q (w 0x66415485c185c6 0x95c01880330556 0xabc138825304aa 0x23f41df8909120a) (w 0x1d7447a88e50eaa 0x237c3b188e911de 0x23143b888d30ed2 0x22a43c688b90ef6)) (q (w 0x227c44287a10f4a 0x222c44887ad0f5e 0x21a43e188790f72 0x21043f588510fae) (w 0x209c40688310ffe 0x202441488171036 0x1f9c42287fb1066 0x1efc43687d310aa))) (q (q (w 0x217444787b710fa 0x102c45187a90fbe 0x1e243ce84070812 0x1dfc3c883e7112e) (w 0x106427284e709d2 0x1fc441b83150826 0x165c45788bb1156 0x23242ce88f71216)) (q (w 0x154e2a98400883b 0x167421183fd084e 0x1d541df88008fb3 0x1dd43b487630eba) (w 0x1e7c3d2878f0efa 0x1f0c3dc87ad0f5e 0x23f43f289090fae 0x202440988f50ff6)))) (q (q (q (w 0x237c40b881911d2 0x231c41888d3104e 0x21ec44288b51102 0x226c445888d114e) (w 0x10dc21c8897113e 0x21dc44387d9086a 0x20bc41c884b10c2 0x21444028815104a)) (q (w 0x21fc3f088690fee 0x22743df888f0fa6 0x22e43d488a90f6e 0x22f43c488cb10de) (w 0x1dac3bf887110ba 0x12bc26684cf09a2 0x70c20e83db07be 0x22bc0b28741037e))) (q (q (w 0x242e987cd0fe2 0xbf4224844f08a6 0x50c2e8882d0436 0x8e411d8139027e) (w 0x53c10782170432 0x165c2e7876f0ef2 0x166c46b859d1216 0x6740d084c2829f)) (q (w 0x69c111482d822a 0xc40a882270292 0x166c41681270262 0x94c17481f08437) (w 0xc401b825503f2 0xb3c12e825f04ca 0x1d541df890504d2 0x24243b487630eba))))))) (q (q (q (q (q (w 0x23d43bd88fd0ee2 0x237c3cd88e90f1a 0x8bc3dc88d30f5e 0x1f6c45488970f92) (q (w 0x1fa444e88a3110a 0x21fc3ff888f112a 0x2074434880d1026 0x20ec41488531036) (w 0x209c41f88311066 0x2024436881710ae 0x1f9444987fb1106 0x1f1445587d71142))) (q (q (w 0x1eac46587b7116e 0x1d343d2885d117a 0x4dc0ab815b0f9a 0x1e5c41687bd0436) (w 0x1dfc3f888710f12 0x940b2816f02e2 0xb43b787790ba6 0x133409780090892)) (q (w 0x53c42484d1099e 0x10e421b843502ea 0xf6c1ef84af0fb2 0x12b417c844f08a6) (w 0x235c48585970b9e 0x20b220ec59d0b36 0x200609085d3004a 0xa3a14dc16b0ba5)))) (q (q (q (w 0xd4148819b0b82 0x90412182470062 0x24244828273052a 0x233447488f511fa) (w 0x234c46c83bf11be 0x22e43ae88c50eaa 0x227c3b488a90ec6 0x21743be888d0eea)) (q (w 0x218c434878b10ea 0x1ebc42887a10f4a 0x20c43dc88410f5a 0x205c3eb88270f86) (w 0x1fdc3fd880b0fca 0x1f4c40d87e1101e 0x1edc41987bf1052 0x21bc42a87a9108a))) (q (q (w 0x1dec43c878710ce 0x221445187731122 0x225c3b587911006 0xfcc47d842f0862) (w 0x135426b84d907da 0x92c126831511e2 0x22ec455880102f2 0x20dc3e687f1115e)) (q (w 0x6740cf81a10382 0x53c08a811b0242 0x24229844f0892 0x242c2cb829b083a) (w 0x23242cd859d11c2 0x17060b885d282f3 0x89c0b980250445 0x942e9417b82f6))))) (q (q (q (q (w 0x4c409380390f8f 0x170414d817b0062 0x21c426c84208f77 0x2384207841308ba) (w 0x106400644218b3a 0xae4129400d91e2 0x23f4484890504d2 0x235446f88e911ea)) (q (w 0x221445488b31182 0x225c4478895113a 0x1d5422a887f077e 0x1d8c428875d10d2) (w 0x1dc441887691082 0x205c401877b104e 0x1e74404880f0f0e 0x1ee43f287af0ff6))) (q (q (w 0x1f6c3e287c90fae 0x1ffc3d587e90f6e 0x20a4450881b101a 0x211445b88331156) (w 0x1e9446c8855118a 0x10b426b88cd10da 0x1e6426a84d910ba 0x10843c8845d10e2)) (q (w 0x103c209842f0862 0x49c0948157001a 0x1de43c1813104aa 0x11243de80090ede) (w 0x114c3f8841d106e 0xf4422787cd0502 0x17040a787bb034e 0x2384485829b02f2)))) (q (q (q (w 0x9f23d9c59b0b3a 0xae412e825305c6 0x23f4484890504d2 0x23a43aa88f5077e) (w 0x23543b188df0eba 0x22cc3b888c10ed2 0x22143c388a90ef6 0x223c44a879d113a)) (q (w 0x115443f87af112e 0x21443e488690f72 0x20c43f488410fb6 0x203c41387ff1006) (w 0x202440d8817101a 0x22ac3fd88291142 0x211445b87e51066 0x1f1442a88c50fae))) (q (q (w 0x23343db886d11b2 0x135c26c87ab10ba 0x21c43d2879909aa 0x10c4210879108ba) (w 0x103c209842d085e 0x86c0948157001a 0xf443d9803104be 0x69c11082810f9a)) (q (w 0x1de43c187f10f76 0x114c227814f0ede 0x11243de829b0012 0x107441b81790b82) (w 0x1674470890b0b2e 0x5bc2e947b38b36 0x2ac2cb47b38f66 0x2b605685968157)))))) (q (q (q (q (w 0x165a057c0af0b2d 0x2cc2cb40b18162 0x37e06f85968167 0x165a073c0e70b2d) (q (w 0x3ac2cb40e981d2 0x165c076859881d7 0x165c077859881db 0x165c078859881df) (w 0x165c079859881e3 0x165c07a859881e7 0x165c07b859881eb 0x165c07c859881ef))) (q (q (w 0x165c07d859881f3 0x165c07f859881f7 0x165c080859881ff 0x165c08285988203) (w 0x165c0838598820b 0x165c0848598820f 0x42e08585968213 0x4362cc810d0b2d)) (q (w 0x4d62cd81350b39 0x4de2cd81370b39 0x4e62cd81390b39 0x4f62cd813d0b39) (w 0x4fe2cd813f0b39 0x50e2cd81430b39 0x166a0a4c1490b35 0x5642cd415782ae)))) (q (q (q (w 0x56e0ad859a82b3 0x166a0aec15d0b35 0x63c2cd418d831a 0x6460c8859a831f) (w 0x166a0c9c1930b35 0x7242cd41c7838e 0x72e0e5859a8393 0x166a0e6c1cd0b35)) (q (w 0x8ec2cd42398472 0x8f611e859a8477 0x165a11fc23f0b35 0xb7c2cb42dd85ba) (w 0xb86170859685bf 0x165a171c2e30b2d 0xb9c2cb42e585ca 0xba6174859685cf))) (q (q (w 0x165a175c2eb0b2d 0xbbc2cb42ed85da 0x17341ea82fe85df 0xc7e18f859c85ff) (w 0xc92191c5cd0645 0x173419a43258b9a 0xdde1bb8598866b 0x16621bcc3790b31)) (q (w 0xdf42cc437b86f6 0xdfe1bf859886fb 0x16621c0c3810b31 0xe9c2cc43a5874a) (w 0xea61d48598874f 0x16621d8c3b10b31 0xed42cc43b38766 0x16641db8596876b))))) (q (q (q (q (w 0x16641dc8596876f 0x16641dd85968773 0x16641de85968777 0x16641e08596877b) (w 0x16641e185968783 0x16641e285968787 0x16641e38596878b 0x16641e48596878f)) (q (w 0x16641e585968793 0x16641e785968797 0x16641e98596879f 0x17362e683e28b2f) (w 0xfa62ce83e90b35 0xfae2ce83eb0b35 0xfb62ce83ed0b35 0xfbe2ce83ef0b35))) (q (q (w 0xfc62ce83f10b35 0xfce2ce83f30b35 0xfd62ce83f50b35 0xfde2ce83f70b35) (w 0xfe62ce83f90b35 0x166e2ce83fb0b35 0x16721fec3fd0b39 0x10242ce4407880e)) (q (w 0x102e205859c8813 0x1672206c40d0b39 0x10dc2ce4435886a 0x10e621c859c886f) (w 0x167221dc43b0b39 0x11ac2ce446988d2 0x11b6236859c88d7 0x1672237c46f0b39)))) (q (q (q (w 0x135c2ce44d589aa 0x136626c859c89af 0x16622cec4db0b39 0x15b42cc456b8ad6) (w 0x15be2b785988adb 0x16622b8c5710b31 0x15d42cc45738ae6 0x15de2bb85988aeb)) (q (w 0x16622bcc5790b31 0x15f42cc457b8af6 0x15fe2c0857e8afb 0x161a2c2c5850b05) (w 0x16342c545898b12 0x163e2c8858e8b1b 0x167a2cac5950b25 0x16942d1459f8b42))) (q (q (w 0x16be2d885ae8b4b 0x232a45dc8c91175 0x238446c48cb91ae 0x23b647688e291b3) (w 0x2422477c8f711dd 0xa74120490b9216 0x174a484c90504d6 0xaa23d9c7b302ca)) (q (w 0x9841748033055a 0xb1c136825d032a 0x239447e890b120a 0x23a447783bf11ea) (w 0x234c3ae88df0eaa 0x22e43b488c50ec6 0x1dec45488970ee2 0x22443c6889d1146))))))))) (q (q (q (q (q (q (q (w 0x1ebc43c87a10f4a 0x214c3dc88690f5a 0x20c43ea883b0f92 0x205c3ff88270fd6) (q (w 0x1fec40d8809101a 0x1f4441987e71052 0x1edc42b87c5107e 0x217443e87a910da) (w 0x102c44a886f0fbe 0x22143c484070812 0x13a43bf800d1092 0x104c25a84e509ce))) (q (q (w 0x1074227876f0ef2 0x8c408b84490f7a 0x22ec45588a10466 0x114c3f88009115e) (w 0xb414d81b9038e 0x5e42e0814f0426 0x23de3d9811d042a 0x2414136820b0329)) (q (w 0x1d5447e83bf1216 0x1d8c474875d11ea 0x1dd446a876911be 0x1e2c45a877d1182) (w 0x1e843d288a7112e 0x1eb43d78899113e 0x1f2443b87b9111a 0x1f9442587d510c2)))) (q (q (q (w 0x20bc3fd88031072 0x205c41288091016 0x20c44028827102a 0x21343f0883b0fee) (w 0x21ec3e288650fa2 0x22743d488910f6e 0x22e43c388a910de 0x23643b988c50ef6)) (q (w 0x2174466876b110a 0xfb447d842f0862 0x21c426a84d709b2 0x1e4447b831511e2) (w 0x11243de841d089e 0x22bc1198231022e 0x72c22987f10012 0x84c016829b0372))) (q (q (w 0x8540bc85c1029e 0xc5247bc7b3023a 0x792471c3f30832 0x235e12e88e185ba) (w 0x242c482826d0416 0x23d43aa88fd077e 0x237c3b188e90eba 0x23043ba88d50ed2)) (q (w 0x225c3c588b50efa 0x227c3d087a5114e 0x22343d687af1132 0x21843e488770f72) (w 0x20e43f2884b0faa 0x202c41787fb1006 0x205440b88251012 0x1fdc4188805104e))))) (q (q (q (w 0x1f4442687e11076 0x1edc43d87c510ca 0x21bc44e87a91122 0x1dec45c87871152) (q (w 0x221446c8773118a 0x10c442e88cd0ed6 0x13641f688fb085e 0x23c443884d509ae) (w 0x8c408b87bd062a 0x1fc43c888af0466 0xb414d81b90396 0x5e42e0814f0426))) (q (q (w 0x97c3d9811d042a 0xcc0f481970062 0x107447188f70332 0x112422784530012) (w 0x9b4163825c9193 0x239447e890b120a 0x23a447783bf11ea 0x234c3ae88df0eaa)) (q (w 0x22e43b488c50ec6 0x1dec45488970ee2 0x22443c6889d1146 0x1ebc43c87a10f4a) (w 0x214c3dc88690f5a 0x20c43ea883b0f92 0x205c3ff88270fd6 0x1fec40d8809101a)))) (q (q (q (w 0x1f4441987e71052 0x1edc42b87c5107e 0x217443e87a910da 0x102c44a886f0fbe) (w 0x22143c484070812 0x13a43bf800d1092 0x104c25a84e509ce 0x65c018825f1192)) (q (w 0x1fc40dc81c711ee 0xb40a7876f0ef2 0x45c0bc85c10f7a 0x8cc1188215023a) (w 0x22bc45d88ab1142 0x238c3c887b30426 0x113c2298009083a 0x74247bc29b0892))) (q (q (w 0x75c12e88c985be 0x66c018803504be 0x8341368195032e 0x23d447e890b120a) (w 0xefc46e87a511d6 0x1ee43aa88cf0f5e 0x22d43e4875d1182 0x225c3ed87df0ec6)) (q (w 0x1fa43f58769114e 0x1fe43b88899113e 0x21d4404877b111a 0x209c432881711a2) (w 0x20ec41c8831109e 0x21a44128853105e 0x22444028879102a 0x22a43f2889d0fea)))))) (q (q (q (q (w 0x23143e288b90fae 0x237c3d488d30f6e 0x102c477886f10ba 0x23943c484070812) (q (w 0x1dfc0068849110a 0x12d427284e709d2 0x53c3b787790826 0x1ef414d841d08a6) (w 0x45c0bc85c10892 0x22bc1198231023a 0x77c00487b30426 0x113c47b81a50f9a))) (q (q (w 0x654176828e91a3 0xc401a81970526 0xb2c12e825f04c6 0x23f4485890504da) (w 0x23a43aa88f5077e 0x1d8c46f88cd0eba 0x23143b488d311b2 0x225c3be88b90eea)) (q (w 0x2274451878b1152 0x1ebc44887a10f4a 0x21943dc887b0f5a 0x20ec3ed884d0f92) (w 0x209c3fc88310fd2 0x216c40d8817101e 0x1edc41987c51052 0x21bc42887a9107e)))) (q (q (q (w 0x1dec43f878710d2 0x200c4428773112a 0x10bc218885d0ed6 0x135c26c83ed11f6) (w 0xc54478887109aa 0x6940ed87cd11a2 0x2284471879111ee 0x8cc45788bb1156)) (q (w 0x45c08e82130462 0x5e43de85c10f66 0x114c004841d0536 0x10760a78449089e) (w 0x1054187830d05fd 0x12e422b88f108be 0xb840ca4179896e 0xa440cd828f0f67))) (q (q (w 0x74c0eb8031006a 0x17443e548f783a2 0x10742e78179062a 0x14ec21441a582ee) (w 0xfcc17f84230612 0x12ac188453b8972 0x234626082ff0996 0x111c2e8853b0baa)) (q (w 0x10742e781a507ba 0x6960d6817702de 0x23ee00284b50609 0x173c25685d10b7d) (w 0x10542ea88e690b7 0x110c22683f11206 0x6b442d81a507ee 0x107447d816f02ee))))) (q (q (q (q (w 0xbac147485b8b9e 0xd40cb8293032a 0x7c40f981f70062 0x6964828205059a) (w 0x96c0f882e104a5 0x7b4018803703e6 0xae40fe81e503ce 0x1d743aa83bf120a)) (q (w 0x242c3b887690ec6 0x23d43c388fd0ef6 0x237c3d788e90f3a 0x23043e488d50f72) (w 0x22a43f588b30faa 0x227444287ff1006 0x2254406880f1026 0x21fc40d881d111e))) (q (q (w 0x215c41988671052 0x20c442c8841108a 0x205c441882710d6 0x1fec45088091126) (w 0x1f4445b87e71156 0x1edc46c87c5118a 0x1f7c14087ab119a 0x56401c87bd0f4a)) (q (w 0x21c4416879902ae 0x5ac0b887910436 0x6cc3b787790f06 0x2124236846b08d2) (w 0xbc42d87f1029e 0x10bc216812b11ce 0x113447d89030862 0x20dc1f884430896)))) (q (q (q (w 0x173c1fb841d0b7e 0x794172828e83db 0xc401a81e70526 0x7f40f881f303ee) (w 0x242c1df8905059a 0x23d43ae88fd0eaa 0x237c3b488e90ec6 0x23143bd88d30ee2)) (q (w 0x22a43ce88b90f0e 0x1ee444e88350f5e 0x1f5443c87c91122 0x200c42b87eb10ce) (w 0x203c40988410ffe 0x206c40e8831101a 0x20cc40b8829104e 0x21643fd88451012))) (q (q (w 0x21f43e8886b0fce 0x22143db88950f8a 0x92c126824f0f56 0x5f43d287df0f32) (w 0x4d40ab81590f22 0x6cc3b787790f06 0x2124236846b08d2 0xbc42d87f1029e)) (q (w 0x10c4217842d0256 0xfc422588fb1206 0x22840d187bd106e 0x6bc45788bb1156) (w 0x16fc47381ed0baa 0x173c22183f7083a 0x5a411142cd889a 0xc40a882270292))))))) (q (q (q (q (q (w 0x6bc16681270262 0x53c0f685d50346 0x4ac473802f0366 0x107447d85bf1206) (q (w 0x110c225844d0b9e 0xa3a0f6c3f107ee 0xcc14881e911c2 0x7440e981d50062) (w 0x242c4828207052e 0x233447488f511fa 0x231446988d911be 0xefc44e88a91172))) (q (q (w 0x1d7443d87551122 0x200c429876310c6 0x1dd4405883b0ed2 0x1df43fb87df1062) (w 0x1e2c3f087e7104e 0x1fec3cd87d111fe 0x1edc40487af0f8a 0x1f243d5881d0f72)) (q (w 0x63c1c487a51026 0x11ac23481b3031a 0x4ac42d87f108da 0x4843de842f085a) (w 0x1dcc3bd87870f2e 0x20a41f581170ed6 0x219c42b883f1066 0x22ac450889510fe)))) (q (q (q (w 0x221410988af1176 0x16fc48184310466 0xfc4221844b089a 0x23ec0f6821110e2) (w 0xfdc42485cf083a 0x5f40dc48e1829e 0x84410988e1059b 0xbc09581ed0242)) (q (w 0x53c2df88e71206 0x216c2e7841d11f6 0x112c22183f70366 0x9020f6c3f1089a) (w 0x7cc12481f105c2 0x74c0ec8031006e 0x2414100829d03a2 0x7b62e881ec91c3))) (q (q (w 0x7de089815f0291 0x7dc0b98135036d 0x8b41118025004e 0x49a0aac1550302) (w 0x5fc0fb8173026a 0xcc01a813102a6 0x89c114822b0062 0x6c401180270446)) (q (w 0x5560aa8037037a 0xffa0dec4ad0b7d 0x6c622e8411088a 0x173620884450b99) (w 0x173422b83dd0845 0xc3c1f2842908be 0xc2418683030616 0x6c425c82ff0602))))) (q (q (q (q (w 0x7c2180c1bd11f6 0xefc482890703fa 0x1da43b1875d0eaa 0x1e6c3c6877b0ee2) (w 0x1f5c3e187b90f5e 0x200c47e87eb1216 0x203c40988f50ffe 0x206c40e88e9101a)) (q (w 0x20cc469882911be 0x21644548845045e 0x220c447886b113a 0x2284433889310fe) (w 0x22dc42088ab10ae 0x205c41388cb1062 0x1f4c3f387fb1012 0x1e5c3d587b70f7e))) (q (q (w 0x11943c487df117a 0x1fc43d2846108c6 0x10dc424800d0efe 0xfcc2078417086a) (w 0x5640de88370602 0x5ac10d812902ae 0x1c4438c85d10b96 0x1dbc3bc86f50e0e)) (q (w 0x23ec438885b029e 0x7b43e685cf083a 0x55413f8221035e 0x7c2184c14f10b6) (w 0xefc4828201059e 0x1d7447e87551216 0x1da4474876311ea 0x1df4469877511be)))) (q (q (q (w 0x22a444b878b045e 0x1ebc44e88a30f36 0x1f0c43f87b9111e 0x215c3eb87df10ce) (w 0x1fec42087e50fce 0x209c40788131062 0x20a440b881b103a 0x21143fb88331016)) (q (w 0x21ac3e988590fc2 0x224c3db88830f7e 0x22ac3cb88a10f56 0x1e943bd88b70f0e) (w 0x10d421b87731196 0x11743b58803117a 0x118c232870b1092 0x23c429d83d908c2))) (q (q (w 0x216c47d814f0fe2 0x10740de81ed0f9a 0xa740e8430d8b9e 0x1d541df89050402) (w 0x23f43b1890b0eba 0x23ac3b888f50ed2 0x233c3c388dd0ef6 0x22cc3d788c10f3a)) (q (w 0x1f2445487df0f72 0x1fe4479889d0fd6 0x21744078813111e 0x21b440d881d10fe) (w 0x20cc42b882910ce 0x216441888451082 0x220c40b886b104e 0x22843fa88931016)))))) (q (q (q (q (w 0x22dc3eb88ab0fca 0x234c3db88c50f8a 0x21243d288df0f56 0x101c204840b11de) (q (w 0x200c472879907da 0x11ec3c883010f7a 0x105c222847708f2 0x1e0c0de8837061a) (w 0x53c2e7876f0ef2 0x7b43e6885b083a 0x23f4485890887cb 0x23a43aa88f5077e))) (q (q (w 0x23543b188df0eba 0x22c43ba88c30ed2 0x22643c588a70efa 0x21743d6888b0f42) (w 0x218c43487b910f6 0x1f7c42880130f86 0x1f943f388410fae 0x203c41387fb1062)) (q (w 0x20a4405881b102e 0x21143f088330fee 0x219c3df88550fa6 0x223c3d4887f0f6e) (w 0x22a43c3889d0f3a 0x23643b9822f0ef6 0x23343b58803117a 0xfb4230846308ca)))) (q (q (q (w 0x1f7447884d509b2 0x21c40f6814f106e 0x1fc42e7841d11f6 0x154c22d490990b6) (w 0xf84256845707fa 0x154e20f841b07b6 0x9ac0e882e304b9 0x23f44858905053a)) (q (w 0x23a43aa88f5077e 0x23543b188df0eba 0x22c43ba88c30ed2 0x22643c588a70efa) (w 0x21743d6888b0f42 0x218c43487b910f6 0x1f7c42880130f86 0x1f943f388410fae))) (q (q (w 0x203c41387fb1062 0x20a4405881b102e 0x21143f088330fee 0x219c3df88550fa6) (w 0x223c3d4887f0f6e 0x22a43c3889d0f3a 0x1dcc12f822f0ef6 0x200c45e803111b2)) (q (w 0x119412188cd0ed6 0x13641f6846108c6 0x23c448484d509ae 0x1fc42a988370fba) (w 0xf9420d841f0f22 0x4ac0af8185030e 0x7640fc83090226 0x173c20e88fb10e2))))) (q (q (q (q (w 0xa0413f81ed0f9a 0x53c42d81550506 0x154c484879083b3 0x10742e7841b083e) (w 0xbac12e490983da 0x241410082cf03a2 0x23f43aa890b077e 0x23a43b188f50eba)) (q (w 0x234c3ba88df0ed2 0x225c3c5822f0efa 0x2274451879b1152 0x21fc3dc888f0f5e) (w 0x1f5c3ef88670f86 0x21043f287e710ae 0x203c40988310ff6 0x205c40d881d104e))) (q (q (w 0x1fdc419880b1052 0x1f4c42c87e1108a 0x1edc44187bf10d6 0x1e5c45087ab1126) (w 0x1dec45b87871156 0x1e940e987731196 0xc43b58803117a 0x11943858435086e)) (q (w 0x7cc1ec846108c6 0xc34478884908ba 0x216c0a787f10a76 0x7b43e688fb10e2) (w 0x14ee2e7841d037a 0xb8401881f303e1 0xa740e8824103a6 0x1d541df89050402)))) (q (q (q (w 0x23f43b1890b0eba 0x23ac3b888f50ed2 0x233c3c388dd0ef6 0x22cc3d788c10f3a) (w 0x1f2445487df0f72 0x1fe4479889d0fd6 0x21744078813111e 0x21b440d881d10fe)) (q (w 0x20cc42b882910ce 0x216441888451082 0x220c40b886b104e 0x22843fa88931016) (w 0x22dc3eb88ab0fca 0x234c3db88c50f8a 0x21243d288df0f56 0x101c204840b11de))) (q (q (w 0x200c472879907da 0x11ec3c883010f7a 0x105c222847708f2 0x24240de88370a76) (w 0x4ac0af8185030e 0x1dbc3bc8783024e 0x173c20e88fb10e2 0xa0413f81ed0f9a)) (q (w 0x53c42d81550506 0xdc13282490266 0xb9c0f2424983b2 0x241448381fd04ba) (w 0x1d8c3ae8755077e 0x1dc447e87691216 0x1e34474877b11ea 0x1ebc469879b11be)))))))) (q (q (q (q (q (q (w 0x22a444b87b9045e 0x1f5c44e88a30f86 0x200c43f87eb111e 0x203c40988670ffe) (q (w 0x206c40e8857101a 0x20cc41888291082 0x216440b8845104e 0x220c3fd886b1012) (w 0x22843e988930fce 0x22dc3db88ab0f7e 0x22f43cb88cb0f56 0x118c23287890fbe))) (q (q (w 0x1dfc3f887a508c2 0x10e447181e71092 0x103c20b8435086e 0xc04018883707e6) (w 0xc242e881f3037a 0x4a409a815702b2 0xdc13282490226 0x1c1c388871903b2)) (q (w 0x21c43b787790dea 0x1f342e7841d11f6 0x216c0aa827f03da 0x53c0aa81b5029e) (w 0x12dc3e541b590b6 0x1d1e3a3817a83b3 0x5ee1f683f30601 0xc4425584cb0982)))) (q (q (q (w 0x1d1c0b285d505fe 0x4f42e881bd03b2 0x6d40d381a9026e 0x173c20e88fb029e) (w 0x5ea0dac1ed10b6 0x1ecc154417b83b2 0xc401982ab0332 0xac40f281e703d2)) (q (w 0x23f448589050416 0x23a447788f511ca 0x234c1df87b391be 0x22e43ae88c50eaa) (w 0x22743b488a90ec6 0x21fc3bd888f0ee2 0x1e843d288690f1a 0x20ec3d687af10a6))) (q (q (w 0x209c3e488310f72 0x1fac40c88030faa 0x1fd43fc88051016 0x1f4440e87e71012) (w 0x1edc41987c51052 0x21bc42b87a9107e 0x2174409878910da 0x11ec3bf87bd0fbe)) (q (w 0x1024205847708f2 0x11741eb83d9080e 0x1dbc3bc87910602 0x4bc08e811710b6) (w 0x4f40e481c70462 0x22ac45088931106 0x84c0ec88af1176 0x212447d8871036a))))) (q (q (q (q (w 0x10740f685d102f6 0x235a17fc14f0b9e 0xc4019825f03d2 0x9b40ca81970332) (w 0xefc105c9050416 0x1d8c485875d0eaa 0x1dd447a876911fa 0x1e3c46f877d11d2)) (q (w 0x231c3cf87a511a6 0x1ee445a87ad0f5e 0x227c3e188a7112e 0x1f9c44587d11132) (w 0x218c3fd880310f6 0x207442988091016 0x20cc41888291076 0x215c40c883f104e))) (q (q (w 0x21fc3fb8867100a 0x22743e7888f0fc6 0x22e43db88a90f7e 0x22f443788cb0f52) (w 0x118c23287890fbe 0x1fc4409876b08c2 0x10e41f488e30efe 0x103c20b8435086e)) (q (w 0x22bc0bd884905fe 0x72409e85d103b2 0x53c3b78779038e 0x23ec43881ed10b6) (w 0x47408b85cf083a 0x6d411a8213025e 0x75446482a885ff 0x7a401880330556)))) (q (q (q (w 0x81c15881e503ce 0x239447e890b120a 0x237c47488ef11ea 0x23143aa88d3077e) (w 0x22a43b188b90eba 0x223c3b8889d0ed2 0x21a43c6887f0ef6 0x214c40187df0f36)) (q (w 0x20ec40587eb0f5e 0x20c43fa87f90f72 0x209c3f288090f92 0x23fc3eb881d0712) (w 0x1edc41987c51052 0x1e5c42b87ab107e 0x2174409878910da 0x11ec3bf87bd0f4a))) (q (q (w 0x1024205847708f2 0x11741eb83d9080e 0x5d40c6818f0602 0x22844498883059a) (w 0x22bc42488bb1156 0x1f342e881d902f6 0x84c10a823105fe 0x6d408b811d025e)) (q (w 0x216c0a7876f0ef2 0x107447d887103da 0x5ec47341b58b9e 0x5ac2e885d5037a) (w 0x8560d1812d0b9e 0x6f40bd802f11cd 0x4b410a85d1105a 0x53c2e781b50242)))))) (q (q (q (q (w 0x9020dac1ed083a 0x7cc12381f105be 0x65c0cd8031006a 0x24141028273032a) (q (w 0x1d743aa83bf05ff 0x1dc448587690ec6 0x1e3447a877b11fa 0x23743d087a511d6) (w 0x1ee446787ad0f5e 0x1f5c45a87c31182 0x1fe444c87eb114e 0x217440788131116))) (q (q (w 0x21b440d881d10f2 0x20cc42b882910ce 0x216441888451082 0x21f440b886b104e) (w 0x22743fa888f1016 0x22e43e988a90fce 0x234c3db88c50f7e 0x21bc3ef88df0f52)) (q (w 0x101c204840b11de 0x1e4440188e50f12 0x11e423d877f07fe 0xc54208841708ee) (w 0x5ec41b88af1092 0x1dbc3bc81bd03b2 0x173c20e88fb029e 0x8440b4816310b6)))) (q (q (q (w 0x4540da824f043a 0x1f340e081bf025a 0x6521c4c1ed033a 0x66c14782e385c6) (w 0x91c01880350522 0x9cc14a82410486 0x1d743aa83bf120a 0x1dec3b887690ec6)) (q (w 0x1ebc3d087a50f1a 0x1f0c48587b90f5a 0x1fac47a87d711fa 0x203446e87ff11d6) (w 0x230c40d88cf084a 0x229c41988b11052 0x216442e8899108a 0x21e4435886d1116))) (q (q (w 0x215c447886710fa 0x20c44548841113a 0x205c46388271166 0x1fec46f880911a6) (w 0x22f447287e711de 0x143c288800f0fbe 0x117420384090816 0x107447d883707fe)) (q (w 0x93c10e82110b9e 0x1e440e181bf025a 0x216c20f87f10836 0x1ea43db87bf0fa6) (w 0x10543bf878910de 0x5a43b787790712 0x1f3408a81b502c6 0x53c42481ed033a))))) (q (q (q (q (w 0x154e25885528a23 0x107c2a981790a21 0x107447d812d0712 0x5421c4c1ed0b9e) (w 0x49c0a4813105ae 0x7c416f8286824f 0xc401a81f3051a 0xadc0f281e703d6)) (q (w 0xefc485890503fa 0x1d7447a875511fa 0x22f446f876311d2 0x1dc446588d30ed2) (w 0x22a43bd88b9045e 0x222c3cd889f0f1a 0x219c3dc88790f5e 0x21043eb88570f86))) (q (q (w 0x1ffc40188310fd6 0x20344078813104e 0x202440d881d102e 0x1f9c41987fb1052) (w 0x118c23287df108a 0x56441b845908c2 0x1f4c20b87f1086e 0x1e5c3d587b70f7e)) (q (w 0x1de4207877f0f12 0x55c21a87a50ede 0x21f443588590f9a 0x10e444b88a3111e) (w 0x6a409381290602 0x5a410f81710b96 0x22ac12681ed029e 0x17440ec88af1176)))) (q (q (q (w 0x216c0b182110712 0x6d410e85cf083a 0x17440de817b1092 0x173c0a7841d03da) (w 0x1c541e48102829f 0x1c8c392871b0e3a 0x1bd438387110e32 0x1d4c3ab80f901ee)) (q (w 0x53c3b387610eb6 0xee41dd81108207 0x1cb439c874b0e86 0x3e407687310206) (w 0x1d243ab873d01ee 0x1d9c3b0875b0ea6 0x23ec468414f829e 0x5c42ea48d183b2))) (q (q (w 0x1cd43a5873a8eaf 0xef41e281038e86 0xeec1e181028223 0x11bc23383148207) (w 0x11f431d86410c62 0x196432f86490c96 0x12e425986650cce 0x191432a84bf097a)) (q (w 0x9440aa441d8c6a 0x1b440f6c23f0d9a 0x1a8436186b1046e 0x1a8c35386b30d6e) (w 0x19c433e86870d26 0x1ad430d8627083a 0x1b3c30186c50c1e 0x1ba42f486dd0bf2))))))) (q (q (q (q (q (w 0x1bfc2ec84c50bc2 0x6a40d681af0bae 0x19c034806b0346 0xbec2f785d500ca) (q (w 0xc1c383850706 0x1bfa0dac2f70bb6 0x1ba401c84c5050a 0x1b4411f86dd0436) (w 0x1a8436186b1046e 0x1a8c35386b30d6e 0xc1c28383005e 0x10cc2fd44c58d6a))) (q (q (w 0x183c3a786050fba 0x18e4316861b10b7 0x196432f864908fa 0x19f433886650cce) (w 0x195426286930d0e 0x186431486350c8a 0x17a42f985ff0c16 0x176436a85e10d8a)) (q (w 0x5c42eb86230d9a 0x14c0b2816b02de 0x6d4011804d00a2 0xe1c17e82f70bb6) (w 0x12fc25e84b90966 0x23460de88d0836b 0x17a42f085d90bad 0xf6c3ec44c58be6)))) (q (q (q (w 0xe2636684eb062a 0x1a9435a86c50daa 0x19f4343821f8d32 0x10cc21d86670ce2) (w 0x14c2fd86090cbe 0x174c026804f00a2 0x181430886470caa 0x18d4313861b0c1e)) (q (w 0x113c22483550c96 0x1894319800908a6 0x13142ff860b0c32 0x1d23cdc2f50bb6) (w 0x1fc038808105ae 0xb405680b10166 0x7140e6835306a2 0x1a0c10f8688815b))) (q (q (w 0x10cc1a38617015a 0x184430286090bf6 0x18c430d861d0c1e 0xf3c31a86370c4e) (w 0x114c227844906a2 0x14c027804d0012 0x197c331866f0cf6 0x194c1aa85d300a2)) (q (w 0x186431286330c86 0x176c26285ff0c16 0xf7c3ec465385ea 0x1b34275831507b6) (w 0x1a9435a86c50daa 0x19c433e86870d32 0x194c32286550cce 0x114c227844905ea))))) (q (q (q (q (w 0x14432f80530012 0xe62329c3550ba6 0x1b341b483950626 0xd3c1d386d506c6) (w 0x194430b86c50672 0x1a9404380ad0d6a 0x1a1c34686990d06 0x196c33386710cfa)) (q (w 0x18ec32286310caa 0x18842fd86270c6a 0x185430886050c36 0x194c20c843b0c12) (w 0x13c02880530cbe 0xf241e785d3009a 0x13142ff835506a2 0x18ac30f82f50bb6))) (q (q (w 0x1aa434e86490c72 0x190436986c70d72 0x194e1a986590f36 0x19ac32f80510ba5) (w 0x194c345867f0cea 0xd543e386910d3a 0x1b4c36386b90d52 0x1bd437586df036a)) (q (w 0x1c8438b870f0e02 0x234219cc3c90e3a 0x1b7c0da83390b9e 0x1c3c38086f50dd6) (w 0xf2438e87210e2e 0x178c1a586168673 0x86c341815d015a 0x19f410985ed0d1a)))) (q (q (q (w 0x182433881b90bee 0x185433381cd0c0e 0x188432a86410c26 0x191432586310c3e) (w 0x18e431a863b0c56 0x196430d86490c4e 0x2004302866b0c1e 0x5c42f085fb0cbe)) (q (w 0x134027805102de 0x175c14d85d30bb2 0x1a74345867f0cea 0x34348812b0866) (w 0xd5422484530f8e 0x1314016835106a6 0xfcc1fb85db0602 0x166c25684b707da))) (q (q (w 0x1aa41e78339044a 0x6d436986c70d72 0x1c0437a86eb0dbe 0x1c7439087170e1e) (w 0xfdc3ee41b58792 0x17440da433991e2 0xd2e36386b8836b 0xc7e18f838511a1)) (q (w 0x3321a7c3f702f5 0x30c06780bf01be 0x1ac406580d90062 0x8942ce80c9050a) (w 0x53c18a86db0dfe 0x1b3437584eb0736 0x1b4c36c86df0dca 0x1b2c35c86bf0d8e)))))) (q (q (q (q (w 0x11241ab802d0dae 0x1f1c0048453089e 0x1b8c2e98053009a 0xd7a372c58909a6) (q (w 0x1024206830706ce 0xe7c19a800d0676 0x18242fd83470866 0x183c30886510c0a) (w 0x189c318861b0112 0x191c31a86370c82 0x199c32a86570c8a 0x1a74346867d0ce2))) (q (q (w 0xf2426986e50d52 0xd441e781010d06 0x114c227844906a6 0xbf43e386910012) (w 0x14432f804f009a 0x18cc32183550ba6 0x17fc30586190c4a 0xbe42e785db098a)) (q (w 0xcfc1d283348dcb 0xc0c18383430676 0x13c026836506ce 0xd1e21983470876) (w 0x1f6625684af0fb1 0xd1c1b08409001a 0x18242fd843b0866 0x183c30886510c0a)))) (q (q (q (w 0x189c318861b0112 0x191c31a86370c82 0xf3c32a86570c8a 0xd4c1a882f90792) (w 0x24229844f0892 0x18cc321804f009a 0x17fc30586190c4a 0xe2c1d483948c87)) (q (w 0xc0c1d0838d072e 0x89411f83ad0d62 0xe4386821b0756 0x1bfc389828501a2) (w 0x13ac37a814f0e02 0x1b6436f86cd0dd6 0x1a8436382370da6 0x1aa435786b90d7e))) (q (q (w 0x19c433e868d0d3a 0x197c37286430cce 0x14c0b2816f02e2 0x174c262869100a2) (w 0xf241e185db0f8e 0x1a0c36b86cb0d7a 0xbe42e783cf0202 0xd5c1aa835105fa)) (q (w 0x1be437786e30536 0x1bfa372c7110e0a 0x14c0a785d500d6 0x1b6436f86cd0dd6) (w 0x190e00183870da6 0x8c30185f90bdd 0x18a430d86230c1e 0x4a409346af8c4e))))) (q (q (q (q (w 0x58c0b487fd0602 0x19040aa846708de 0x6a40d681af0c62 0x76403280670346) (w 0x1afe25c85cf0ba2 0x1bac142814f0dfd 0x60c10d86df0072 0x1d5c0b2816b02de)) (q (w 0x8dc11f86bf0b96 0x1aac35d86a10d62 0x19f434686970d4a 0x18ec32586670ce2) (w 0x195433586590c92 0x186435786350c8a 0x17a426285ff0c16 0x17642e785db0bc2))) (q (q (w 0xe0c01785d10bae 0x190c3638003070a 0x1a6c347867f0cea 0x12e442d469b8d52) (w 0xe411f821a90b7 0x53c37f82850d62 0x1a8436f82370dd6 0x1a9435581830d76)) (q (w 0x19c433e868d0d2e 0x18e432486590cca 0x11f442d861b0c5a 0x5bc0b886230cbe) (w 0x134028816502d6 0x6f40ec88fb0046 0x17442e785db098a 0xc1c28383005e)))) (q (q (q (w 0x8dc36a81ec8d7f 0x1aec35086c50d62 0x1a5c35286ab0d6a 0x19f4375868d0dbe) (w 0x107437f8671029e 0x68c0d481ad035e 0x194033806900d6 0x1abc34d86bf0baa)) (q (w 0x13142ff860b0c32 0x173c2ed85e10bd2 0xe0c2e885d70bb2 0x1b1c0018387070a) (w 0x190c36386b90c86 0xd3e1a788d08c87 0x173c37285d10c86 0x1b8c0da81010d06))) (q (q (w 0x1c4438286f90dde 0x40c395871f0e32 0x173c1a74103879e 0xe220dac5d10c86) (w 0x1aa435c86c70db2 0x10ec34684330d3a 0x1814304867d0bf6 0x199c30786110ce2)) (q (w 0x191431386550c36 0x71431886370c76 0x86409c81430e82 0x13c0268225041e) (w 0x18940b7816500a6 0x19242ff860b0c32 0x19fc33a866b0cb2 0x1af4356869f0d1e)))))))))) (q (q (q (q (q (q (q (q (w 0x183a1c4c6d70d96 0x18d430286270c36 0x1904219864b0bf6 0x6e409781cd11e2) (q (w 0x53c37f82850f76 0x1b7c36686eb09d6 0xd4c01686d30db2 0x114c227844906ae) (w 0x1b6614d88010012 0x1bac25686df0ca5 0x4a40a7843307ce 0x49c37f85fb0876))) (q (q (w 0x84c14286050c12 0x186c166860f0c22 0x18d43208627039a 0x199c32a86450c8e) (w 0x1a74346867d0ce2 0x1b6436386b90d52 0x19ac32c83891002 0x19fc31286750c66)) (q (w 0x197c305868f0c32 0x5bc0b885ff0d3e 0x13c028805302ca 0x174c2628691009a) (w 0xbd435685db0f8e 0xd4c1a882fd05f2 0x113c224835706aa 0x1af414d800908a6)))) (q (q (q (w 0x1b8c0da86d70d96 0x1c4438286f90dde 0x1a0c0dac7250e32 0x40c07b80fb0e3a) (w 0x1d0c3a587390e5a 0xeee1e483bb079e 0x1a0c39f872d0369 0x3bc07987350e3a)) (q (w 0xf0c1e483bb01da 0xf9a1e7c749079e 0x4a421987d98fb2 0x182409385fb0876) (w 0x183c30882130c0a 0x189c0e6861b059a 0x191432386350c82 0x19f433886670caa))) (q (q (w 0x1ae4354869d0d1a 0x19ac32c86d90d8e 0x200431286750c66 0x1a3c1c486190cfe) (w 0x17fc34f865f0c16 0x14c0b2816f02e2 0x1a44026804f00a2 0x176c3e385d3098a)) (q (w 0xd4417e82f905ea 0x113c224835506a6 0x1ab414d800908a6 0x1b5e36b86cb0d7a) (w 0xbf417c82f50fb1 0x24229844f0892 0x1641a486168fb3 0x55c027804d0d06))))) (q (q (q (w 0xecc394405982ba 0x1cec39783b38e6a 0xe8c3a1874b0e72 0x1b0433680bb0dce) (q (w 0x1fc30b83210156 0x2b4070865100fa 0xb407980fb010e 0x174c029805106a6) (w 0x1cac1428283034e 0x34a05dc0e30102 0x162406d859500e6 0xe4405f807100de))) (q (q (w 0xc8c192858d0afe 0x9fc01683290726 0x17dc2f685e309aa 0x18ac30f86130c0e) (w 0x175c2ec85e10c72 0x192431d863102ba 0x1964325864106a2 0x1a2c33f86750cd6)) (q (w 0xd4c35c86a90d3a 0x1a6435286bb0d62 0x199c338867d0d0e 0x189c31a86450caa) (w 0x17ec302860f0c36 0x176c262804d0866 0xd54028865f05ea 0x1b1c17e87c70d22)))) (q (q (q (w 0x53c37586df0da6 0x16741ab82850dfe 0x113c00483df0992 0x4a43ec841308a6) (w 0x59414d8213024e 0xca60d382190ba6 0x42c2c480e9016d 0x36c2c680c500da)) (q (w 0x30403f866d01ba 0x163c2c28377017a 0xc0c1a1833f0682 0x35c063810f0652) (w 0xd401b80770172 0x17402f80610066 0x1a0c02c83cb0692 0xb404080c30176))) (q (q (w 0x178c31083d1009e 0x184c30385f70bda 0x178431c862b0c3e 0x18c40ae85d70bb2) (w 0x196c1a886490c76 0x19ac32c864b0c82 0x19fc33b83530cea 0x1ae4354869d0d16)) (q (w 0x1b1c35d86b10d92 0xf7c264859d0da6 0x104c229844f0012 0x1bac36f86d50d9a) (w 0x1c7c0a786ed00a6 0x1c1c388871901fa 0x1b3c36e86e90dee 0x1a6435286b50d8a)))))) (q (q (q (q (w 0x199c338867d0d0e 0x189c31a86450caa 0x17ec302860f0c36 0x49c09487d90866) (q (w 0x8640b2829b0426 0x176c262804d034e 0x14432f82f905ea 0x1f1c34883550ba6) (w 0x1bfc1e786f105fa 0x1cd207ec357050a 0x1ccc39f87290762 0xd7438e87250e5a))) (q (q (w 0x1f043e987e70fbe 0x1e043ca87a70f6a 0x1db4072877701c2 0x1d9436d87fb0066) (w 0x1d7c05a880f0106 0x1b04401807f01a6 0x25c05585950eb2 0x1bc30b87510642)) (q (w 0x2b43a2865100e2 0x3cc07d8101010e 0x16c03a80d500b2 0x1d2439e80fd0062) (w 0x1ef43f88053005a 0x1f34141827f0892 0x1e94217879102b2 0x178c3108157085a)))) (q (q (q (w 0x184c30385f70bda 0x178431c862b0c3e 0x18c40ae85d70bb2 0x196c1a886490c76) (w 0x19ac32c864b0c82 0x1a74345867f0cea 0xd4c36386b90d52 0x211441988291036)) (q (w 0x135442e886d10aa 0x5bc1e884130992 0x240b8844f0842 0xf7c41b828108a6) (w 0x1b8436f86d30d92 0x1c7c395814f0dd6 0x1bdc38387110e32 0x1b1436786dd0dd2))) (q (q (w 0x1a1c34c86a50d6a 0x195433386710cfa 0x186c31386350c8a 0x10cc2fd86050c1e) (w 0x84c09381290fb2 0x69c10c81650536 0xbd42ed84c5009a 0xd542e980510cbe)) (q (w 0x1bc417e87c70d22 0xd5c14286ff079e 0x3f430a860881fb 0x1f6421985fb0c0a) (w 0x13417a85db098a 0x84c0938129009e 0x69c10c81650536 0x192431c862b0c3e))))) (q (q (q (q (w 0x19fc33a866b0cb2 0x1ae4354869d0d16 0x1bac36f86d30d8e 0xd5c14286ff029e) (w 0x197c17e87c70d22 0x3f61aa85d300a2 0x1d2c39483b50e85 0x1cfc39d80e10e5e)) (q (w 0xe74019873501ca 0x1fc33c86db0106 0x1b0407980ab016a 0x1d2419383210d06) (w 0xc9e3958353005a 0x13c02680570c2d 0x1c4193806e8c2f 0x1a0c07d80870ca2))) (q (q (w 0x16c03a8617069a 0x19040ab8283005a 0x18841a983f30f36 0x178c02686050bf6) (w 0x185430185f70bda 0x178431c862b0c3e 0x49c0ae85d70bb2 0x8640b2829b0426)) (q (w 0x192431d8631034e 0x19ac32d83510cb2 0x1a2c340867f0cea 0x1aac35086a90d3a) (w 0x238c26986c70d72 0x114c22784490012 0x1b3437086d30d92 0x53c37586df0daa)))) (q (q (q (w 0x1c4438c871f00a6 0x1b7437486f70e0e 0x1a9435a86c50d9e 0x19c433e86870d32) (w 0x18d432286550cce 0x1824308861b0c4e 0x17fc02780fd0876 0xbe417a85db098a)) (q (w 0xd542e980510cbe 0x1bc417e87c70d22 0xd5c14286ff079e 0x1bc01b807a8dc3) (w 0x44430b80e700c2 0xb40558683069a 0x1cfc1d940ab86a2 0x1c74392872d0e66))) (q (q (w 0x1f4c3f387df06ba 0x1e4c3d387b50f82 0x1d943b687770f0a 0x1d64404875f0ff6) (w 0x1d144098751103a 0x3ec08080a301c2 0x2ac336837b0d06 0x194403e807f01d6)) (q (w 0x14c01687490e7a 0x1f3414187bd0fe2 0x103c3bf843702b2 0x19040ab84350f4a) (w 0x17ec31083530f36 0x17b42f1804d0c0a 0x187c30a86030bee 0x17642f086390c56))))))) (q (q (q (q (q (w 0x84c093815d0bae 0x1964324863b0c62 0x19d4335865b06a2 0x1a74345867f0cee) (q (w 0x1b4c36386b90d52 0x20a40a786eb0dbe 0x21b442b883f1066 0x22ac45088931106) (w 0x134445e88cb116e 0x217420c887104fe 0x112400488e3099a 0x69c1e88453089e))) (q (q (w 0x5940b8829b02de 0x1cac10c83f31092 0x1c1c38887190e3e 0x1b3c36e86e90dee) (w 0x1a6435286b50d8a 0x199c338867d0d0e 0x189c31a86450caa 0x10ec30486110c36)) (q (w 0x13142ff804f01fa 0x197c17c82f50bb6 0x1a441aa85d300a2 0xf3c37882fd0f8e) (w 0x2041ab82850dfe 0x1b86370803101c6 0x1d2c39a80ed0e85 0x1c9439687390e7e)))) (q (q (q (w 0xef41e283cb0e3a 0x1b8404380890d06 0x1bdc38387110e32 0x1b1436786dd0dd2) (w 0x1a1c34c86a50d6a 0x195433386710cfa 0x18d431d86450c62 0x1904308861b0c4e)) (q (w 0xfcc21d879b0c12 0x19ac32c864901fa 0x1a74345867f0cea 0x1b4c36386b90d52) (w 0x1bfc0a786eb0dbe 0xf3c3788749050a 0x1a441ab835306a2 0x17fc02782fd0f8e))) (q (q (w 0xbe417a85db098a 0xd542e980510cbe 0xb3410781b681fb 0x192c31a46e18072) (w 0x19ac30d86590c4e 0x19fc30286750c1e 0x1a74219868b0bf6 0x1ae427586a911e2)) (q (w 0x1b4c36a86c70d9a 0x24229844f0892 0x1a6435286b50d8a 0x199c338867d0d0e) (w 0x189431986470caa 0x2262ff860b0c32 0x1a0c1de83cb0e6d 0x3ee07b80fb01da))))) (q (q (q (q (w 0x1cfc38e872d0e49 0xf2c088873501de 0x1c7c3958749078a 0x1d0c1dc871c878b) (w 0x1cb43a587250773 0x1cac3a4873f0e76 0xedc39b471f8e3e 0x1c7e38f87350782)) (q (w 0xf1434180f30202 0x73432040fb81f6 0x83c10980890372 0xd4c0168121025e) (w 0x1b82044c2fd0d22 0x1f1c14d802d01fa 0x174c0b8816f02ca 0x1b5427586cc8373))) (q (q (w 0x1ad41ed86c5062a 0x10ec21986a50fb2 0x19f42fd86870d32 0x184433886050c12) (w 0x195430d86670c1e 0x18dc31d86450c4e 0x7144008631044a 0x114c227844906a2)) (q (w 0x13c026829b0012 0x1864312817100a6 0x176c26285ff0c16 0x19ac32c864905ea) (w 0x1a74345867f0cea 0x1b4c36386b90d52 0x197c17e87c70d22 0xf161aa85d300a2)))) (q (q (q (w 0x3f40dc81430f75 0x5c432f8089078a 0x144029816502de 0x1f1c2e984c5009a) (w 0xa6c1aa82f50bb6 0x1c1437d86eb0dbe 0x1bc407d87190e22 0x3bc3a140fd879e)) (q (w 0xf061e083b70e3a 0x1cd407b80ed0771 0x1ce439f874b0782 0x1cc439187270e5a) (w 0x3f23a4c7490e7a 0x1bf437786e30dae 0x1d2438d87150e12 0xce207ec3cf0de2))) (q (q (w 0x23ec1a78415083e 0x17a2269c4d30706 0x1a42f0841d0d5e 0x172c2ed806500ce) (w 0x17d42ff860b0c32 0xbec17b802f0bde 0x175c2ec85dd0bca 0x199c32a864485f7)) (q (w 0x11f4314865f0c6a 0x186c305885b0c32 0x188c262862d0bfe 0x8c02680510bb6) (w 0x1964324863905f6 0x12f425982f70cca 0xc3c22f44bf897e 0x108c258842b08ae)))))) (q (q (q (q (w 0x12ec22c442b87fe 0x216a215c42b095e 0x1754316804d0c36 0x23ee2e788fb0c46) (q (w 0x1a8411f823702a9 0x1adc12886a70d62 0x1b4436286cd0d6a 0x216e37486dd0d9e) (w 0x6bc37f87070dee 0x1ac0d181a9035a 0x116635186b30d86 0x1bfc10d82850071))) (q (q (w 0x8fc38384bb846e 0x1a9c35886f70d42 0x1b7435a86b70dd2 0x1b3436a86d10d8a) (w 0x5940b5816f02e2 0x1b0c01785d500a6 0x1bac36f86a30d66 0xc22c87050df6)) (q (w 0x1a4c1c18385070e 0x19f438c86870e22 0x12fc321867101f6 0x1bbc37185cf069e) (w 0x1c6c38a87090dfa 0x3f41e786f10e92 0x3c438f40fd8ba2 0x1c7e07e80ff01f2)))) (q (q (q (w 0x44438e872b0e41 0x3fc07c80f10796 0x1442e940ff81fa 0x1b8207cc3550cbe) (w 0x5bc04487bb0286 0x1314026805302ca 0xf142ed85d30b82 0x1c0c37f80f9050a)) (q (w 0x1b3c36e86e90de6 0x1a6435286b50d8a 0x1bac36f87c70d22 0x1c5c38787010dea) (w 0x1b5c14d868301fe 0x41401682fd06ae 0x1be437786e301fa 0x1c7c38c87110e0a))) (q (q (w 0x1c0c25d46cf8b9e 0x1ac437986a1047e 0x1ad435b86e90d4e 0x1b5436886c50dba) (w 0x5ac0b781710d9a 0x1acc361805302ca 0x1bd437586df0d46 0x1bcc42d46d18e02)) (q (w 0x6b40d786ff0e06 0x172c03581a30352 0x3fc38b870f0da2 0xe1c00186430d06) (w 0xd3c0178383070a 0x1b8c07e81050ba2 0x1c4438286f90dde 0x1b0c2e7871f0e32))))) (q (q (q (q (w 0x1b3c34986a30d66 0x1a4e17e84be8d9f 0x86c21981290fb1 0x1a8e10c85fb0876) (w 0x184437086050c12 0x186c0e280890c1e 0x189c31881cd0dbe 0x18d431b86410dd6)) (q (w 0x1c0432286470dea 0x189438786550c66 0x197c30c87170cce 0x5bc0b8860b01fe) (w 0x13c028805302ca 0x174c2ff8683009a 0xd5436b829b0f8e 0x1314016835106a6))) (q (q (w 0x1a4c2e885db069e 0x1b3c343867d0ce2 0x1be437786e30b9e 0x1c7c38c87110e0a) (w 0x1d6c3a980fd020a 0x1dbc3b3c7670ec2 0x1e0e3c187798ef2 0x181430482130d45)) (q (w 0x71430786110dc2 0x189c31881cd0c36 0x191c31a86370c82 0x197c33386550c8a) (w 0x5940b5816f02e2 0xb4026804f00a2 0x1f1c1aa835306a2 0x182c30c86250c66)))) (q (q (q (w 0xbd42ed84c50bfe 0x71431846258ba6 0x50c31381b70c76 0x184410d861b0432) (w 0x10ec4718609025e 0x113c2248351005a 0x17fc3e3800908a6 0x192417a85db098a)) (q (w 0x5bc0b58165009e 0x1f620e2c5d302e2 0x11fa319c3db07be 0x148c24285210ae2) (w 0x145c28d83030616 0x2414295854f0a2a 0x23a447a88fd1216 0x236445e88df119a))) (q (q (w 0x22e446288cb11a6 0x203c44f88031152 0x20a443c881b1116 0x2114428883310d2) (w 0x21b441888551082 0x223c40b887d104e 0x225c3fd88a31012 0x8ec11e87e710ba)) (q (w 0x200441b87df0472 0x4840df81c10386 0xb43e686e10fa6 0x5c40b581650f8e) (w 0x23c4273816f0fe2 0x22ac224844f08a6 0x153e00488af1176 0x123c28a85770911)))))))) (q (q (q (q (q (q (w 0x149c181830b0a2e 0x14ac2ae85210a46 0x23d447e890b120a 0x22f446f88cd11d2) (q (w 0x231446588d311b2 0x224444e88a91172 0x204c2aec86910f2 0x20a441d881d10a6) (w 0x20fc41388331062 0x21b44048857102e 0x22543f3887d0ff6 0x1f1442e88850fa2))) (q (q (w 0x1f7c1188233046a 0x72c10d88490f7a 0x50c0ce81c70392 0x22ec45588a10a9e) (w 0x53c37f8285115e 0x1edc36f87bf0dd6 0x21bc36687a90daa 0x102420584e509d6)) (q (w 0x1f64478878907da 0x113c22483570efe 0x1a9435a86c50012 0x19c433e86870d32) (w 0xbf43e386910c4a 0x5c40b5816500a6 0x114c2e9816f0fe2 0x1de43b381c50c66)))) (q (q (q (w 0x18d43258640891f 0x186c1668627039a 0x200410d860f0426 0xc542fd82250c0a) (w 0x11241a984130866 0x1f1c0048453089e 0x13417a85db098a 0x5c40b7816b02ca)) (q (w 0x7360e286330ba6 0xab40ca82e90551 0x9840188033032e 0x2394163825d04be) (w 0x231446988df11de 0x22a444b88b904da 0x21e4448889d1146 0x20c441d885310d2))) (q (q (w 0x1fec4048817104e 0x217444287d10fce 0x1f7c11882330f8a 0x71c10d88490f7a) (w 0x1f1c2248143033a 0x1fc40b8816b02ca 0x55c2cf845302de 0x2445788bb1156)) (q (w 0x66417182a8858f 0x95c01880330556 0x2394157825304aa 0x234c157c8df11de) (w 0x22a413888b9118a 0x222c448889f110a 0x2104428886910f2 0x202440b88271062))))) (q (q (q (q (w 0x217444b87fb1146 0x1f7c11c823b0fce 0x4840df8801106e 0xb1c3e686e10fa6) (w 0xa1445788bb1156 0x1efc375814f0dfe 0x1ea436a87b70dbe 0x13a4275886f0d9a)) (q (w 0x102420584e509ce 0x23c4247878907da 0x18cc0e6877f0fb2 0xb42cf8157038a) (w 0x24227844906ae 0x1a6435286b50d8a 0x1894338867d0d0e 0x14c17e87c70d22))) (q (q (w 0x1fc40b8816b02ca 0x1d9c22985d302de 0x20a440d40538ef2 0x1ffc422880d1066) (w 0x1f5c43687eb10aa 0x1ee444787c310fa 0x217444b87af1146 0x102c27387a50fbe)) (q (w 0x240441b84070812 0x8ec45586330fb2 0x21bc0df82250472 0x1b8426188bb038a) (w 0x2401688af0072 0x1fc40b8816b0f8e 0x1e24029845302de 0x1f342e981650efe)))) (q (q (q (w 0x24063bc8767089e 0x185e30b803b00c5 0x1a0c12e834d04ce 0x41c0848269059e) (w 0x2021a6c17102d6 0xa8403f82a305ae 0x1a0c46d80870146 0xd3448285970a5e)) (q (w 0x23a447a88fd1216 0x236446f88ed119a 0x22a444b822f11a6 0x227445188850fbe) (w 0x1ffc44788950fd6 0x21a4406881310fe 0x20a4429881b103a 0x20fc41888331076))) (q (q (w 0x21b440b8857104e 0x1a343fd88831012 0x1f942f186311126 0x17b431d88a10d3a) (w 0x189c45586a90fae 0x1ae43e285f70bf6 0x181430d8621116e 0x1b1c32087b70c06)) (q (w 0x1eac30a86111196 0x217445e86d30f36 0x212443887a50c12 0x133426784d10dbe) (w 0x10d421b84390876 0x3437583f30832 0x5640ae814f0fb2 0x49c1e886ff0252)))))) (q (q (q (q (w 0x9fc14082850f7a 0xb448081a10432 0x11241ab835306a2 0xbf43e386910012) (q (w 0x187c17c84c50bfe 0x19f432486390c56 0x13c02686250ce2 0x5bc3f8817102d6) (w 0x175c2ec85e108a6 0x1e5c02982f50bb6 0x174c0b2877f0f12 0xd4e3bc844f0f9a))) (q (q (w 0xd4c09082130dc1 0x5ac0b287c7005a 0xd4e2e9817102de 0x215c3f5883f0021) (w 0x21f43e4886d0faa 0x22143d788950f72 0x21243d287df10ba 0x102420584e51142)) (q (w 0x23c445583ed080e 0x8c411988bb0fb2 0x22bc0e2886f025e 0x71c09b87bd0f76) (w 0xd4c0a1819d034e 0x113c224877f0f12 0x1fc40b581650012 0x14c22985d302de)))) (q (q (q (w 0x1721a9c7790ece 0xae402c825311f2 0x594083810904d2 0xdd2134c11702e2) (w 0x14743368373062e 0x14d43418515012e 0x24141e385970a8e 0x239447e890b04d2)) (q (w 0x237c47488ef11ea 0x22cc11788c111aa 0x225c44e88851152 0x21fc22a888f112a) (w 0x1f7c33f88690cee 0x1fac345868d10a2 0x1ffc401869d1082 0x203440786a91062))) (q (q (w 0x205c40d86b9104e 0x228440488290d8e 0x1fec31888330da6 0x18ec42286df1156) (w 0x215437588b70fca 0x23143eb85e30c4e 0x1884304886d029e 0x23643e285ed0c36)) (q (w 0x183c30a84210dfe 0x217446687b70bee 0x1d341408283050a 0x18143de88370f9a) (w 0x135c26c87ab0c0e 0x57401c879909aa 0x4dc09c815902b6 0x1e942fd8115022e))))) (q (q (q (q (w 0x7343c8831510e2 0x10b421784310866 0xd4c1ef840f0826 0x1fc42ec85e100a6) (w 0x5ac0b781710bae 0x174c026804f02ca 0x184c31286710cfa 0x192431c862b0c3e)) (q (w 0xd5c1aa8351005a 0x24229844f0892 0x131417e87c70d22 0xbd63c182f50bb6) (w 0x1b7c35486d30695 0x53c34586eb0d3a 0xa1433a86ff0cfe 0x5bc32f87bb0cd6))) (q (q (w 0xd5408a85d300a2 0xbf43e3869106ae 0x89409582f50cb2 0x11242298413062a) (w 0x1eee1ef8009089e 0xd2e0b581710435 0x4ac3e387bb0ba6 0x114c2098315044a)) (q (w 0xf7c004844f0892 0xd462b585148f77 0xc1c24585190912 0x11c423984750606) (w 0x113c224849b0a6a 0x242c105800908a6 0x1e9447488f511fa 0x235445e87af11be)))) (q (q (q (w 0x1f2446088c70f72 0x225c3ea87df116a 0x227c3f287e7114e 0x22343fd88031132) (w 0x21dc404880b1026 0x209c43088171032 0x20ec41c88311096 0x2194412884d105e)) (q (w 0x2244402887b102a 0x22a43f0889d0fee 0x23143e288b90fa2 0x23343d488d90f6e) (w 0x71c0e481cb10de 0x1dec3f886e10f0e 0x2174442877302de 0xa6c2e98871115e))) (q (q (w 0x8cc11a876b0f7a 0x48410882130462 0x135c26c87bb022e 0x10c418a822509aa) (w 0x103c209842d085e 0xb409583d707be 0x24229844f0892 0x1ffa209c7670f8e)) (q (w 0x20a43f5881b101a 0x20fc3e488330faa 0x21b43d788570f72 0x2254163887d0f4a) (w 0x71c45087b70fbe 0x217444288ab0f52 0x21bc3f886e11092 0x139427384e91176))))))) (q (q (q (q (q (w 0xfb420384090816 0x23c4457878902de 0xa6c2e988e307ce 0x8c4119877f0f7a) (q (w 0x4bc10782110426 0xb408b811d0242 0x113c22482fd05f2 0x104c3e3800908a6) (w 0x86a163c7790ece 0x1f1c2e9831582ca 0x135609e81370286 0x94a3ddc2c70b82))) (q (q (w 0x7cc12b81f105ba 0x65c0cc80310066 0x6661388205032a 0x1f0c3dc87af0f4a) (w 0x204c3fd87e50fae 0x209c40b88191012 0x21ec44288811062 0x22a444f888b111a)) (q (w 0x21a443b88b910a2 0x210c43088cb112e 0x22f421a84370872 0x133c268863310ba) (w 0x11244788871099a 0x20e44258009115e 0x201440a8825105e 0x1efc3e987e10fee)))) (q (q (q (w 0xe443787a90f6e 0x1f343bf87890f8e 0x1d9c22987f1089e 0x9c415742578ef2) (w 0x1ebc46287a511a6 0x1f0c45487b91172 0x22443eb889f110a 0x1ffc43c87eb1116)) (q (w 0x206c428880d10d2 0x20cc41888291082 0x215440b8845104e 0x21f43fd886d1012) (w 0x1f7c42e888f0fce 0x101c204840b1146 0x13a43ec8837112e 0x106425784e509ce))) (q (q (w 0x1edc3df87d304ae 0x8e411d88ab0f52 0x22ec43781bf0386 0x22bc01c86e10986) (w 0x1bac0a786ff050a 0x1ae436386d30dbe 0x19fc345869d0d52 0x1fc433587890cea)) (q (w 0x5bc0b8865f0efe 0xa6c2e9805102ca 0xb416387bb0f9a 0x114c227835706aa) (w 0xbf43e386910012 0x1d9c20982f50cb2 0x102c2a742c78ef2 0x106425787d90812))))) (q (q (q (q (w 0x1bfc14282c70826 0x1b4c36f86eb029e 0x1a7435486b90d8e 0x19ac33a867f0d16) (w 0x19641aa80510cbe 0xbf43e3869105ea 0x15ac23f441986ae 0xc1c29184830a42)) (q (w 0x11c423984750606 0x24143ef852f093e 0x1fec401890b0fce 0x23d4404880b11fa) (w 0x233441388e9102e 0x234c46c883111be 0x22d443d88c71102 0x226c44f88a71116))) (q (q (w 0x22e442888871152 0x232c44b886910ee 0x22f421c884310c2 0x1334268863310ba) (w 0x1064478887107b6 0x209441788391096 0x1f843fb8805102a 0x1ea43db87bf0fa6)) (q (w 0x89411c823b047a 0x21bc0df81c10386 0x22bc01c86e10986 0x1bac0a786ff050a) (w 0x1ae436386d30dbe 0x19fc345869d0d52 0x1fc433587890cea 0x5bc0b8865f0efe)))) (q (q (q (w 0xa6c2e9805102ca 0x11241ab8355005a 0x1f1c348800908a6 0x104c17a865905fa) (w 0x1d9c22787cd058e 0x15cc29042f58ef2 0xbd42e084d48ae7 0x20ec2ae885285eb)) (q (w 0x209c40e88311026 0x202441988171052 0x1f9c42b87fb107e 0x1f1443e87d110da) (w 0x22843db87df112a 0x1ea40e381c90396 0x212442e88851156 0x22ec43787f10dc2))) (q (q (w 0xfb4204840b09ca 0x23c4457878902de 0xa6c2e988e307ce 0x8cc11a877f0f7a) (w 0x83c10882130462 0x45c08e8121025e 0xb420982c705ea 0x113c22482fd05f2)) (q (w 0x1d9c3e3800908a6 0x15b428a47c78ef2 0x13242cd83008adb 0x104420783df07ae) (w 0x1e92264c7c7082a 0x1e5c43787ab031a 0x1dac3b9877b0f0e 0x1ea421683d70256)))))) (q (q (q (q (w 0x1eac3cc40098ece 0x4d40ab87910f4a 0x1e0c216840f0012 0x1f143f387d08013) (q (w 0x4540ac87bd0fbe 0x4d600487b707ba 0x1fc43ef87f70fc5 0x1f3c208819f037e) (w 0x67e00487b70f7e 0x201c3f881db1005 0x1f443f087f30fee 0x20140cf87bd0f8a))) (q (q (w 0x1edc217841107ba 0x21dc43844538012 0x213c41b885f0422 0x218c41c8853107a) (w 0x217c426483990ea 0x20dc438883d10ee 0x20e4424820f042e 0x22e446c88c49073)) (q (w 0x86411e88af119a 0x67c405880290ef 0x4d4093885f8382 0x5b43f8884d8ff6) (w 0x205c438880902d2 0x20c4431882710f6 0x20dc41e884110a6 0x10bc20883df0256)))) (q (q (q (w 0x2054412882f0366 0x219c42b846908a6 0x213e1fb884910f2 0x204c0ee818f0599) (w 0x20c44138819089f 0x21ec43188531076 0x213c090821110e2 0x22ec45588a31122)) (q (w 0x11ac0d9812b115e 0x10541fc88e7005e 0x22a443b884907ba 0x20bc41c888d113e) (w 0x11a42298815104a 0x13241fb846d07be 0x228c44844498f8e 0x218c45b887b1156))) (q (q (w 0x20f446c8853118a 0xa0441b8871119a 0x21242248213043a 0x11b444f88a910ee) (w 0x20944178839111a 0xfdc2348453102a 0x210240ac3df0992 0x20c4412c86710ae)) (q (w 0x205c44a882710fe 0x1fec45588091142 0x49c4628135116e 0x1fc441b88cd11b2) (w 0x6840d582130502 0x11a40d984110256 0x21240c883df08da 0x1a417c3f70476))))) (q (q (q (q (w 0xb3442981dd1076 0x213c43d812110c6 0xbc23581b30256 0x10541fc83df11ce) (w 0x2124234845307ba 0x1e3e3887107ee 0x74412f82d703a5 0xa5c136820d04ba)) (q (w 0x8ec23481b30596 0x1372165c191049a 0x14fc270853d0ade 0x145c28c8303060e) (w 0x241429985470a2a 0x1ee43d787a50596 0x1f7c43487c910ba 0x1f943f388530faa))) (q (q (w 0x202c41887f51076 0x206440e886f104e 0x200c40988e50f0e 0x7740ef877b0fa2) (w 0x22f43b987c503b6 0x8d43b587bd059a 0x4ac08b81210462 0x10bc216841107ae)) (q (w 0x11ac0d980090f6e 0xfe41ef88e7005e 0x11a422983dd082a 0x20cc4148191049a) (w 0x21244338857107e 0x1d9c26483f70476 0x20b416642cb8f8e 0x209c40c881303ba)))) (q (q (q (w 0xb2c41b88411062 0x23bc47a88fd1216 0x236446f88cd11d2 0x22e446288cb11a6) (w 0x1c448889d1152 0x225443f886710ae 0x22bc45d88ab1142 0x6444248871105e)) (q (w 0x4ac44b823b049a 0xbc236846b0366 0xfe41ef83f711ce 0x11a422983dd082a) (w 0x20563e388150992 0x4540d1834b0b95 0xfdc473802f0256 0xf7420a83f907be))) (q (q (w 0x6bc2ea482f8f8e 0x228444a42cb82aa 0x20b643388ab10fe 0x210443f886710ad) (w 0x209c4508831112a 0x202445b88171156 0x4d446c87fb118a 0xb2c140834b119a)) (q (w 0x11a40d9812b02aa 0xfe4473802f08da 0x20dc1fb8849082a 0x1fc41ee882f07be) (w 0x215a136c7c70822 0x22bc42388bb105a 0x9b40d581db03ba 0x1f143e887e10fe6))))))))) (q (q (q (q (q (q (q (w 0xf74438882f0f7a 0x243db8411081e 0x9b626483f71092 0x10bc09588091099) (q (w 0x10443f884690366 0x14542bc84f6909b 0xc0c183851709f6 0x151c29e853f0a82) (w 0x103c1ef83dd0aae 0x16bc26483f70822 0x1ebc3d281a50a8f 0x21bc3e887c30f72))) (q (q (w 0x1dec3fd87870fce 0x200c45e8773101e 0x7040e1876b0fbe 0xf5c0958115037e) (w 0x11a40d9842f085a 0x1fc4264846d08d6 0xdb20d2c7670822 0x12941b584a70ad2)) (q (w 0x1a0c411837906fa 0xdae08481fd06fb 0x10b420a8411021a 0x1f1c2358469085e) (w 0xc0c25384a286db 0x13dc0ff84f91046 0x165c2ab85030d06 0x19ac32f836d120a)))) (q (q (q (w 0x1a2c346867f0cea 0x1b1435a86a50d2e 0x192c36f86590daa 0x1abc0a786350dd6) (w 0x17a432086ff1006 0x19c034806b101e 0x172c42e87fb0bc2 0x49c0ad81350bb6)) (q (w 0x210442b886d034a 0x209c41588131062 0x242c4268817103a 0x239441488fd1036) (w 0x23a4477883311ea 0x216446f8619108a 0x17fc43588d30c16 0x17d443e88c51196))) (q (q (w 0x22a42f288951172 0x227441a85dd1142 0x22ec44885d91156 0x22bc42786cd0bae) (w 0x93c12887f10bde 0x5a40b68171043a 0x103c095883704da 0x6cc217842d0822)) (q (w 0xbc237846b08d2 0x19c433e8003070e 0xfe41ef88e7097e 0x20542d783dd082a) (w 0x1f1c26483f71092 0x78c05781ce88df 0xd410481e903ae 0x9e413d86830066))))) (q (q (q (q (w 0x229434b82750d1a 0x227435c88ad0d56 0x1b4c44885030d8e 0x1b7c3ef887b10ba) (w 0x1bac3f3886310d2 0x20ec0a787fb10a6 0x207441886ff1012 0x172c409882700d6)) (q (w 0x5ac0c6818f11fe 0x4ac0ed87f1059a 0x16bc21784150822 0x8c41098211022e) (w 0x1ef43e287d10466 0x243db83dd0242 0x215c41f88331052 0x228444a887f10ce))) (q (q (w 0x16be3e385971156 0x237c2a388ef11c9 0x231446588d3117a 0x224444e88a91172) (w 0x13240b381df000e 0x22bc11a8211102a 0x204a0efc46f0426 0x1fdc0c7880b103a)) (q (w 0x200c0ef87f1059a 0x10bc208812b0b5e 0xbc23584690366 0x12fc338867d0006) (w 0x205420a83df11ce 0xfe426982370d42 0x1f143e887e1081e 0x1edc1ee81210f7a)))) (q (q (q (w 0x20fc41988290012 0x225443f886710ae 0x22bc45d88ab1142 0x11bc10888710426) (w 0x1f1c26483f71092 0x209c41d8830902b 0x77e47f85af90a6 0x21ec003886302ce)) (q (w 0x1e43883f71092 0x19e401880a9014d 0x744411837903a6 0x42414b82070d06) (w 0x3d623481b301ea 0x23f448588151209 0x234c46f88e911ea 0x227445488b9118a))) (q (q (w 0x1ef43e280071122 0x243db83dd0242 0x84c45784c90422 0x1a0407a481588de) (w 0x1aac34b868b0d1a 0x1f7c36986c70d72 0x1fec37587e70dbe 0x207437f8809029e)) (q (w 0x20ac033806900d6 0x64c47f85cb1026 0x1fc4166816b031e 0x6cc208812b03b6) (w 0xc017846b08d2 0x239c25f86710cfa 0x10541fc83df07ee 0x1f441098211022e)))))) (q (q (q (q (w 0xf7409087bd0f8a 0x1f1c41480090f6e 0x1e9410688f683b7 0xa5c43787b90f5e) (q (w 0x1f543ef81670f92 0x1fdc3f287e70fe2 0x10b4208812b0fea 0x1e1c23684690366) (w 0xf5c3b587730ef6 0x1ef43e287d10fc2 0x1d9c00487b707ba 0x202c40e844e87af))) (q (q (w 0x20540ed880307ae 0x22e446288d9119a 0x1c448889d1152 0x215c41f88331052) (w 0x228444a887f10ce 0x1a843e288bb1156 0x8dc3de8871115e 0x45c09082110426)) (q (w 0x10bc095884908de 0x11ac0d980090f6e 0xbc20784d308da 0xfe41ef83f711ce) (w 0x1f1c1ee84150992 0x207e3a0881e91cf 0x206440981dd10be 0x21044188827102e)))) (q (q (q (w 0x224443d886310a2 0x20dc43888a9113a 0x86409c813f10ee 0x114c473820f042e) (w 0x6cc234846b08da 0x10bc1ef812b0992 0xf7c2e781d887bf 0x205a1efc7c7082a)) (q (w 0x2c40445c78b8e 0x2e43387fb10ae 0x22443e888790fce 0x1ef43ef88350f8a) (w 0x8740ce81c70396 0x5b43f8824f049a 0x85c4248211106e 0x20c443c8824906b))) (q (q (w 0x205c44e88271122 0x1fec45988091152 0x1f7c45e87e7118e 0x1f4c09381bf0386) (w 0x1edc3df88350f9a 0x1e7446f87a911a6 0x1e44094840911de 0x20dc1ff884911ca)) (q (w 0x143c00783cd0fe2 0x113422884b1096e 0x8440b68169088e 0x1dfc3c4824f042e) (w 0x12c63bc83df02c6 0x215c448887910cd 0x20c44548841113a 0x205c46288271172))))) (q (q (q (q (w 0x1fd446f880b11a6 0x200c47287e711de 0x70423b847b0fa6 0x49c47888370f9a) (w 0xf7c09483db07d6 0x85c108816902c6 0x87425888af049e 0x240c22581b08a1f)) (q (w 0x15f62be84f6801f 0x143c00785d10b7d 0x85c42485cf0962 0x1e743d487b70f7e) (w 0x1dfc3c481690f22 0x1de43e383df02c6 0x6fc0ac81268a1f 0x85c108816902c6))) (q (q (w 0xf8422287dc879b 0xc042a981b0906b 0x143c3ef84690812 0x173c25883df106a) (w 0x1fea287c7c7079a 0x1f4c40b87e71012 0x1edc41887bf104e 0x1e9442b87ab1082)) (q (w 0x1f7c43c815710ce 0x4b42308891024e 0x225c47188371146 0x10e43e687f1037a) (w 0xfc420b841b086a 0x5b40b488490a1e 0x1e5c12682170422 0xf7c0b1877f0f12)))) (q (q (q (w 0x12c445788bb1156 0x1f1c1e685cf043a 0x17441a7450f8ef2 0x1f1c2e7850f0972) (w 0x202441388168a1f 0x1f9c42087fb1062 0x1f0c43187d110a2 0x1eb444687b910ea)) (q (w 0x1f7c45487a1113e 0x1dec23088b90f1a 0x1dcc3f88179118a 0x1dac3c8841f11b2) (w 0x5ec41b8897119a 0x135c26c83ed07e6 0x5b40b4859b095a 0x58c3bf824d0422))) (q (q (w 0x87425888af07be 0x4dc0e581c70366 0x12b63b387c70a1e 0x21e440c88670b91) (w 0x204c3fb8891100a 0x225c21b87e31146 0x20d441b87f10fbe 0xf8422284610e16)) (q (w 0x22ac126821102da 0x87425888af1176 0x1efc3e781c9038e 0x4dc43787a90f6e) (w 0x1dfc3c481690a1e 0x12b4424816307be 0x17263bc8767042e 0x231444e88b91151))))))) (q (q (q (q (q (w 0x237c43c88d31122 0x239428988ef10ce 0x11e423d83ff1026 0x84441b88f1082e) (q (w 0x87425888af049e 0x1f4425681c90366 0x6742e487bd0f8a 0x4dc43787a90f6e) (w 0x1dfc3c481690a1e 0x1de43b3816307be 0x90417781e491e3 0xcc01a824503d6))) (q (q (w 0xadc143828b051a 0x15f423842998532 0x15a4185847309fa 0x14bc29085230a4e) (w 0x242c14c89050ab6 0x233447588f511fa 0x233c46a88bd11ba 0x1f7c45a88c1118e)) (q (w 0x227c3f588a7112e 0x22343fc88031132 0x21d442e88091016 0x20a44318869103a) (w 0x20fc41d883310a6 0x219c41388571062 0x224440288791032 0x22a43f2889d0fea)))) (q (q (q (w 0x234c3e4822f0faa 0x23bc3d688df0f72 0x1e4440988e50f42 0x105c23b847908f6) (w 0x934108816d02d2 0x87425888af049e 0x72c0e481c70366 0x1ef410b84ad1092)) (q (w 0x1344266819d0b92 0x1dac3b9877b0f1a 0x143c09b88f107b6 0x1d9c1ef81630efe) (w 0x10ac17983fc8f1b 0x106c1a743fd8f8e 0x10041fe82f387ea 0x1e3422b845b060e))) (q (q (w 0x172447883db0966 0x12c428781b3095a 0xd3a258c7c707be 0x1f1c1fa841b0ffa) (w 0x16fc0ec89028ffb 0xff2287c7c70ffa 0x100428783ef07f2 0x1ff42118427060e)) (q (w 0x109e1ef85d10847 0x6bc10983150ba9 0xfd41a7802f02ea 0x16ba18ac7c70836) (w 0x201443d881910c6 0x1f8c44e87f71122 0x1efc45c87cf1152 0x1ea445e87b71196))))) (q (q (q (q (w 0x5943a3886f046a 0x22bc2ea87df1026 0x6a40e381c91092 0x1d1e3b38143034e) (w 0x16be166811d0985 0xfd41a7802f062a 0xc563e381750836 0x1fdc44085c71015)) (q (w 0x1f4c43187e110a2 0x1edc44887bf10f6 0x200c45587ab1146 0x6140c388bb0f4a) (w 0x8ec40f88af112e 0xc5410782190472 0x1e1c3cb87470f9a 0x5d43b587730ef6))) (q (q (w 0xfd41a78437086a 0x1d1e3e387670836 0x22543f3887f0015 0x22ac3df88a10fa6) (w 0x232c3d588b70f6e 0x9fc3c488bd0f2e 0x1f3442487a50fbe 0x56401c877f106e)) (q (w 0x45c09b813902ae 0x5d43f887470226 0xfd41a7802f086a 0x1d1e3e387790836) (w 0x1f1c1a7802f0b95 0x106c3a3816f035a 0x1194385883507ea 0x110c223846108c6)))) (q (q (q (w 0x109c09683d907c2 0x109e258887107be 0x166c1fb85d102f5 0xb2a213c7c7084e) (w 0xf6608d811d02ca 0xd2c10d82150595 0xf863e383d9005e 0x21fc3e2886903bd)) (q (w 0x22843d588950f6e 0x22ec0c688ab0f4a 0x1ef445782cd10ba 0xf8409082130462) (w 0xf643bf87890f2e 0x20120efc779005e 0x1f9c41387f51032 0x1f1441d87d11062))) (q (q (w 0x1ea443487b710a6 0x217444a886f10fe 0x1dfc11888a10f12 0x22ec0b2834b1156) (w 0x22bc2e587df1026 0x71c0e4813d0f7a 0x77c0ce81a70352 0xd3c017817b1092)) (q (w 0x1f1c3bc87670b9e 0x6fc0e0881083bf 0x111420b8177103e 0x50c09f8219041e) (w 0x202c439470b8ece 0x1ef43d288030f56 0x1c2c08d8185030e 0x21044188827102e)))))) (q (q (q (q (w 0x225443f886910a2 0x22ec3cc88ab1142 0x22bc42e87910f9a 0x8e409f8143106e) (q (w 0x102c0ef820f0432 0xc0409484070812 0x11e42e7834f037a 0x1114225845108ee) (w 0x1e0c0bb8417083e 0x12c443884270f8e 0x15cc27643df87be 0xc0c18584ef0a4e))) (q (q (w 0x140427b84f909fa 0x50c40f45738ab6 0x12c610b8219027e 0x13c4290856b09d9) (w 0x138418183070a46 0x14b428384dd09be 0x82c278c3df110a 0x23a447a88fd1216)) (q (w 0x234c46c88df119a 0x22d43d788c70f4a 0x1f0c45388970f72 0x222c3e88899113e) (w 0x200c43d885d0fce 0x202c43188690ff6 0x20ec40e88531012 0x209c41988311052)))) (q (q (q (w 0x201442b8819107e 0x1f8c43f87f710ce 0x1efc44e87cf111e 0x1ea445c87b71152) (w 0x1e2445e886f1196 0x21c41188233046a 0x5940b8834b0efe 0x22bc2e587df1026)) (q (w 0x7240e581371092 0x50c0d381a9038e 0x10d420783f102ea 0x1fc41f48439086e) (w 0x4b43e585bf082e 0x1ff4232846308c2 0x106c1a7802f07e6 0x1f1c3bc87670b9e))) (q (q (w 0x84410982cc826f 0x7ea3e7c11d041e 0x7c441183810c2e 0x42416781fd0d06) (w 0xb0c0f44107820e 0x7fc15081e3054a 0x14b434188db012e 0x242c08389050b2e)) (q (w 0x233447488f511fa 0x234c46c88df11da 0x228c4548897045e 0x21fc42e888f113a) (w 0x210442b886710da 0x209c41588131062 0x205c40e88030c42 0x2024407862f0c62))))) (q (q (q (q (w 0x19343fd863d0c7e 0x19a43e9865d0fce 0x19fc3db86750f7e 0x1f7c345868d0f56) (w 0x57434b87970f4a 0x60c3c4815702b2 0x1dfc2ea83d1024e 0xa0425f86710cfa)) (q (w 0x6bc311861b0c5a 0x1bfc0a786eb0dbe 0x20a440d8003050a 0x21ac42c88451066) (w 0x22ac45088931106 0x9fc45e88cb116e 0x1de401787cf02aa 0x6bc3a783d90f8e))) (q (q (w 0x10d4207884902aa 0x105c3f88439086e 0x119423184610f96 0x20dc1f887cd08ce) (w 0x4b41a7802f0f9e 0x106c2df81750ffa 0x1d3e3e383f30b9e 0x2414084820106f9)) (q (w 0x23a447a88fd1216 0x8bc27888d311be 0x222c44f88a910ee 0x218c434887b10ba) (w 0x210433588510cbe 0x204c33f88310cea 0x1a2c34688271056 0x202c34b8817103a)))) (q (q (q (w 0x1aec3fb87df0d4a 0x1f4c36387e10fce 0x196436f87bf0da6 0x192437587fb0f6e) (w 0x18ec0a7880f0f56 0x1bfc40d87970d5e 0x20a43c386190c62 0x182c032806900d6)) (q (w 0x1e9440188330ef6 0x1dcc2f485ff0baa 0x6140c381891112 0x1dac2f084c502ca) (w 0x207c42188970d62 0x8f411f81390bb6 0x1d3c10c82390476 0x103c2eb85d910e2))) (q (q (w 0xfa421c8437086a 0xc7c3e584170fe2 0x119c232846308c2 0x12fc338867d0006) (w 0x1f3c41b83f10f9a 0x4b41a7802f026e 0x106c2df81750ffa 0x1d9c3e383f30b9e)) (q (w 0x1f1c1b58904863f 0x7bc3f7827686d7 0x22940ff80a504ea 0x4342cb85070d06) (w 0x23d447e890b06d6 0x234c30488df11d2 0x22b430f822f0c2a 0x18fc44f862b1152)))))))) (q (q (q (q (q (q (w 0x21e442e864d1116 0x219c436865d0cbe 0x19d442b86690cd6 0x204c33f88411006) (q (w 0x1a2c3468831101e 0x209c415881b103a 0x1a9440b88290d2e 0x211435a88091066) (w 0x216436287fb0cb2 0x21ac36a87e70c92 0x21f436f87d30c76 0x1bac3df86af0c06))) (q (q (w 0x1edc30c85f9111e 0x182c2f488a3029e 0x22ac31886ff0f56 0x1ac3cb85ff0bc2) (w 0x22ec3d2806500d2 0x17543c485f50bb6 0x1b343ef815702b6 0x21244578885112e)) (q (w 0xf34093877f0bde 0x874125824d04a2 0xc7c0b18171042e 0x4dc3e687cf106e) (w 0xc25f86710cfa 0x1194233802f070e 0xd3c096846108c6 0x1ff43f885bf0f96)))) (q (q (q (w 0x10d421b84390876 0xfcc20784170836 0x173c1ef817507e2 0x175c2ec85dd0bca) (w 0x108a2eec7790f8e 0xc0421884430896 0x92c09484b9110a 0xb3409381d9069e)) (q (w 0x6bc2e887ed0f9e 0x173c1ef8023004e 0x61c0c781c90bba 0x219a011c7c70382) (w 0x233442b88d90002 0x9fc14085151092 0x21c437085190432 0x2214254824b060e))) (q (q (w 0x10b4218846d0946 0xf7c3ee845d07ba 0x61c0c781c90bba 0x15dc01185a50382) (w 0x20c441188410af6 0x202440b88271056 0x240c3f881350ff6 0x4a418084430896)) (q (w 0x12e40ec85970bba 0xd3c01787cf106e 0x6f40c781c10392 0x15ee3e385cf0ba2) (w 0x1f3c0db8219024d 0x6de0c781c9005e 0x1a0c41981ff0af5 0x21ac42c868d108a))))) (q (q (q (q (w 0x228434b88931106 0x1b7c45584690306 0x53c46286eb116e 0xa1446686ff11b2) (w 0x11b443886e10502 0x1754180884902e2 0x19f40db81290272 0x12fc3e78671106e)) (q (w 0xd3c01780030972 0x8c2e881bd03b2 0x17742e781870382 0x1f1c0c781c90b2e) (w 0x22ac45088928047 0x231443588b71106 0x233442288d910b2 0x1b8441482811066))) (q (q (w 0x92c40d887102fa 0x200c44287fb101e 0x1fc42178431026a 0x110c225846d1206) (w 0x45c09488370602 0x6f42ee83df022a 0x12e4424802f03b2 0x45e3e385cf069e)) (q (w 0x5f60c781c9024d 0x2394218847b1205 0x21c4125824f110a 0x234c46f888311de) (w 0x227445488b9118a 0x4b41ef887d111e 0x22ec45588a11126 0x1f3a43ec1a1115e)))) (q (q (q (w 0x1b860c781c90242 0x4a408b84690601 0x1f1c2e781d90bba 0x11a420481b0822f) (w 0x63c0e484c28813 0x15b427b44c38dc2 0xc0c18584f90a36 0x140427684ef09e6)) (q (w 0x22a42a6889f112e 0x231446388b9117a 0x239447788df11a6 0x222c44c88a7116a) (w 0x210442b886710f2 0x202c40b88271062 0x1efc3e987e70fea 0x200c43787a90f6e))) (q (q (w 0x1dfc23b847b0f12 0x221426487cd08ba 0x13be3bc876707be 0x13bc218844b1205) (w 0x92c126824f110a 0x70c45787df0986 0x5f409681a1037e 0x7241ef8849022e)) (q (w 0xbc3708837031e 0x7641a784b90812 0x1f1c2ee85cf037a 0x14641a884f682fb) (w 0x1384181830709f2 0x140c29984dd09be 0x227c4638897117a 0x2174453888b116a)))))) (q (q (q (q (w 0x218c43488bf10f6 0x21fc418884110a2 0x227440b888f104e 0x236445488031016) (q (w 0x233443b842f033e 0x112c23683eb0fba 0x8f411d82390812 0x864457821710e2) (w 0x13da43dc1c3025a 0x145c27e85150aea 0x148c29383030616 0x232c45e852b0a42))) (q (q (w 0x225c43b88b90ab6 0x223c44e88a31152 0x21ec22e881110fe 0x4b40df81c31156) (w 0x21c4457881f1176 0x86411d823d0272 0x7242ee817d042e 0x20dc25c81d9031e)) (q (w 0x6f41a7802f0dc2 0x5f63e387670b9e 0x22a444b857310ed 0x21fc447889d1146) (w 0x217445d88691156 0x8e411d823d115e 0x112c1ef88850432 0x20d4007840b0fba)))) (q (q (q (w 0x14842b784ec8ae7 0xc0c185852309e6 0x14ac28a85170a36 0x230446a88cd0a57) (w 0x22a411788b30a9a 0x223c46f889d11a6 0x219c472887f11de 0x215c13f82810506)) (q (w 0x21442b9884902aa 0x205c41388311082 0x1f5c3f287f51016 0x1e943d587b70f8a) (w 0x1ef420387cd1006 0x2214225847708f6 0x1f7441a800f10e2 0x4ac0b181850312))) (q (q (w 0x1b8441b817d0236 0x7641a7802f0972 0x7242e783df037a 0x17740c787910f32) (w 0x8c2e887830f8e 0x63e43588588047 0x228443588931105 0x22dc42288ab10b2)) (q (w 0x234c41488c51066 0x23bc40588df103a 0xa0c3f288e50fea 0x16be3e685af0fae) (w 0x16bc0d4c1a90b95 0x210442885731092 0x201c40c88271062 0x1f143e887e10fe6))))) (q (q (q (q (w 0x200c3cc87ab0f6e 0x20dc3c888710f4a 0x5940c281870312 0xbc08e815f02c6) (w 0x1f7423d84770896 0x6f400784070252 0x7642ee88350f7a 0x173c2e8834f0972)) (q (w 0x14aa3f0c7830f8e 0x236445e88cd0a9a 0x22a445c88c51196 0x21a443f888f113a) (w 0x209c418883b10a6 0x1f9c3fa88051032 0x22143db87c50fa2 0x8cc11a87a910ba))) (q (q (w 0x22bc3ef886f0462 0x71c0e5813d0436 0x1dfc3c483df034e 0x1de43b388711092) (w 0x129c2b484f8834f 0x208c2b884a309ee 0x225c3ef85010412 0x200c34188a30fd6)) (q (w 0x202c346888f0ff2 0x207434b887f1012 0x20a441586ab10d2 0x20ec41986b910a6) (w 0x20c43fa883f0d8e 0x209c3f288570da6 0x23fc3eb886d0dbe 0x53c3e288830dd6)))) (q (q (q (w 0x228437f87b71126 0x1e94455806b0f56 0x6340c888bb0b96 0x217444286a102d6) (w 0x8cc11b87cf115e 0x165c1ef82130462 0x19c433e80030706 0x1e5c2038477097e)) (q (w 0x21c4424877f0f12 0x1ef43f081a70f9a 0x20d400781290816 0x1f74225802f0812) (w 0x12e42ee81bd03b2 0x8c40985d1069e 0xf843bc87c70b9e 0x112c204802f034e))) (q (q (w 0x3c20581290fba 0x177441a87bd037a 0x17441a784b903b2 0x8c40987e10b9e) (w 0x6a409341a78f8e 0x5a40b88211024f 0x3c094802f034e 0x7642ee8835037a)) (q (w 0x173c2e8834f0972 0x1f1c01188130fc2 0x69c10784b0834f 0x6f400781290fc2) (w 0x12e40ec85dd106a 0x8c40985d1069e 0x21723f0c7c70b9e 0x216443688490472))))))) (q (q (q (q (q (w 0x20a4419884510aa 0x1f9c3fa880b103a 0x1ea43db87bf0fa6 0x1e4443587890f3a) (q (w 0x20dc3e687df1006 0x70410a887d0efe 0x46c090819d037e 0x112c23b840b0fc2) (w 0x10243ee8835001e 0x6f40ec834f0972 0x173c01188130ba2 0x3e3e387790bba))) (q (q (w 0x13240e0887b105d 0x10c44428233106e 0x63c422487b87be 0x20a444988331106) (w 0x2024455881d1142 0x4d446287fb116e 0xb2c466834b11b2 0xbc42481550502)) (q (w 0x10443f8812b0972 0x4e409f881e8823 0x21c443d84110432 0x11b4119824b106e) (w 0x10c426488850366 0x12e4204800f0256 0x17440de81d9069e 0x173c1ef80231026)))) (q (q (q (w 0x1322011c7c70bba 0x12e63e3841503b2 0x1f1c2e785d103b1 0x6f40bd845c801f) (w 0x11ac23c800f0ba2 0x1f1c2ee85cf0046 0x1f7c48588e08047 0x1fe447a87eb11fa)) (q (w 0x206c46e880f11d6 0x20cc4608829119e 0x217445488451166 0x21ac436889d10b2) (w 0x224c43f8883111e 0x22ac42b88a110ce 0x231441888b71082 0x237c40b88d3104e))) (q (q (w 0x23943fa88ef1016 0x1f5c14188130fca 0x6a43e681550b5e 0x1e643d587b70f8a) (w 0x61c3c887a51006 0xbc0af8165030a 0x20dc0bd8849069e 0x1e0c3e385cf037a)) (q (w 0xf8409e821a82bf 0x8c2ee887102be 0x1f1c2e7834f005e 0x5a40b8812682bf) (w 0xd3c017815f02c6 0x234a0afc7c70b9e 0x22a445c88c50f66 0x21a443f888f113a))))) (q (q (q (q (w 0x209c418883b10a6 0x201440588191006 0x1ebc3f387a50fea 0x1f243e287b90fa2) (w 0x1fac3d487d50f6e 0x71c09e87df10de 0x20a440e88090ff2 0x21b442b883f1066)) (q (w 0x22ac45088931106 0xd6a0e3c7671176 0x12941ac84a70ad2 0x1a0c411837906fe) (w 0x241408482070d07 0x23a447a88fd1216 0x192c469864111be 0x19ac45c8659118a))) (q (q (w 0x19fc44e86751152 0x21fc345868d111e 0x200c35588690d2e 0x20ec40586b910a6) (w 0x20c43fa87df0d8e 0x20ac3f287eb0da6 0x23fc3eb86df104e 0x1edc0a787c50dd6)) (q (w 0x1ac3d5865f0dfe 0x172c3d2806700d2 0x1f34166816b031a 0x207440487f9038e) (w 0x215c41f88331052 0x2284449888310da 0x1e2445d87971156 0x22bc42e86a11026)))) (q (q (q (w 0x8dc370877f10e2 0x47410882130462 0xbc011884902be 0x4a420480030706) (w 0x11e423b840b080e 0x6f422e847d08f6 0xd3c25f86710cfa 0x182c30c86af0c6a)) (q (w 0xc0426385f30bfe 0x20d43de85d70bb2 0x173c25c85dd02f6 0x1a0a1c1c7790f8e) (w 0x242c48281090402 0x237c47488f511fa 0x22a445c88c511a6 0x223c325889d0c82))) (q (q (w 0x21a4335887f0cb2 0x19fc42887df0cea 0x1a2c34688410fd6 0x204c34b88310ff2) (w 0x1a94413882b101e 0x1aec40b881b103a 0x20cc363880b1052 0x1f9442286d30fea)) (q (w 0x1bac3eb88550dbe 0x220c0a787c510da 0x224c32f86ff0f6e 0x19c034806b0f56) (w 0x172c3d288031142 0x5940c281871156 0x1f3440f88bb0f32 0x22bc42e86b10f22)))))) (q (q (q (q (w 0x4fc0a1883710e2 0x85c10c8239047e 0x8c3de8383041e 0x10240018385005e) (q (w 0x101c09484b9106a 0x11f423c84770816 0x19f40de817b08ba 0x18d41a784bf0ce2) (w 0x17fc30586190d5e 0x177418084c70be6 0x1f1c2e785d70bb2 0xb9c15447838f06))) (q (q (w 0xcc0cb82ad032a 0x7c40f981f50062 0x1ebc16487a5040a 0x1f0c48587b9120a) (w 0x1fac47a87d711fa 0x204c46f87f911d2 0x206c40e88d3101e 0x20cc45c8829118a)) (q (w 0x215444e88451152 0x208443f886d111e 0x8e4385887110ba 0x11ec23c8023042e) (w 0x1f4c3f387f51016 0x85e3d487b70f7e 0x1e9447e890b05fd 0x1ee447587af11ea)))) (q (q (q (w 0x239446787c311ba 0x1fac12788c10fae 0x229c3fc84c3116a 0x207444c880f1026) (w 0x2174414888b1036 0x219c436883310f2 0x212442c8857108a 0x209c4188841042e)) (q (w 0x1f9c3fa880b102e 0x1ea43db87bf0fa6 0x200c435878910de 0x20dc3e688af0fbe) (w 0x70410a887d0efe 0x4840ce81a1037e 0x11e423d87830236 0x4a4203840b08ee))) (q (q (w 0xc04017840908ba 0x17740de834f02f6 0x1d9c2e784b90046 0x1de62e887c70ef2) (w 0x62448184cf1109 0x2302095c3df0256 0x23a445988df11aa 0x23f444e88f51152)) (q (w 0xdac43f890b111e 0x19ac42b865f10ce 0x19fc41886751082 0x1a2c34688271056) (w 0x202434b8659102e 0x18e43fd81830c92 0x23ec08b81350dbe 0x1440b5834b0dd6))))) (q (q (q (q (w 0x20cc0a7867d098a 0x19c42ed85d51026 0x10bc20888450dfe 0x20dc00184bf085a) (w 0x17440de834f0846 0x224c441886b10b2 0x231445b88ab1142 0xa0414288cd11b2)) (q (w 0x21c40aa81af0442 0x11a40d980230b9e 0x4ac3f8846d08d6 0x21242ee84430896) (w 0x21263e3877907ee 0x22142e884310845 0x110c1fb83df0496 0x10c444241558896))) (q (q (w 0xf7c09782330fba 0x4e43a087ec825f 0x6cc0aa88490432 0x112c09784430256) (w 0x5562ee877907ee 0x1e9448581991209 0x1ee447a87af11fa 0x1f4446f87c311d2)) (q (w 0x1fec46087e711aa 0x229c4078813116a 0x20a445f881b103a 0x2224428883310c6) (w 0x223c418887f1082 0x22a440b889d104e 0x21dc437880b119a 0x221411c823b047a)))) (q (q (q (w 0x67c417816b1006 0x1754216842f0862 0x6f41a78423106e 0x173c1ef88710ba2) (w 0x11b423581b30046 0x4bc221812b0fe2 0x68c2ee83f70896 0x1f7c0d088af0382)) (q (w 0x1dec3c38469037e 0x55408a876b0ee6 0x1f1c3b3877907d6 0x10c426789028ecf) (w 0x112c3b3824b110a 0xf7c3bc83f70886 0x17440ec45dd8bba 0x17763e385cf0bba))) (q (q (w 0x5dc25b85d10845 0x12e2223c5dd088e 0x113622684470b9e 0x13241fc85d5069d) (w 0x5bc0d68415089a 0xbca20ac7c70bba 0x20d421542f38f8e 0xd3c1f783f90b36)) (q (w 0x11342ee817705e6 0x17442ea87c7082a 0x17762ee81ad02de 0x12d42ee4005800a) (w 0x12d43e38304896b 0x2e785dd000a 0x0 0x0)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 80 := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 80 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
end VSplitA

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27A (f : Nat → Bool) (h : Replay.Sat f 80)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 80 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (80 : Nat).testBit z.val → z.val=4 ∨ z.val=6 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b2,b3] at ok

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem V36Whole.caseA : V36Whole.H1 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplitA.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
  have b2 : total l z d 2 = false := by
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j0.mp (eq.mp a))
  have b3 : total l z d 3 = false := by
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j1.mp (eq.mp a))
  exact block27A (total l z d) result b2 b3


namespace VSplitB
open Replay
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
def s0 := a0
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (q (q (q (q (w 0x76000801d0005 0x7e000801f0005 0x8600080210005 0x8e00080230005) (q (w 0x9600080250005 0xa600080290005 0xae000802b0005 0xb6000802d0005) (w 0xbe000802f0005 0x2022c0450001 0x1240004047808e 0x12e02580008093))) (q (w 0x14600080510009 0x4400281110011 0x4408980128223 0x4408a80128227) (q (w 0x4408b8012822b 0x4408d8012822f 0x4408e80128237 0x440908012823b) (w 0x4408881268243 0x440948012824f 0x4409580128253 0x4409680128257)))) (q (q (w 0x440978012825b 0x55e0ab8010825f 0x420acc1590021 0x57c003415b82b6) (q (w 0x584003415f800a 0x58c0034161800a 0x59c0034163800a 0x5a40034167800a) (w 0x5b40034169800a 0x4440b9416d800a 0x5d40034173800a 0x5dc0034175800a))) (q (q (w 0x5e40034177800a 0x6140084179800a 0x61c0084185800a 0x6240084187800a) (w 0x62c0084189800a 0x634002418b800a 0x63e0c78004831b 0x2a0c8c1910009)) (q (w 0x2a0cec009033a 0x2a0cfc009033e 0x2a0d0c0090342 0x2a0d2c009034a) (w 0x2a0d3c009034e 0x2a0d5c0090356 0x6c20d7c009035e 0x2a0d8c0090222))))) (q (q (q (w 0x2a0d9c0090366 0x420dac009036a 0x420dfc009037e 0x420e0c0090382) (q (w 0x420e1c0090386 0x220e2c009038a 0x72400441c7838e 0x72e0e580088393) (w 0x76e00481db0009 0x77600481dd0009 0x77e00481df0009 0x78600481e10009))) (q (w 0x83e006820f001d 0x8460068211001d 0x84e0068213001d 0x85e0068217001d) (q (w 0x8660068219001d 0x876006821d001d 0x88e00681110445 0x8960068225001d) (w 0x8c600682310021 0x8ce00682330021 0x8d600682350021 0x8de00682370021)))) (q (q (w 0x3211cc2390019 0x8f4006423b8476 0x341258004847b 0x3412680048497) (q (w 0x341278004849b 0x341288004849f 0x3413f800884a3 0x34140800884ff) (w 0x3414180088503 0x3414280088507 0xc1798000850b 0xc17a800085e7))) (q (q (w 0xc17b800085eb 0xc17c800085ef 0xc17d800085f3 0xc17e800085f7) (w 0xbfe17f800285fb 0x1a18fc31f0005 0x1a195c0030656 0x1a196c003065a)) (q (w 0x1a197c003065e 0x2a198c0030662 0x2a1a8c00306a2 0x2a1a9c00306a6) (w 0x2a1aac00306aa 0x3a1abc00306ae 0x3a1c1c0030706 0x3a1c2c003070a)))))) (q (q (q (q (w 0x3a1c3c003070e 0x2a001c0030712 0xf56009800707aa 0xf5e00983d70021) (q (w 0xf6600983d90021 0xf6e00983db0021 0xf7600983dd0021 0xf7e00983df0021) (w 0xf8600983e10021 0xf8e00983d507c5 0x4a1fec3d507f9 0x10240094407880e))) (q (w 0x102e20580128813 0x12206c40d0025 0x12207c007081e 0x12208c0070822) (q (w 0x12209c0070826 0x1220ac007082a 0x1220bc007082e 0x1220cc0070832) (w 0x1220dc0070836 0x1220ec007083a 0x1220fc007083e 0x108a002c0070842)))) (q (q (w 0x4a211c00707aa 0x4a216c007085a 0x4a217c007085e 0x1a218c0070862) (q (w 0x10dc0034435886a 0x10e621c8006886f 0x2221dc43b000d 0x22221c00b0886) (w 0x22222c00b088a 0x22223c00b088e 0x22224c00b0892 0x22225c00b0896))) (q (q (w 0x22226c00b089a 0x22227c00b089e 0x22228c00b08a2 0x22229c00b08a6) (w 0x115a004c00b08aa 0x4a22bc00b07aa 0x4a230c00b08c2 0x4a231c00b08c6)) (q (w 0x4a232c00b08ca 0x2a233c00b08ce 0x11ac005446988d2 0x11b6236800a88d7) (w 0x1a237c46f0015 0x1a23bc00b08ee 0x1a23cc00b08f2 0x3223dc00b08f6))))) (q (q (q (w 0x32256c00f095a 0x32257c00f095e 0x32258c00f0962 0x32259c00f0966) (q (w 0x3225ac00f096a 0x3225bc00f096e 0x3225cc00f0972 0x3225dc00f0976) (w 0x3225ec00f097a 0x130225fc00f097e 0x4a260c00f07aa 0x4a266c00f099a))) (q (w 0x4a267c00f099e 0x3a009c00f09a2 0x135c00744d589aa 0x136626c800e89af) (q (w 0x1a26dc4db001d 0x1a272c00f09ca 0x1a273c00f09ce 0x2a274c00f09d2) (w 0x2a287c00f0a1e 0x2a288c00f0a22 0x171a007c00f0a26 0x16642e345978b2e)))) (q (q (w 0x17262e485c68b33 0x16742e4459b8b36 0x175e2e685d68b3b 0x44608883d50ead) (q (w 0x1d74088475b8eb6 0x240448589068ebb 0x23b447bc8f71203 0x235e46b88e191c2) (w 0x14ec26348c99192 0xbf421184c10852 0xf5c21148ed85f2 0x130417b82fb07fa))) (q (q (w 0xc3c20084290992 0x117422f83070616 0x131222ec59d08b6 0xff426084010aa6) (w 0x115c17a82fd098b 0x167422e83d707ba 0xbcc17d84c48993 0xbdc26044c58b3a)) (q (w 0xc2c20084c707fa 0x108c2138429060e 0x23b422b83d9098a 0x11762ce845d0992) (w 0xf2438b87210e39 0x1bdc38186f10e1e 0x1c6438887070de6 0x23b62cb85990e3e))))))) (q (q (q (q (q (w 0x17742f580450bc5 0xe411745eb8b36 0x22ba0c1c1830446 0x231c45c88bd04fe) (q (w 0x6c2117c8b3118a 0x5fc0de81730046 0x8ac1168035006e 0x4dc08b81150446) (w 0x8ae2cd859d0272 0x1c943a587390e59 0x1bc201cc71d0e86 0x3fc2f1c70b0df6))) (q (w 0x1c9438d871d0e2a 0x1cd439f872d0e46 0x1c641e383cd07a2 0x165c37a87070e22) (q (w 0x1c5438544c78b32 0x1bc439386fb0e36 0x3bc07889078e3a 0x1d3c3a087430e62) (w 0xefc3a684c70e6a 0x165c1e883cd078e 0x1c9c38d43c78b32 0x1c2c39e87150e62)))) (q (q (w 0x1bc43a186fb0e9e 0x3dc07c80ed0e3a 0xefc1e683d1078e 0xf921dfc5990b2e) (q (w 0xf8c22c83cd8ad2 0x5ca22cc5cd08ae 0xc40bd83d1803a 0x8c40ad81270262) (w 0x9f40de415b8b36 0xf1e11181b1045a 0xf423a7c23504fe 0x6c40dd803502fe))) (q (q (w 0x17d430885fe8377 0x7402385ef0c12 0x17742f2843b0836 0x16742cd85d70bb2) (w 0xc4098812687a3 0x166c0b9817b0276 0xb5c0db417f8b3a 0x1d3609381b10262)) (q (w 0x3c437840238046 0xf0c1db86fb0e86 0x1c543a587350e16 0x1cb438d87390e7e) (w 0x1c4438c87250e4e 0x1cf439886f50e0e 0x131e2cc85970e92 0x1bc438a870b0df5))))) (q (q (q (w 0x1c8c1dd87418e36 0x1cfc3a5872d0e86 0x1c6438f872b0e76 0x3fc37a87070e22) (q (w 0x165c2cc874901de 0x1cb4391871a8223 0x1d2c38587390e2a 0xedc37887430df6) (w 0x3fc08887350786 0x4462cb859901de 0x11720c1c18302e5 0x110c1f084d70872))) (q (w 0x1c2e2ce8447088a 0x1d0c39180f10e81 0x1cec39f874b0e5a 0xf241dc83c10e6a) (q (w 0x1d2426381110e3a 0x1c4438c871f0e56 0x16642cb86f50e0e 0x4464188826898f) (w 0x1d5e40b87419082 0x20c42e4c8271031 0x215c3a045c79026 0x144e43388170017)))) (q (q (w 0x222c3fd88791012 0x227a003c89f0fce 0x2364445822f1152 0x21c444b88cd10f6) (q (w 0x111c25a84d709b2 0x13462ce88e108ca 0x227c469822f1151 0x21e4477888b11be) (w 0x13a4433889711ca 0x212422e885709ce 0xf84428886309a2 0x119422384450886))) (q (q (w 0x139c38544d191ee 0xff425a84228e17 0xbe418183ff084a 0xf8c22c83e505ea) (w 0x22da006c5cd0b3a 0x228c46c88ab118a 0x21fc26c888f119a 0x1674470887108ba)) (q (w 0x108645b88aa88ab 0x1f32008c4790fe1 0x11ac1c4c7e50fae 0x206440488130ff6) (w 0x20140c7813d102e 0x16743e887e10fee 0x12bc43840018b36 0x2104431883710f6)))))) (q (q (q (q (w 0x219c41d885710a6 0xfdc006490390f2 0x1674203842d095a 0x4440948ff8b36) (q (w 0x166c0c788190002 0x92413e81d88023 0x112c3e6427d83a2 0x1fec3f487f10fb6) (w 0x23ee3ea87e50ff2 0xe22479c7e50fad 0x1fc4402844b0fea 0x167409e80010022))) (q (w 0x22a444e413d8b36 0x108c17d84c08003 0xf9418184250986 0x2364462401187c6) (q (w 0x22ac23688b7119a 0x103c1ef88a308aa 0x21c443f888f0822 0x11562ce88e10826) (w 0x224c46284211141 0x1086466888311b2 0x167422e83ed0019 0x130c26043898b36)))) (q (q (w 0x11641f282fd0606 0xe241f983e907c6 0xe262e6859d0b36 0xbfc1f183cd0601) (q (w 0x241fa841b07d2 0x16741ea85cd097e 0x172440243cd8b36 0x1f9c42087f51062) (w 0x102442487df10ae 0x16740e3814307da 0x114426045c98b36 0xbcc17b842311cf))) (q (q (w 0xffc21284c307fa 0x16741f183e50606 0x23bc46f44258b9a 0x130e46688e511aa) (w 0xf9c17f83170629 0x341f183f9089e 0x166c2ce83d50b9a 0x1174207838887cf)) (q (w 0xf3620783cc862f 0x1e8440984370f21 0x1ee440287ad1032 0x1f6c3f287c90fea) (w 0x1f140ee81670fae 0x1fa43cd87a90f6e 0x167440b88090ff2 0x20644288740862b))))) (q (q (q (w 0x200c43d880710c6 0x104c217883710e2 0x139c44b474187be 0x21ec44388711136) (q (w 0x221e44c888b10ea 0x2104471c4cd106d 0x218c432885110ba 0x20c441d884d110e) (w 0x1fd44028819104e 0x1ee43e487d50fca 0x1dfc3c687a10f5a 0x222c3f087f30e82))) (q (q (w 0x229c3e288990fa2 0x1dec3d488b50f6e 0x23543b9879d1182 0x204c466876b0f22) (w 0x11b41f583f1115e 0x166c2ce844d08d6 0x2194266885c91b7 0x20ec420884d106e)) (q (w 0x1f143fa88f29103 0x1ea440a87b7100a 0x1e44417879d104a 0x219442683e9107a) (w 0xf6c205883710ba 0x1dfa479c59b0b3a 0x202c3c68803085e 0xc560ed8817062a)))) (q (q (w 0x1dac3c6877b0ee5 0x1e4420783e90efe 0x166c2ce879b0f3a 0x10bc3c6877e90df) (q (w 0x202c3d688030f42 0x1f943e487f50f72 0x1fe43f487d70fb6 0x1734008485b9012) (w 0x11ac2e388068023 0x20dc22e88031082 0x211e2ce83df085e 0x167422e83eb0021))) (q (q (w 0x211447140118b36 0x219c434885510ba 0xf32471c83f10a2 0x22ec45784470962) (w 0x21fc44788a31156 0x106421c8871112e 0x130a421c59d1192 0x130e47b8511001e)) (q (w 0x2334273846d08b9 0x231445188d9112e 0x22bc45d88b91156 0x22a445988c10986) (w 0x2324470859d113a 0x237c469822e906b 0x119444f88ef1152 0x102c1f3889711ca)))))))) (q (q (q (q (q (q (w 0x12ec25e84e709d2 0x21c442e8413000a 0x223c43e887f10da 0x20dc4228855106a) (q (w 0x238c43c888b1086 0x1672471c59d11ee 0x234a416c59b028e 0x239446288ef11be) (w 0x20d4454847b1172 0x210c43f888f113a 0x12cc11e823b029e 0x22bc10b84bd10e2))) (q (w 0x166c47b8219097e 0x205c40548438b3a 0x20c43f388270fea 0x21443df88410fa6) (q (w 0x21743d488690f6e 0x1024205886f0fbe 0x1f3421288030f12 0x104422584770efe) (w 0x8e40a7876f0ef2 0x12f40a1813f0272 0x167410784b3106e 0x105c18b414f8b36)))) (q (q (w 0x12fc25e84b307e2 0x239a410c59b0b3a 0xf5c1fe441d883a 0x10742608423089a) (q (w 0xfac22b48e78b3a 0x167420984bb07c6 0x239a40fc5cd0b36 0x107440f84c1079a) (w 0x1004180830307ca 0xc2c2148305060e 0xc34187845f0612 0xbfc18883130996))) (q (q (w 0x115a189c5cd07aa 0x166c2ce842307e2 0x105c22583fc883b 0x1004214845f083a) (w 0xc34183830b061e 0x12cc17f83050612 0xf7c1f084af0962 0xf542e6859d07b6)) (q (w 0x207e16b8130883b 0x5cc473c12702f6 0x117422180109023 0x111c25f83129003) (w 0x10041fe47fd883a 0xc141ec8443060e 0x106425e82ff0626 0xf542e6859d083a))))) (q (q (q (w 0xc4e1718194897b 0x109c2a9c5530801 0xc162ce842307fa 0x1fbe2cd81470b39) (q (w 0xbb401b81f903e1 0x9ac12e824104ca 0x1d541df8905059e 0x1dd43b487630eba) (w 0x1e6c484878b0efa 0x1ee447a87af11fa 0x1f6c46f87c911d2 0x1ffc11787e911a6))) (q (w 0x204c42e88a9112e 0x21a444e88a3101a 0x214c448881b103a 0x20cc41d89031052) (q (w 0x215c413883f1062 0x21fc4048867102e 0x22843f288950ff6 0x22dc3e288ab0fae) (w 0x22f43d588cb0f6e 0x1fc43a787a5110a 0x49c0b081850312 0x2401681310486)))) (q (q (w 0x4c26784cd025e 0x10d40ba87ef1092 0xf7c1828439086e 0x173c25682f908a6) (q (w 0x113c0a287cd0042 0x1dcc3bd87870f2e 0x1ef41ed813b0ed6 0x165c25788710892) (w 0x166c2ce88d71216 0xb3c135825c8fdb 0x1d743aa83bf120a 0x24243ba87690ec6))) (q (q (w 0x23d43c588fd0efa 0x237c3d788e90f36 0x8bc3e488d30f72 0x217445488970fb6) (w 0x21a444e88a30fd2 0x204c42988910ffe 0x207441d8903101a 0x209c41488311036)) (q (w 0x202441f88171066 0x1f9443387fb10ae 0x1f1444a87d710fe 0x1eac45587b71142) (w 0x232c3d28885116e 0x5cc45e81850312 0x88c0d5827f0fe2 0xc40bd822704be)))))) (q (q (q (q (w 0x4bc00488710fda 0x212400984cf099a 0x10dc21a81750fde 0xf7c25783050872) (q (w 0x173c25682f908a6 0x5143e68021003a 0x1dec3c38797089e 0xf6c09d876b0ee6) (w 0x235c48584490f7a 0x1d323f6c59b0b3a 0x1fb40b1816d043a 0x51409d812f005a))) (q (w 0x9023f6c59b0b3a 0x7cc12381f105be 0x65c0cd8031006a 0x24141398205032a) (q (w 0x1d8c3ae8755077e 0x1e3c3be87750ed2 0x1eb43d7879f0f4a 0x1f943eb87c30f72) (w 0x202440989090ff6 0x23d440b881911fa 0x237c41888e9104e 0x214c42e88d31076)))) (q (q (w 0x22d44318865118e 0x226c44688a710ea 0x221444b8889113e 0x22e4454824b049a) (q (w 0x213c42f88731196 0x2054412882f1072 0x1f4c3f087f7100a 0x165c3d487b70f7e) (w 0x22f40c188d71216 0x1dfc43787f1115e 0x46c0cf81a10386 0x1dcc3bd87870fda))) (q (q (w 0x4ec0a2876b0f9a 0x10dc21c801d0042 0x21241828175086a 0x12bc26684cf0026) (w 0x4bc1ed83df095a 0x113c17c87ef0b9e 0x16742cd800908a6 0x7401081828fdb)) (q (w 0x6840cf81210236 0x16740a0859a8307 0x66c189828e8fbb 0x91c01880350522) (w 0x9cc14a82410486 0x23d447e8909120a 0xefc46f88cd11d2 0x23143aa88d311b2))))) (q (q (q (w 0x22a43b188b90eba 0x22343ba889f0ed2 0x1e2c43a885d0efa 0x1e843d2886310d2) (q (w 0x21043d687af10a2 0x209c3e188310f72 0x202c3f288170fae 0x1f8440787f70ff6) (w 0x1efc41487d31036 0x1ea442287b71066 0x1e1c433886f10aa 0x1dcc448877b10f2))) (q (w 0x1e4440188851146 0x10bc21888970ed6 0x13641f683f311fe 0xc5c1c484d509ae) (q (w 0x60c0bc824b049a 0x1fc445788bb1156 0x6840e088370f9a 0x46c090819d033e) (w 0x113c22487ef022a 0x1f743f6800908a6 0x1674470890b0b2e 0x1d32189c8c90b36)))) (q (q (w 0x84410e813b028a 0x166c016816302da 0x9411147d98b3a 0x960bd822702e6) (q (w 0xc4098813b024d 0x166c3ec87dd004a 0x136421040258b3a 0x103c209845d10e2) (w 0x32210c59d11c2 0x94a006c3890832 0x242448282690572 0x237c47488f511fa))) (q (q (w 0x22a445988c111aa 0x223c44a889d110a 0x115443f83bf112e 0x21443ae88690eaa) (w 0x20c43b488410ec6 0x200c3bd88270ee2 0x20244078787102e 0x1f943d787fb0f3a)) (q (w 0x1f143e487d70f72 0x1eac3f487b70fb6 0x228440d880d0ffe 0x22dc41988ab1052) (w 0x236442a88c5108a 0x135c466886d0f4a 0x135426c885d085a 0x1e4422e88710f32))))))) (q (q (q (q (q (w 0x104c21784310842 0x4a40ab800d081e 0x1e0c0988255024e 0x1ef4004876f0ef2) (q (w 0x1fc43f688370892 0x113c3e6828108a6 0x1fbc01281a702b6 0x242c3ee83130fb2) (w 0x69e2cd859d11c2 0xc40bd801d02e5 0xc4c3ec87dd034e 0x49c40f8226834f))) (q (w 0x8409d82278446 0x1f643f781a70356 0x69e2ce859b0626 0x166a022c0450b35) (q (w 0x1242cd4047808e 0x12e025859a8093 0x3b62cb80ed0b31 0x3be2cb80ef0b31) (w 0x3c62cb80f10b31 0x3ce2cb80f30b31 0x3de2cb80f70b31 0x3e62cb80f90b31)))) (q (q (w 0x3ee2cb80fb0b31 0x3fe2cb80ff0b31 0x4062cb81010b31 0x4162cb81050b31) (q (w 0x41e2cb81070b31 0x4262cb81090b31 0x4362cc810d0b2d 0x4d62cd81350b39) (w 0x4de2cd81370b39 0x4e62cd81390b39 0x4ee2cd813b0b39 0x4fe2cd813f0b39))) (q (q (w 0x5062cd81410b39 0x50e2cd81430b39 0x5162cd81450b39 0x51e2cd81470b39) (w 0x166a0abc1570b35 0x6342cd415982b2 0x63e0c7859a831b 0x166a0c8c1910b35)) (q (w 0x7242cd41c7838e 0x72e0e5859a8393 0x166a11cc2390b35 0x8f42cd423b8476) (w 0xb7616e8596847b 0x165a16fc2df0b2d 0xb8c2cb42e185c2 0xb96172859685c7))))) (q (q (q (w 0x165a173c2e70b2d 0xbac2cb42e985d2 0xbb6176859685d7 0xbfa177c2ef0b2d) (q (w 0x167217fc5cd07aa 0x1734191431f863e 0xcde2e683368647 0x165a1c0c3810b31) (w 0x165a1dbc599076e 0x165a1dcc5990772 0x165a1ddc5990776 0x165a1dec599077a))) (q (w 0x165a1e0c5990782 0x165a1e1c5990786 0x165a1e2c599078a 0x165a1e4c5990792) (q (w 0x165a1e5c5990796 0x165a1e7c599079e 0xf8a2cbc59907a6 0xfa42cd45cd8b9a) (w 0xfac2cd43e98b3a 0xfb42cd43eb8b3a 0xfbc2cd43ed8b3a 0xfc42cd43ef8b3a)))) (q (q (w 0xfcc2cd43f18b3a 0xfd42cd43f38b3a 0xfdc2cd43f58b3a 0xfe42cd43f78b3a) (q (w 0xfec2cd43f98b3a 0xff42ce459b8b3a 0x101e203859c87fb 0x1672204c4090b39) (w 0x10342ce440b8816 0x10d621a859c881b 0x167221bc4370b39 0x10ec2ce44398872))) (q (q (w 0x11a6234859c8877 0x1672235c46b0b39 0x11bc2ce446d88da 0x135626a859c88df) (w 0x167226bc4d70b39 0x136c2ce44d989b2 0x15ae2b585988b3b 0x16622b6c56d0b31)) (q (w 0x15c42cc456f8ade 0x15ce2b985988ae3 0x16622bac5750b31 0x15e42cc45778aee) (w 0x15ee2bd85988af3 0x169a2bec57d0b31 0x16c42d745a98b52 0x22ee46488ba8b5f)))))) (q (q (q (q (w 0x2362465c8d71195 0x23dc47748d991c2 0x240648088f891df 0x9f2485c90b1211) (q (w 0xa7412e824105c6 0x1d541df890504d6 0x1dc43b487630eba 0x1ebc3ce87870ef6) (w 0x1f6c3ef87c90f72 0x20343ff87e90fd6 0x211441988291036 0x21ac436885910ba))) (q (w 0x228c44a889710fa 0x242c45b88ab1142 0x23d446988fd118a 0x239447788eb11be) (q (w 0x6dc12f81b10506 0x233c46e884110ae 0x227445488b31182 0x209c41889031122) (w 0x1f943fd8809102e 0x9ac14e8240836f 0x1d541df827d920a 0x1dc43b487630eba)))) (q (q (w 0x1ebc3ce87870ef6 0x1f6c3ef87c90f72 0x20343ff87e90fd6 0x211441988291036) (q (w 0x21ac436885910ba 0x228c44a889710fa 0x242c45b88ab1142 0x23d446988fd118a) (w 0x215c47788eb11be 0x205c41388311082 0x23743f287fb1012 0x22a445988c1119e))) (q (q (w 0xa0c1e34909913a 0xc4121890911ca 0x20c44818891036e 0x1fec4048817104e) (w 0x1edc3e287d70fca 0x1e943e687990f56 0x5143c88849110a 0x101c204840b0042)) (q (w 0x12d427284e709d2 0xe2400687f10832 0x4ac0b081850312 0x1e0c41b81a70226) (w 0xb43f7876f0ef2 0x1fb40048453089e 0x1f6422487bd0fba 0xab415441a78626))))) (q (q (q (w 0x65413082e90066 0x2414163826d04ba 0x23d447288fd1216 0x1d5447488ef077e) (q (w 0x1d8c469875d11be 0x1dc445c8769118a 0x228c3bd88a9112e 0x1e94448878d113a) (w 0x1eb43d788790f42 0x1f2442987b910d2 0x1fac41887d51076 0x203440b87ff104e))) (q (q (w 0x20a43fd881b1012 0x20fc3e888330fce 0x21b43db88570f8a 0x1f7c42e887d0f52) (w 0x1024205889510de 0x21244428789080e 0x139c274877f001a 0x1de420984b509ca)) (q (w 0x1ef43f6844f0ede 0x8cc11881170892 0x22bc45d88ab1142 0x71c22987f10012) (w 0x84c01687dd0376 0x47418987d90fde 0x82c0ca4261834e 0xefc485890504da)))) (q (q (w 0x1d7447a875511fa 0x1da446f876311d2 0x1df4460877511aa 0x229c44b878b116a) (q (w 0x226444f87a10f4a 0x1ee444687ad0f5e 0x1f5443087c910ee 0x200c41c87e51096) (w 0x2024405882f0ff6 0x209c40a8817104a 0x20ec3fb8831100a 0x21943e8884d0fc2))) (q (q (w 0x22443db887b0f8a 0x22a4437889d0f52 0x23143bd88b90f0e 0x1dac44288d90ee6) (w 0x10bc218885d119a 0x135c26c83ed11fe 0xc5c1c4887109aa 0x1fb4227879104c2)) (q (w 0x8c408b84490f7a 0x1fc400488af0466 0x1f740dd81cb08a6 0xc4c3ec8213005a) (w 0xc5a130c1a7023a 0x792174c3f30832 0x9b4105825d05ba 0x23f41df890b120a))))))))) (q (q (q (q (q (q (q (w 0x23a43ae88f50eaa 0x23543b488df0ec6 0x22d43be88c10eea 0x1e9445388970f16) (q (w 0x1ebc44c889f0f42 0x21dc3dc888d0f5a 0x212c3ea88610f92 0x1fec40188390fca) (w 0x2094404880b105e 0x20144138815102e 0x1f8441d87f71062 0x1f1443287d1109a))) (q (w 0x1ea444887b710f6 0x1e1c454886f113a 0x1dcc462877b1172 0x23343b5888511b2) (q (w 0x23fc217843110ba 0x135426b84d907da 0x1ef418b838910e2 0x22bc1198231022e) (w 0x6ec0e587f10f22 0x1fbc109802d0fba 0x69c08e83130fb2 0x7a40cb803104be)))) (q (q (w 0xba413081990066 0x113c22980090fda 0xb1c12e41e98892 0x23f4485890504da) (q (w 0x23bc1df88f511ca 0x1d7446f875511d2 0x1da4462876311a6 0x22a444b87711172) (w 0x1e3444e88a30ef6 0x21e43d087a51122 0x1ee443487ad0f5e 0x1f5441d87c910a6))) (q (q (w 0x1ffc41387eb1062 0x206c404880d102e 0x20cc3f388290ff6 0x215c3e2883f0fa2) (w 0x21f43d4886d0f6e 0x225443787df10ba 0x1e2420384090816 0x1dfc0068849110a)) (q (w 0x12d427284e709d2 0xc412f81e90826 0x6ec0e38261032e 0x1fbc3b787790fe2) (w 0xc4c3ec87bd005a 0x8cc118811d022e 0x22bc45d88ab1142 0xba43c881a70426))))) (q (q (q (w 0x113c22980090fda 0x742130c7dd0892 0x97c0eb825d05be 0x65c0cd8031006a) (q (w 0x7a6106826d032a 0xb1e47e890b120a 0x23743d288eb11ea 0x1d5446787af077e) (w 0x1f243ae88c10f72 0x1f6c3ef8763116a 0x1fac3b488a7112e 0x1dc444c889f0fd2))) (q (w 0x20243bd888d0ff2 0x219440b831510ea 0x20e4418884f104e 0x2094429882f1076) (q (w 0x201443c881510d2 0x1f9444e87f51122 0x1f1445c87d71152 0x1ea446987b7118a) (w 0x23bc437885d11be 0x1e2420384090816 0x34424888511ca 0x139427384e90efe)))) (q (q (w 0x1dbc3bc8413096a 0x1f743f684530fde 0xc4c3ec84490f7a 0x8cc118811d022e) (q (w 0x240d38213115e 0x9840d287cd03be 0xbb4147484b889e 0xd40cb8293032a) (w 0x97412f82630062 0x241413682ed8596 0x23d41df88fd1216 0x23343ae88e90eaa))) (q (q (w 0x234c46c876311be 0x22e43ba88c50ed2 0x1e2c45488970efa 0x1e843d2889d1146) (w 0x21ec3d687af1122 0x21343e488650f72 0x20c43f4883b0fb6 0x205c40788270ff2)) (q (w 0x1f14414885b1036 0x1ea441f87b71066 0x1e1c434886f10a2 0x1dcc44a877b10fe) (w 0x21743b58803110a 0xfb447f842f0862 0x21c426a84d709b2 0x1f3442583170712)))))) (q (q (q (q (w 0x1e4413081a503b6 0x22ec45588a105d2 0x84c1188233115e 0x1f640d38117023a) (q (w 0x1fb43ee83130f7a 0x112422784530012 0xc3417f47ed8fde 0xe2422f8415061e) (w 0xc4e25b84b908ae 0x67c0b68161044d 0x89e09d80210356 0x66c14782e10329))) (q (w 0x75c01880350522 0xa5c0d3c1d103a6 0x1e94130c905041a 0x1ee43aa87af077e) (q (w 0x1f7c3b187c90eba 0x1fa43f587690fb6 0x23f43fc87711216 0xc5447a88090ef6) (w 0x237441388eb102e 0x20ec46784c31062 0x21a445888531186 0x223c44c887f114e)))) (q (q (w 0x22cc454889d1116 0x22f443288c710f6 0x89c118823510ba 0x20944178839109e) (q (w 0x1f943fa8805102a 0x1ea43db87c50fae 0x102c3c488d310de 0x4ec46f84070812) (w 0x105447784250efe 0x3c1e687fd11ca 0x212418b850f0a22 0x1dbc3bc87bd0626))) (q (q (w 0x5843f687ef0b9e 0x6ac0cf817702ce 0x21c40d287cd03be 0xbbc12e431582da) (w 0xd40e9826303a2 0xa3c14882930062 0x98e48282970596 0x23f43aa890b077e)) (q (w 0x23a43b188f50eba 0x1dd446f88cd0ed2 0x231c3be88d311b2 0x225c3d188b50f1e) (w 0x226444f87b1114e 0x21ec3e3888b0f76 0x1fac43287db0fbe 0x20ec3fc884d0fd2))))) (q (q (q (w 0x209c40d8831101e 0x202c41988171052 0x1f9442887f5107e 0x1f0c43f87d710d2) (q (w 0x1eb444e87b9111e 0x1e3445c87a11152 0x217445e877b1196 0x1dac11882350ee6) (w 0x135426c813b044e 0x1fbc20d84c50f22 0x6943e6819f02ce 0x11841ec816d10e2))) (q (w 0xf743bf870b08ca 0x6ac22388af02c2 0x76c18a84631006 0xc2429d8428898b) (q (w 0x12e41f982ff0846 0x83413681948a77 0x1d5448583bf120a 0x1d8c47a875d11fa) (w 0x1dd446f876911d2 0x1e3c463877d11a6 0x1ebc44b879f0f4a 0x1f0c3dc889f0f5a)))) (q (q (w 0x1f943f387d70fbe 0x20a440e880b0fea 0x219c42b883f1066 0x22a444e888f10fe) (q (w 0x8d445e88cb1172 0x5840988197024e 0x229c45a819f02ce 0x218c43d888b1132) (w 0x209c418883b10a6 0x1f843f988071032 0x1ea43db87bf0fa6 0xd40eb81d09097))) (q (q (w 0x65412e819b05be 0xefc482820d04da 0x1da43b1875d0eaa 0x1e943c7877d0eea) (w 0x1ee43d687af0f3e 0x1f9c3eb87df0f86 0x207440587f50fca 0x215c41f88331052)) (q (w 0x21fc47e88671216 0x23a4447889711ea 0x22a446f889d113e 0x232c46388b911a6) (w 0x97c1138235117a 0x229c45a884b0062 0x218c43d888b1132 0x209c418883b10a6))))))) (q (q (q (q (q (w 0x1f843f988071032 0x1ea43db87bf0fa6 0x5843f7876b10de 0x6940cf816d02ce) (q (w 0x212e3b787790f12 0xbfc26584ab0621 0x4ec42544c18982 0x200421a84371026) (w 0x200c262853b1092 0x1194385877f115e 0xf74223846108c6 0x173c438831507b2))) (q (w 0x5b40b087ed0fde 0x7740ed81ab02ee 0x12f218ac1a50f9a 0x89a262c005096a) (q (w 0x242c130484b825e 0xefc47488f511fa 0x23643aa88df119a 0x1d8c462875d11a6) (w 0x1dd445487691172 0x1e2c448877d113a 0x218c3d087a510f6 0x1ee442987ad0f5e)))) (q (q (w 0x1f7c41887c91076 0x1f943f388270faa 0x202c40387f51032 0x20a43f0881d0fe6) (q (w 0x20fc3e288330fa2 0x219c3d488570f6e 0x22543c3887f0f3a 0x8cc3b988850ef6) (w 0x228409d82270ed6 0x10bc21888ab1006 0x1e4400888bb085a 0x21243de88af1026))) (q (q (w 0x11ac23683eb07e2 0xfdc221844d08d2 0x774438884b062a 0x67c0d281ab03b6) (w 0x5840b3816d02ee 0x173c3f684c50fde 0x84410981ba862b 0x132e0a0801f0242)) (q (w 0x50400e818302fd 0x654175828e82ff 0xc401a81970526 0xb340f881f303ee) (w 0x242c255c905040a 0x237c47488f511fa 0x23143aa88d3077e 0x22a43b188b90eba))))) (q (q (q (w 0x1dd444e88350ed2 0x1e2c43c877d1122 0x215c3d087a510ce 0x1ee442087ad0f5e) (q (w 0x209c40987c31062 0x1f9c40b881d0fa2 0x203c3fb87fb1016 0x7043ef88030fc6) (w 0x20a440d874d037e 0x21ac42c88451066 0x22ac450889510fa 0x11a40d988af1176))) (q (w 0x1fbc424846d08d6 0x10b409583150fe2 0x1fb42628011085e 0x110c225844d0b9e) (q (w 0x1edc3df87cf07ee 0x1dec3c3879d0f52 0x1e441f5876b0ee6 0x221410e883707e2) (w 0x5fc125824d049e 0x7c09d81410996 0x4ac0d983150fde 0x131420e80110862)))) (q (q (w 0x112c22685cf0fda 0xc461f883f70886 0x7c23cfc01f0375 0x90c0fb824105de) (q (w 0xa441498031006a 0x24141668295051e 0x1d743aa83bf059b 0x1df43ba87690ec6) (w 0x23f43d1890b0f1e 0x23a43dd88f50f62 0x1f5446f88cd0f8e 0x231c3f588d311b2))) (q (q (w 0x203440988b50ffe 0x226440d881d114e 0x2174419888d1052 0x218c434883f10ea) (w 0x20ec433885310ae 0x209c448883110f2 0x20244548817113a 0x232c44287fb1172)) (q (w 0x1f7c45e824b0fce 0x1d340df81c30306 0x11ac23481b3115e 0x1fc43f7884908da) (w 0x1334097801f062a 0x13140088013099e 0x112c22685cf0fda 0x1f0c3e883f70886)))))) (q (q (q (q (w 0x1e343d087ad0f72 0x1dcc3bd84150efe 0x1e441f5813b0ed6 0x1f1e1f883110282) (q (w 0x1f1c0d0821d1021 0x50409d802b062a 0xc4420a8011025e 0x11342e787ed098a) (w 0xfc41fb84430896 0x7c417082408f8f 0xc401b81f30492 0xa740e881d303b2))) (q (w 0x1ec648287bb8402 0x1d8c3ae8755077e 0x1e2c3be87750ed2 0x1ee43ef87ad0f42) (q (w 0x23ec3fd87c90fce 0x205c40c88091026 0x20c4432882710ba 0x23f4481887b1216) (w 0x23a444e88f51122 0x235411788df1152 0x4bc235846911b2 0x229c45888c3099a)))) (q (q (w 0x217c43b888d1132 0x20944178839109e 0x1f843fb8805102a 0x1edc3de87c50fa2) (q (w 0x1dec3c3879d0f52 0xfac09d876b0ee6 0x21243f881410f22 0x133c0c4888510e2) (w 0x46c0b1874f117a 0x1fbc18a801f0f8e 0x4400981b30042 0x1fb42628311082a))) (q (q (w 0x110c225844d0b9e 0xf1a3d1c3f107ee 0x58c3d188cd0502 0x8409787c70236) (w 0xc4420a8011003e 0x112c226846d07e2 0x1fbc0d983f70886 0xc542e787ed098a)) (q (w 0x8b401082228623 0x6f400f81b0845b 0x1072116c22d006e 0x111421241bd895a) (w 0x17320d8c45d0822 0x108a2e6c411088a 0x117c2e6845707ba 0xc2c18783e50852))))) (q (q (q (w 0xc04184830d0606 0x13140d884b905fe 0x50440842ff837a 0xc0618a801d0276) (q (w 0x241410082cf03e1 0x23f43aa890b077e 0x23a43b188f50eba 0x234c3ba88df0ed2) (w 0x225c3c5822f0efa 0x2274451879b1152 0x21fc3dc888f0f5e 0x1f5c3ef88670f86))) (q (q (w 0x21043f287e710ae 0x203c40988310ff6 0x205c40d881d104e 0x1fdc419880b1052) (w 0x1f4c42c87e1108a 0x1edc44187bf10d6 0x1e5c45087ab1126 0x1dec45b87871156)) (q (w 0x10dc3b988cb0f4a 0x1dac40188bd086a 0x1194385884908ba 0x14ec1ec846108c6) (w 0x13143f787f10712 0x6f418887cd062a 0x742184c5cf0fda 0xefc4828201053a)))) (q (q (w 0x1d8c485875d0eaa 0x1dc447a876911fa 0x1e1c46e877b11d6 0x1ebc460879d119e) (q (w 0x22a43ef87b91166 0x23ec44e87eb0f92 0x203c409888f0ff2 0x206c40e887f10ba) (w 0x215c414886710da 0x20c442288411066 0x205c435882710b2 0x1fd4449880b1106))) (q (q (w 0x1f5c45587e51142 0x1edc46287c5116e 0x1e9446f87ab11a6 0x102420588ef1092) (w 0x23943cc83ed080e 0x1e4417f87bd1006 0x111423b847908f6 0x6f441b8309082e)) (q (w 0x173c3b787790f06 0x1f3418a87ed0fde 0x242c13e430d8622 0x1d5447a83bf11fa) (w 0x1d8c46f875d11d2 0x1dd4461876911aa 0x1e2c453877d1162 0x1eb444587a11132)))))))) (q (q (q (q (q (q (w 0x21a43dc887b10ba 0x214426887c310c6 0x1f9c42087d70fbe 0x209c3fd88310fca) (q (w 0x202c40d8817101e 0x1f8441987f71052 0x1efc42a87d3108a 0x1ea443f87b710ce) (w 0x1e1c44e879d111e 0x1dcc117877b1152 0x1dac40188bd11b2 0x11842318465119a))) (q (w 0xe2426a84d907da 0xc443f788371002 0x173c3f684c510e2 0x116a13ec3150fe2) (q (w 0x12b422b83fd0aa6 0x107c20d83db07c2 0x744171825c8aa7 0x241414e826b07cb) (w 0x23d41df88fd1216 0x237c3ae88e90eaa 0x230c3b488d50ec6 0x229c3be88b10eea)))) (q (q (w 0x222c3d088990f16 0x1ee443d885d0f5a 0x13443e1886310d2 0x21043eb87df10a2) (q (w 0x1fec41887e50fce 0x206c40b880f104e 0x20cc3fb88291016 0x21543e988450fc2) (w 0x21fc3db88670f7e 0x22743ce888f0f52 0x8bc3bd88a90f0e 0xc446c877304be))) (q (q (w 0x23343b58803117a 0x118423184650486 0x135426b84d907da 0x20dc400838904fa) (w 0x107c3c887f10aa6 0x6140c3830d0836 0xc04089812b02be 0x131443881d903f2)) (q (w 0xc443e685cf0fda 0x8b4141828104fe 0x1e420fcc7ef062a 0x106c20f855304fa) (w 0x9f618887ed0b9e 0xb3c0e882eb04b9 0x242c1df89050402 0x23d43ae88fd0eaa))))) (q (q (q (w 0x237c3b488e90ec6 0x8bc3be88d30eea 0x1e6c45488970f16 0x223c3d7889d1146) (q (w 0x219c3e1887f0f72 0x1f9c42b87d70fbe 0x20c43fd88410fca 0x2074413880f1026) (w 0x202c41488171036 0x1f8442287f71066 0x1efc43587d310b2 0x1eac44987b71106))) (q (w 0x1e1c45587971142 0x1dcc465877b116e 0x200c45e87a503a6 0x10d421b80310ed6) (q (w 0x118423184650e16 0x212422e81f307b2 0x1fc429d83090712 0x131443883150fde) (w 0x1fb40de83110f9a 0x7cc0f8453b8b9e 0x9040e982e10062 0x2414100829d03a2)))) (q (q (w 0x242c3ae8755077e 0x23d43b488fd0ec6 0x23743bd88eb0ee2 0x23043ce88cf0f0e) (q (w 0x1f7c3dc88b30f5e 0x22743f587c91152 0x204c44787f911f6 0x207443f885d101e) (w 0x20a4433886d1036 0x2114420883310ae 0x21ac41388591062 0x224c4058883102e))) (q (q (w 0x22ac3f288a10fea 0x23143e288b70fae 0x237c3d588d30f6e 0x102c47788490f4a) (w 0x1e641f684070812 0xbfc3de880311ca 0x11dc23c847b0f22 0x20dc29d8417088a)) (q (w 0x6140c3827d037a 0x1e0c093812b02be 0x1314438876f0ef2 0xc443e685cf0fda) (w 0x8b4141828104fe 0x92409987ef062a 0x4ec0fc803704ca 0xc543f7822d036a)))))) (q (q (q (q (w 0x99625b87fc83f3 0x4ce1f683f305fd 0x4ca0fcc14503f1 0x514265413384ca) (q (w 0x7e618a81f9023a 0x1fbc0fc81410305 0x7c416f824083f3 0xc401a81f3048e) (w 0x9cc0ca81970336 0x9f6482820505bf 0x1d8c3ae8755077e 0x23f43b8890b0ed2))) (q (w 0x23ac3c688f50ef6 0x1ebc46e87a10f4a 0x23043dc88cf0f5a 0x229c3eb88b50f86) (q (w 0x222c3fc88990fd6 0x21e442e880f1026 0x219c436881b103a 0x210441988571052) (w 0x209c42c8831108a 0x202c43e881710d6 0x1f9c44e87f5111e 0x1efc45c87d31152)))) (q (q (w 0x1ea446987b7118a 0x23bc43787df11be 0x1e2420384090816 0x10943c8880311ca) (q (w 0x11dc23c847b0efe 0x212418b8411082e 0x9940998837115e 0x1fbc3b78779037a) (w 0xc542e787ed098a 0x874108816902c6 0x4b408a81f9049e 0x6743e681c1037e))) (q (q (w 0xb8c0ca453b8622 0xd4148819b051e 0x90412182470062 0x2414139c273052a) (w 0x1d743aa83bf052b 0x1dec3b887690ec6 0x1ebc3d087a50f1a 0x1f0c48587b90f5a)) (q (w 0x1fac47a87d711fa 0x203446e87ff11d6 0x230c40d88cf0986 0x229c41988b11052) (w 0x216442e8899108a 0x21e4435886d1116 0x215c447886710fa 0x20c44548841113a))))) (q (q (q (w 0x205c46388271166 0x1fec46f880911a6 0x22f447287e711de 0x143c288800f0fbe) (q (w 0x117420384090816 0x1fb42628837084a 0x93c10e82110b9e 0x1e440e181bf025a) (w 0xc5420f87f10836 0x1ea43db87bf0fa6 0x10543bf878910de 0x5a43b787790a76))) (q (w 0x1f3408a81f902c6 0x1fbc4248311033a 0x154e25885528fdf 0x107c2a983130fdd) (q (w 0x1fb4262812d0a76 0x1d32188c3110b9e 0x1fb600f813b028a 0x58c108821d0622) (w 0x178a18ac31503f2 0x1c6c38e87150792 0x1c4438c87230e4a 0x3e407b86f50e0e)))) (q (q (w 0x1d843ad8753098e 0x241a2f1c3150ece 0x1d2c3a183b90776 0x1cc42f1872d0e72) (q (w 0x1cf407b80f901da 0x1d6c3a98749098e 0xc5618a87670ec2 0x130613284c50981) (w 0x1d0c39a874b0e75 0x178e1de83c5098f 0x131e1dd83c3098d 0x17aa483c2850dfd))) (q (q (w 0x180c17f85f9081a 0x11bc30d860f07a2 0x192c31c86410c5a 0x12fc17d82f70c92) (w 0x182c30c86290c6a 0x17742f285f50bfe 0xbf431185d70bb2 0x9440c1822c897f)) (q (w 0x1b5437f86cd050a 0x89c36e86e911da 0x1a8436282370d9e 0x1a4c35186a70d6e) (w 0x1994338867d0d0e 0x1ac435d84bf0cb2 0x5040a281470bde 0x7400f80490096))))))) (q (q (q (q (q (w 0xe0c1c283870006 0xbde36986c705f6 0x7c116811d0375 0x51c0a08183028a) (q (w 0x13060de84c08377 0x189c304861b0c21 0x18c4182863b0876 0xc5c0e283db07be) (w 0xa140dd81790fb2 0x197c37f864f03c2 0x113c22980090c82 0xd4c1aa83570892))) (q (w 0x11c01484c106a2 0x11bc32041f98092 0x18e4400864f0aa6 0x186c0dd862d036a) (q (w 0x1b3430881e104a2 0x1431186090cbe 0xcc420a841b083e 0x7e417c832d065e) (w 0x1240238029003e 0x132c0c188e68623 0x62c0f0825102e6 0xcc42fd865f0d9a)))) (q (q (w 0x17d42f7832b065e 0x23b418885ff0c02 0x1b542ce86dd0dd2 0x1aec36286b10d9e) (q (w 0x1a1c34c86a50d6a 0x199433586710cfa 0x50409d804b003a 0x17942f88147028a) (w 0x19742eb85d90bba 0x1a2c33f86750cd2 0xbdc01086910d3a 0x1b4c36386b90d52))) (q (q (w 0x1174223842491cf 0x1fbe26588108a77 0x19c4333865f03c2 0x1a1c366867d04a2) (w 0x1a9436286990daa 0x1ac409686bb0d6e 0x1a8c29d859d0626 0x154c33d86850d2a)) (q (w 0x1034330846f0cde 0x17ac0c586550c82 0x17cc2fd86450c96 0x18a42ff86010c6a) (w 0x183430d86190c22 0x1431186090c5a 0xcc420a841b083e 0xbe4195832d065e))))) (q (q (q (w 0x7c00e86d30d8e 0x12c02480470052 0x17f40a281410276 0x17642ee85e50be2) (q (w 0x1dc632486390bae 0x7140f087d90fdd 0x18dc33386310cbe 0x191c325812b0caa) (w 0x11242298641001a 0xbfc1a8835306aa 0x12dc1f683f307ee 0x4ec0248029095a))) (q (w 0x189431981450282 0x17d42ff860b0c32 0x17742f2801d0bde 0x1ada3f7c5d70bb2) (q (w 0x1b7435186cf0d8a 0x23b434286e90d2a 0x199c33781f90cf6 0x190432386550cc2) (w 0x19c43f784c106a6 0x1a9434c86870cfa 0x197402480290d76 0x1a2c33f86750cd2)))) (q (q (w 0x1aa401086910d3a 0x186431286330d72 0x17bc2fa85ff0c16 0x17642ee85e5003a) (q (w 0x15a419448ed8bae 0xe3c1fe832307fe 0x17ac1a5c40d0696 0x180c30485f90876) (w 0x189c30d860f0c22 0x113c320864b0c6a 0x1ac42ce84c106a6 0x17bc2fa85ff11da))) (q (q (w 0x179447386590ee2 0x175c34885d90bba 0x11402380490096 0x1b1c00e80210052) (w 0x1bac36f82f70da6 0x1c5c38787010dea 0xbde1e4871d0e42 0x239e1c483f71001)) (q (w 0xc7e18f83850981 0xc12476c3f70265 0x321c7c4ad095e 0x4bc20683170826) (w 0x6ec2fc82270bd6 0x71430787d90c06 0x18dc31386310c36 0xa1432c864b0c6a)))))) (q (q (q (q (w 0xc5418886ff0cd6 0x1b642ce86df0dd6 0x1afc36386b10da6 0xbf436b86cb0d72) (q (w 0x113c224835706a2 0x51c025800908a6 0x18941a980490c82 0x17d42ff860b0c32) (w 0x179417c801d0bde 0x19742eb85d90bba 0xd2c358400d8cd2 0x17e421d86bb0bd6))) (q (w 0x1b4c30186090d8e 0x186c36f860f0c22 0x18d418a86270dd6 0x19643f7864b03f2) (q (w 0x19f433886650cce 0x34354869d0d1a 0x19ec34486990d4a 0x191c32a86610cde) (w 0x189433486330cba 0x182c33f86190cea 0x17d434f85ff0d1e 0x12c2f786910c82)))) (q (q (w 0x8402280470092 0xd4c227834b803a 0x1af435682f905fa 0x40434186d70d96) (q (w 0x17742f285cf079e 0x1bbc37185d70bb2 0xc8e38887050df2 0x1a34332867d0ce1) (w 0x1a443b8869d0cb2 0xffe0108385063e 0x8426087710d21 0xbec25f85ee8653))) (q (q (w 0x19c433286590652 0x1a9434b868d0cfa 0x1b1c1ff86b10d76 0x7c00e85cf0da6) (w 0x6ea1ffc04b0092 0x1b6411386cd04a2 0x1aec35086c7046e 0x1a3434b86a50d56)) (q (w 0x196433286710cfa 0x1ac437f84bf050a 0xe141c380030bde 0x7c00e82fb0706) (w 0x1aae0a3804b0092 0x10342ff85f30bd5 0x154c30d853b0c22 0x190431c846f0c5a))))) (q (q (q (w 0x18d432c864b0c92 0x186433886290cca 0x1824346860d0cfa 0x105420d841f0d3a) (q (w 0x17f42608691065a 0x13142ee85e50be2 0x188c02480470042 0x1afc3584685803e) (w 0xc5434283850d56 0x1b2c1ff86df0dd6 0x175c2ec85cf0dae 0x62c40846ab8096))) (q (q (w 0x197418886010bf6 0x6ec33a82130cd2 0x784128867f0306 0x197c36683150d1e) (w 0xcbc19886eb0d3e 0xc7c36f86910656 0x1ac436986d9070a 0x1aa435c86bf0d8e)) (q (w 0x1b2c35e86ad0d56 0x17742f285f10dae 0x8400e85d70bb2 0x51c0a0813b0096) (w 0xc40bd81728d2b 0x49c366813104a2 0x1b1c0c586d90996 0x1a9430086bb0bf6)))) (q (q (w 0x1a2430d86990c22 0x19bc31c867b0c5a 0x195432c86610c92 0x18d433886450cca) (q (w 0x186434686290cfa 0x18340f0812d0d3a 0x182432f83130d52 0xcbc198841f0d7e) (w 0x1a44358832b065a 0x12e42ce83f70266 0x1b5c3658695095a 0x17742f285f10bfa))) (q (q (w 0x173c26285d70bb2 0x12c0238021003a 0x188c0a281410276 0x191431a4695803e) (w 0x199c30c86550c52 0x19f430486710c1a 0xfdc099868d065a 0x17c42fe86850d3a)) (q (w 0x188c02385dd0bca 0x1a160108691003e 0x190423785530a75 0x18d42f5864b081a) (w 0x18642ff86290be6 0x107c304860d0c22 0xc7c19684150836 0x1aa435f86b10b3a)))))))))) (q (q (q (q (q (q (q (q (w 0x18e4316861b0d0a 0x19d433586590c92 0x1a4434f868f0cfe 0x17c42fe86bd0d5a) (q (w 0x8426285dd0bca 0x188c0258049008e 0x1afc35444c5803e 0xe1425c86b10d56) (w 0x1b2c0258695098a 0x175c2ec85cf0dae 0x23b647684c08d2b 0x40434183230d29))) (q (w 0x1be437786e305ee 0x1c7c38c87110e0a 0x131e1e784c70e56 0x17642ee834b0bc9) (q (w 0xbf41a9844f0bae 0x1ab434a82f505f2 0x1b8c36b86cb0d7a 0x1c4438286f90dde) (w 0x1a0c1a5c7250e32 0x131c07b80fb0e3a 0x1d0c3a587390e5a 0xeee1e483bb079e)))) (q (q (w 0x1a0c39f872d0695 0x3bc07987350e3a 0xf0c1e483bb01da 0xf9a1e7c749079e) (q (w 0x20440958305095e 0x10ec10985eb081a 0x180c30481bb0bf2 0x71430786110fb2) (w 0x18dc31386310c36 0x192c3f781e10c6a 0x199433386590cbe 0x1954346867d0ce2))) (q (q (w 0x18cc35486470d3a 0x186433a8625001a 0x17fc347860b0cfe 0x1a4432085f50d3e) (w 0x11c024813b0bde 0xbe417a801d0042 0xd541a9835105fa 0x24229844f0892)) (q (w 0x17642ee85e50fba 0x1b2c35e86ad0bae 0xe3c1f346d78dae 0x112417e82f905ea) (w 0xbd60048453089e 0x1a0c1de83cb0071 0x3ee07b80fb01da 0x1cfc38e872d0e49))))) (q (q (q (w 0xf2c2f1873501de 0x1c7c3958749078a 0x1d0c1dc871c878b 0x1cb43a587250773) (q (w 0x1cac3a4873f0e76 0xedc01c471f8e3e 0x1c7e38f87350782 0xf1434180f30202) (w 0x104c26440fb81f6 0x17ac20682f507be 0x17e421d859d078b 0x1aec30186090d62))) (q (w 0x186c352860f0c22 0x18d434386270d32 0x1964338864b0cfa 0x114c227866b0cce) (q (w 0x1a2c33f86750012 0x195435c86a90d3a 0x186431286330c8e 0x17942fa85ff0c16) (w 0x103417a46338bba 0x18242fc843b0bd6 0x186c30786110c06 0x196432586350c4e)))) (q (q (w 0x1a1c33e86710cca 0x1b1435a86a50d32 0x1bdc37486dd0d9e 0x204437f812b0e0e) (q (w 0x1f640dd8213050a 0x17fc09d87dd06ae 0x7842ee85e50bea 0x12432086330cbe) (w 0xbf4010869106a6 0x12c17c801d0bde 0x1b7c36986c7008e 0x176438286fb0dd6))) (q (q (w 0x1ac2323c3550bae 0x1aec1ef84c90b3a 0x1a6420686a505ea 0x17e421d86870bd6) (w 0x19c430186090cfa 0x186c332860f0c22 0x18ec32586270cb2 0x60c31881790c6e)) (q (w 0x19743278647038a 0x186433a86250cd2 0x17fc345860b0cfe 0x1a4432085f50d3a) (w 0x12402581470bde 0x1aa400e8021008e 0x1b7c36986c70d72 0x1c4438286fb0dd6)))))) (q (q (q (q (w 0xf3c37880fb0e32 0xd4c1a882fd05f2 0x1f740048453089e 0x175c2ec85dd0bca) (q (w 0x1c7407787428fbb 0xee21e0c3c1076e 0xf0439a80f701da 0x1cb439c873f0e96) (w 0x1cf439887230e4e 0x1b5c3ee47498e92 0x1c2437e86ef0dc6 0x1bc43a4871b0e2a))) (q (w 0x84c40847dd879e 0x7842fd81bb0316 0x1974188865f0c02 0x19ae33a86690cd6) (q (w 0x1a742ce868b0cfe 0x94435486b10306 0x1b3432c86b90d76 0x1b4c36a87710d8e) (w 0x1c1c37d86eb0dbe 0x51c38c87110e0a 0x3ec025813b0282 0xcac19783310d2a)))) (q (q (w 0x1bbc37188ed0056 0x1c6c38a87090dfa 0x1ba437b87dd0e92 0x1ad436286cf0dba) (q (w 0x1bc434386990d4a 0x17942f885cf079e 0xc462eb85d90bba 0x1b1c35d804b0d61) (w 0x1bec37586df0da6 0x3ec38c87110e0a 0x1a9418883850d2a 0x1bbc37186870d32))) (q (q (w 0x1c6c38a87090dfa 0x1f741e786f10e92 0x7c02484be8623 0xbec33286590bde) (w 0xc3c22f44bf803a 0x108c258842b08ae 0x12ec22c442b884a 0x1bea215c42b095e)) (q (w 0x1b7c38886eb0e0a 0x1a5407d87710e32 0x196425f85cf11da 0xc4433e86710cca) (w 0x1c2437e86ef0dc6 0x1bc43a4871b0e2a 0x1a42188c7dd079e 0x241a22cc2fb0042))))) (q (q (q (w 0x89c37b81bb0e0e 0x1b3411b86e904a2 0x1b3c36a86a10dba 0x1adc35d86c50d4e) (q (w 0x1b1c02581470d62 0x1bec37586df0da6 0x1c4434987050d46 0x3ec33e87190d0e) (w 0xc25f86950ce2 0x23b41c18385070e 0x1bf437786e30b9e 0x1d2438d87150e12))) (q (w 0x11643ee83cf0de2 0x3c438f43118622 0x1c7e18880ff01f2 0x178c38e872b0e41) (q (w 0x3fc07c80f10796 0x12432040ff8622 0xd4c334865d0c9e 0x17fc2ce81f881f3) (w 0x17bc02585f50d62 0x17742f2865f00a2 0xbf417c85d70bb2 0x18cc320405186aa)))) (q (q (w 0x11c024804b0bde 0x1a441a982f9003a 0x144319c2fd0042 0x1b7437486f30e06) (q (w 0x1b1433486cf0cba 0x19fc35a86bb0cea 0x1a7434c868b0d4a 0x1ae435480210d22) (w 0x1bac36f86d30d8e 0x1c5c38787010dea 0xbf436b868301fe 0x1bbc3718311020a))) (q (q (w 0x1c6438887050df2 0x1b5e2eb85d90e3e 0x1ac434c83850d21 0x1a8c35a86b70d4a) (w 0x60c33546a38d26 0x1b3434582510cfe 0xcbc198869d0cb2 0x23b434883290656)) (q (w 0x17c42e783850b3a 0x175c2ec85dd0bca 0x50409d8021003a 0x1b1c35c86a9028e) (w 0x89c0dd45f18da6 0x1bfc11b8251050a 0xe1c00186a10d9a 0x1a9c34c86910706))))))) (q (q (q (q (q (w 0x17c435886bb0d4a 0x1b7437486f30e06 0x1a8c36286cf0daa 0x1bac36f86d30d8e) (q (w 0x1c5c38787010dea 0x51c34a868301fe 0x1a4c36b80210096 0x1bbc3718311020a) (w 0x1c6438887050df2 0x1c0437a46938e3e 0x1b7c38b86eb0e1e 0x23b4341877101fe))) (q (w 0x1b8c18881050d2a 0x1c4438286f90dde 0x19642e7871f0e32 0x19c425f86910cca) (q (w 0x8434986870cfa 0x17e421d83c4897f 0x183c30886030c12 0x17fc31a86270c36) (w 0x1fbc32085f50c96 0x113c22980090bde 0x12425f82f906a6 0x17742f2801d008e)))) (q (q (w 0x199432c85d70bb2 0x1a4c343867d0ce2 0x1d9c3b0875b0ea6 0x1de63bc876f0ecf) (q (w 0xf7c17a47838f06 0x15c423f476f87b6 0x15de2bb84888ec3 0x14523adc5730a79) (w 0xb940e8456b8ad6 0xd412b81d704a6 0x6540cc819b0066 0x1ebc3d28271041a))) (q (q (w 0x9c63ef87c90f72 0x14522b9c5730a41 0x146c24481998ada 0x1214181830b0916) (w 0x125c2a7847f0902 0x23d447e890b120a 0x233c45e88dd11d6 0x229c45a88c1118e)) (q (w 0x204c44688031132 0x205c40c88751016 0x20c4427882710ca 0x214c417883b1072) (w 0x21e440a8869104a 0x22743fa8891100a 0x22e43eb88a90fca 0x234c3db88c50f8a))))) (q (q (q (w 0x221443788df0f52 0x8d442e878911de 0x1dfc47282310466 0x7740ef82270816) (q (w 0x21243de816103b6 0x13a40c181bb05ea 0x106425784b509ca 0x114c22481790826) (w 0x1f340a381410276 0x24457844f028a 0x11c2242c7790ece 0x14fc23a853d0ada))) (q (w 0x12042418303060e 0x24142a5849f08fe 0x23d447288fd1216 0x234c46f88e911de) (q (w 0x226c45388b5118e 0x21cc3f388890fbe 0x202c42f87fb1006 0x20e440b884f1012) (w 0x2094418882f104e 0x201442988151076 0x1f8443a87f710c6 0x1efc44f87d3111a)))) (q (q (w 0x1ea445c87b71152 0x1e1c45e886f1196 0x225c0df81c10386 0x93c3ec877b110a) (q (w 0x1dcc0b1824b049a 0x212421c87f10376 0x4c3b782270ed6 0x4bc1ed84ad099e) (w 0x4ec22984490712 0x5143e681470282 0x121400488af089e 0x15c423848738ece))) (q (q (w 0xc1c29f84750a7a 0x145428b85190606 0x242c48285350a8e 0x23bc47a88e511fa) (w 0x234c45e88df11d2 0x1f9c46288cb0fbe 0x203c45487fb1172 0x20a4446881b113e)) (q (w 0x2114431883310ea 0x219c420885510a2 0x224441388791062 0x225c40588a3102e) (w 0x9341278803110a 0x7040e187f70496 0x943f881bb037e 0x51c2248227106e)))))) (q (q (q (q (w 0x10bc45788bb1156 0x2426484d70862 0x114c207848507be 0x1edc3df87d30fc2) (q (w 0x1dec3c3886f0f52 0x4ec1eb876b0ee6 0x1f34439812b0282 0x963b3844f028a) (w 0x123428a857b0911 0x150418183070a2e 0x151c2ac853d0a7e 0x239447e890b120a))) (q (w 0x237c47488ef11ea 0x231446588d3117a 0x224444e88a91172 0x219440e887b1026) (q (w 0x20ec419884d1052 0x209c4288831107e 0x216c43f881710d2 0x7740ef87c5112a) (w 0x21c442e888503b6 0x8cc11a84cb0f7a 0x9409082110462 0x1e1c43787a90f6e)))) (q (q (w 0x1e4426a87730ef6 0x103c21884c90ed6 0x21cc09583d707be 0x22ec45588a1090a) (q (w 0x242298449115e 0x5143e681410276 0x242242c767089e 0xaf404782bf05ae) (w 0x1a0c4788093013e 0x242c48285970a96 0x23d448088e511fa 0x234c46f88e911de))) (q (q (w 0x224444e88a9045e 0x204c41888031206 0x206c40e8827101e 0x2024414868d102e) (w 0x19c43fd88330cfa 0x215c33287e5107e 0x1f1443386590fae 0x1edc43f864b0c62)) (q (w 0x1eac44a86350c76 0x186c3cb88a10c4e 0x22dc30887871156 0x232c3d286090ef6) (w 0x10d421b843b0ee6 0x1dac4248885117a 0x12b426780130ede 0xb4438838907b6))))) (q (q (q (w 0x51c023800906a2 0x17fc22781450f9a 0x17bc2ee85e50bea 0x1ef4141827f05f2) (q (w 0x4ac22987f10892 0x20440c48187030a 0x50400e81a1043a 0x197c09d82130356) (w 0xd542eb85d90c66 0x19d4334865d0c9e 0x1aa434e868b0cfe 0x1b7c36986c70d72))) (q (q (w 0xa1437f83150dd6 0x843488357090a 0xd4c024864105fa 0xa9c03c409f8ece) (w 0x23415e8071058a 0x153c34188f10126 0x23f448589050b2e 0x1f7c47588f51202)) (q (w 0x200c46787eb11ba 0x203440788c10ffe 0x22a440d88b3045e 0x20cc346889d1052) (w 0x240c422867d1122 0x199441888590ce2 0x21f432c882710d6 0x22543258631102e)))) (q (q (w 0x228431a863b1012 0x1f9445586270ff6 0x183c3eb88b70c36 0x234c30187c5118a) (q (w 0x1eac46f85f90f6e 0x1e6447787a50bd6 0x23942038409081a 0x1e4441b8849110a) (w 0x12d427284e905ea 0x193c04f8419095e 0x19fc33a86690cba 0x1aa432f869d0d16))) (q (q (w 0x1b4c36386b90c66 0x62418a86eb0dbe 0x1bfc0958185030e 0xa143de87f11022) (w 0x84c10e827f0506 0xb424281a10356 0x11241ab835506a2 0x84348800908a6)) (q (w 0x51c0a0813b05fa 0x190417c801d0bde 0x5143e683530092 0x1e0c2eb85d9089e) (w 0xc1c19d833686ab 0x17ec286834506e2 0x200c30386090a16 0x203c3098615114a)))))))) (q (q (q (q (q (q (w 0x225c40d861f04d6 0x20a4315885d115a 0x18e4436889d1146 0x3e442b88911066) (q (w 0x19d44208903108a 0x19fc341883110b2 0x1a2c346882710d6 0x225434e881710fa) (w 0x1fec45086a91012 0x1b1c3f288ab0d72 0x231436987d7116e 0x1edc46986df0f8a))) (q (w 0xc543d588df0dd6 0x1bfc3d2888511de 0x61c0c4818b11ca 0x20441418285030a) (q (w 0x89c41b87f10376 0x84348845306ae 0x1f3409d804705fa 0x424086844f028a) (w 0x139c27284af06aa 0x1ef425a884909d2 0x11240a381790306 0x1e443cc840b080e)))) (q (q (w 0x1994338867d0282 0x189c31a864b0cb2 0x17e4301860f0c36 0x106417a840d0bd6) (q (w 0x17bc2eb85d90826 0x12432082f9003a 0x1e92206c78306a6 0x1f243dc87af03d2) (w 0x1fa43f587db0fbe 0x202444f87f9112e 0x209c43a8817111a 0x20ec427883110ca))) (q (q (w 0x21a441788531072 0x224440a8879104a 0x22a43fa889d100a 0x23143eb88b90fca) (w 0x237c3db88d30f8a 0x239443788ef0f52 0x217444281df0f12 0x8cc265877f115e)) (q (w 0x103408e82130462 0x1ef420384090816 0x13a40c182f51092 0x106425a84e509ce) (w 0x2422481790826 0x1f340a381410276 0x1d9c1aa844f028a 0xbb446641798ef2))))) (q (q (q (w 0x9b445c88c511b2 0x228c3d288a9112e 0x1ee444887af113a 0x1f6c43287c910f6) (q (w 0x1fe441d87e9109a 0x206c413880f1062 0x20cc42d8829102e 0x21443db883f0f8a) (w 0x21fc43788690f52 0x22843bd88950f0e 0x221442e88ab0ee6 0x136445d876b1006))) (q (w 0x10bc21884d509ae 0x76c3c883d7085a 0xe2418b8871115e 0x8cc26587bd05d2) (q (w 0x4bc10882130462 0x114c224811d0242 0x51c0a0813b0012 0xd5422781450f9a) (w 0x142a42dc76702f2 0x9ac18388a50a1a 0x217445688970676 0x21a444e88a3066e)))) (q (q (w 0x22442f5834d06e2 0x240c2fc85fb10a6 0x200c30186051076 0x209c40786151062) (q (w 0x205c40d86830c3e 0x2024414868d0c56 0x1fec419867d0c72 0x1f9441f867101f2) (w 0x1f5c42b86650cea 0x1f1443386590cfe 0x1edc43f864b0d16 0x1eac44a86350d3a))) (q (q (w 0x1e5c45086270d52 0x1e1c455861b0d72 0x1dec45b86110d8e 0x232c3d286090da6) (w 0x10e421d86df0ee6 0x212444288bd086a 0x4c3b786eb0ed6 0xf6c25684cd099e)) (q (w 0x62c37f8389062a 0x4ac0c281870312 0x1d3c40887bd050a 0xb40c188710376) (w 0x1a44004844906ae 0x4ec02382fd0042 0xd4c02486410282 0x17fc22781450f9a)))))) (q (q (q (q (w 0x17642ee85e50bea 0xbe400e85ef0bae 0x5e41aa8109021a 0x51c42d82270fe2) (q (w 0x217217cc76708a6 0x1ebc43487a504e6 0x1f0c42087b910a2 0x1f9441387d71062) (w 0x203c40587fb102e 0x20a43f0881b0fee 0x21143df88330fa6 0x219c3d488550f6e))) (q (w 0x22443c3887910de 0x23343b988a30ef6 0x1dac4018885112e 0x10c426a84d709b2) (q (w 0x20dc1eb842d085e 0x22f40098389062e 0x112446288cb11b2 0x5143e681410276) (w 0x1fc40bc8355089e 0x114c0a3885b044e 0x704126824b02c6 0x22ec45587d90386)))) (q (q (w 0x2417c821d115e 0x223443a43178ece 0x2144139c89f10c6 0x20dc26b8841112e) (q (w 0x113c1ef840f0992 0x93442d817908a6 0x22bc18b88b91152 0x7600482f9043a) (w 0x10e44298273112d 0xe24256876f1092 0x114c2278449003a 0x22a41268179028e))) (q (q (w 0x87445783171172 0x7641d800905f2 0x112421884cf0711 0x5e40048453089e) (w 0x219416f885c84e7 0x20bc1028839109e 0x205440c88251026 0x1f4c3f087f7100a)) (q (w 0x1e9444687bf10ea 0x1ea43d7889f0f6e 0x10dc21c886f112e 0x1dbc3c48849086a) (w 0xe243bf84ad099a 0xd540a0813b0892 0x22a4126816302f2 0x87445783171172))))) (q (q (q (w 0x1f5c3e187b90012 0x205c40487fb0fca 0x221400e8831104e 0x1fc417c824b04e6) (q (w 0x114c0a3885b044e 0x1d9c22781450f9a 0x1efc3db40098ef2 0x1f8443787d30f52) (w 0x202c3bd87f70f0e 0x10bc3b588030ee6 0x209c40b800907ae 0x9cc442801d1062))) (q (w 0x58c12587d90382 0x216c11387f105f2 0x5040a281470f9a 0x1d9c22784530276) (q (w 0x13242cd82fe889f 0x104420783df07ae 0x1e92264c44f082a 0x1e5c43787ab031a) (w 0x1dac3b9877b0f0e 0x1ea421683d70256 0x1eac3cc418d8ece 0x4d40ab87910f4a)))) (q (q (w 0x1e0c216840f031a 0x1f143f387d0831b 0x4540ac87bd0fbe 0x4d60c687b707ba) (q (w 0x1fc43ef87f70fc5 0x1f3c208819f037e 0x114e0c687b70f7e 0x201c3f881db1005) (w 0x1f443f087f30fee 0x201422987bd0f8a 0x1edc217841107ba 0x21dc438485b831a))) (q (q (w 0x213c41b885f0422 0x218c41c8853107a 0x217c42642f990ea 0x20dc438883d10ee) (w 0xbe4424820f042e 0x22e446c88c485f3 0x86411e88af119a 0x114c40588028fb3)) (q (w 0x763f682738382 0x21ec40b887102da 0x214c4188863104e 0x4ac41b883d1082) (w 0x2094417842f07be 0x215c234885b102a 0xfdc424887910ce 0x7740c7879e8013))))))) (q (q (q (q (q (w 0x209c40c83179026 0x218c429883b1062 0x484108887110f6 0x22ac45188910012) (q (w 0x6cc09588af1176 0x22a43ec884908d6 0x20bc17c888d113e 0x11a442d8815104a) (w 0x13241fb846d07be 0x22ac451889082f3 0x231443188b710f6 0x233441e88d910a6))) (q (w 0x874140883710e2 0x1f6442481790426 0x2234236889f1152 0x2054412882f05f2) (q (w 0x13241fb846910b6 0x215c42042f987be 0x84c0bf417990ce 0x8ec126812b0356) (w 0x77441d85c6907b 0x484431879f10a6 0x6cc095800910f6 0x2124234885b08d6)))) (q (q (w 0x74a2e3c87107ee 0x9740e8825f05ae 0xb2c14b826d041a 0x93411d84690366) (q (w 0x15bc26e42cb8322 0xc1c29f84e10a7a 0x145428b85190606 0xb2c48285330a8e) (w 0x21743dc87af0f4a 0x1f543ef88690f92 0x20ec3f287e710a6 0x209c40588310fea))) (q (q (w 0x1e1c40c881d10de 0x1f44401881311ca 0x76c0ee81df0ef6 0x1e7c45e87730f8a) (w 0x8c411a876b0f7a 0xf5c09581170242 0x1edc217842d0822 0xf7c23581b3031a)) (q (w 0x934234885b07ba 0x20fc41988290322 0x8ec424886710ae 0xb2e3b384c907ee) (w 0x206440981dd0375 0x20dc4208831104e 0x23d447e890b0596 0x237c46688e911de))))) (q (q (q (w 0x231446588d311b2 0x224444e88a91172 0x21fc43388570b8e 0x22ec45588a1112a) (q (w 0x2124438883d115e 0x225c11d824d0322 0xf7c1fb846d08d6 0xbe4264846910b6) (w 0x4ac0cf817e85f3 0x21fc45088948323 0x5fa41ec8671156 0x20f442b42cb8256))) (q (w 0x77445788471176 0x1fcc16581ab03b6 0x1ef43e287d10fc2 0x103c1ee88710322) (q (w 0x21240c687b70822 0x72165c4c907ee 0x76234842f0256 0x13ec28a857909ed) (w 0x150418183070a2e 0x155c2a3853d0a7e 0x104420783df07ba 0x151e2d784c907ee)))) (q (q (w 0x1ee43d787a50956 0x1f9c43787d10f86 0x203c3bd87fb0f0e 0x1f7c40188bd0ee6) (q (w 0x6fc0e081c30ed6 0x10b41eb812b022a 0x11ac23481b3085e 0x10443f884c908da) (w 0x207440987ed0ece 0x23f440d890b003a 0x20cc47a88e51052 0x237c42288e911de))) (q (q (w 0x232c43588d310b2 0x225445c887d118a 0x227441a88a11152 0x2445d88911156) (w 0x5b410e824f115e 0x4ac41b82cb02d2 0xf7c2358411081e 0xfdc42482f90b5e)) (q (w 0x76c26545af8992 0x23bc47242cb8256 0x234c45e88df0a8e 0x22a445c88c51196) (w 0x77c2e38891113a 0x84417c84c902ce 0x16bc10988af046a 0x202c40e881285f3)))))) (q (q (q (q (w 0x1fc43cf87f7031e 0x4ac165880305f2 0x11ac0d9842f0822 0x1ef43e287d10fc2) (q (w 0x6343db83dd0242 0x215c41f88331052 0x228444a887f10ce 0x84c45788bb1156) (w 0x21242d7821110e2 0x20c2165c4c907ee 0x4f442988271076 0x21ec2e3886302ce))) (q (w 0x171e43883f71092 0x23f448582cb1209 0x234c46f88e911ea 0x227445488b9118a) (q (w 0x1ef43e285c71122 0x6343db83dd0242 0x84c45784c90422 0x76c26542cb8b5e) (w 0x69a09ec1b30256 0x1ee43d787a5041a 0x59c3e4829710de 0x1f9c3f887d50fbe)))) (q (q (w 0x4ac3fa87f70fca 0x11a40d9842d0822 0x1dcc3bd878708da 0x1f443f083d70ed6) (q (w 0x1edc1ee87bd0f8a 0xc5a208c767031a 0x200c208880b103a 0x236446682cb027a) (w 0x227445488b9118a 0x20cc41485c71122 0x21fc4338857107e 0x22ec45588a1112a))) (q (q (w 0x1ef443888af0f8a 0x45c09082110426 0x10bc09588490b5e 0x11ac0d9818d0f6e) (w 0xf7426483f708da 0x8e01188108b5f 0x206440981dd04e6 0x21044188827102e)) (q (w 0x224443d886310a2 0x20dc43888a9113a 0x86409c813f0fb2 0x216c2d7820f042e) (w 0x6cc234846b08da 0x10bc1ef812b0992 0x216c014826490b7 0x205a42dc44f082a))))) (q (q (q (w 0x1d5c40441118222 0x16be43387fb10ae 0x22443e888790fce 0x1ef43ef88350f8a) (q (w 0x8740ce81c70396 0x5b43f8824f049a 0x85c4248211106e 0x20c443c817884e7) (w 0x205c44e88271122 0x1fec45988091152 0x1f7c45e87e7118e 0x1f4c3f681bf0386))) (q (q (w 0x1edc3df82730f9a 0x1e7446f87a911a6 0x23943c8840911de 0x1fc441b84251092) (w 0x12dc287800f079a 0x111c22684510962 0x85c108816d02d2 0x1dfc3c4824f043a)) (q (w 0xf363bc885b02c6 0x215c448887910cd 0x20c44548841113a 0x205c46288271172) (w 0x1fd446f880b11a6 0x200c47287e711de 0x70423b847b0fa6 0x1fb41c488370f9a)))) (q (q (w 0x58c42d83db07d6 0x22bc127821102da 0x6c2139c21d079a 0x13da0bcc0110896) (q (w 0x13ec23f85c78afa 0x150418183070902 0x152c2ab853d0a7e 0x204c434885d059a) (w 0x206c407881d1006 0x215c41f88331052 0x20c441d885310ce 0x21244048817104e))) (q (q (w 0x22744488878859b 0x239447e890b059a 0x233447488ef11ea 0x231c46988d911be) (w 0x227c4538897116a 0x218c43a888d1132 0x209c418883b10a6 0x1fec4548809102e)) (q (w 0x1f9c45e88cb1172 0x1eb43dc87c30fa2 0x1dcc3bd878d0f42 0x4540e081c30ed6) (w 0x22bc127824d0422 0x11ac00984cd043a 0x107c3f8855308da 0x1efc1398179083a))))))))) (q (q (q (q (q (q (q (w 0x1e443ce87a90f6e 0x58c3bf878902d2 0x216c1e682171092 0x113c3b3816d0b9e) (q (w 0x8440b687ed0ef2 0x1fb2139c163043a 0x8440b68163037e 0x111440042cd843a) (w 0x154c0d842cb87c2 0x1f7c234840905fe 0xf3442d82cb04e6 0x9ce22782cd0b9e))) (q (w 0x6f4174812d0fd9 0x9cc1f884170836 0xf340b1821102da 0x9ce22785cf043a) (q (w 0x107c189812d0fd9 0x12b425c83f711da 0x5b40b185cf04e6 0x9ce227821d0422) (w 0x20c44048827102d 0x21443f388410ff6 0x21d43e188630fa2 0x227c3d6888d0f72)))) (q (q (w 0x1e343ef88a90f42 0x23143bd84611172 0x23643b987f10626 0x23343b58791083e) (q (w 0xfcc0998837112e 0x12b426b84d907da 0x8440b681690b36 0x216c0b1877f049a) (w 0x6cc10e83cd115e 0x9cc09b81cb038e 0x2a174c767089e 0x201443c881910ce))) (q (q (w 0x228c40987f71122 0x1f7c44b84370fc6 0x1c2c16588370fe2 0x5b41f0844508c2) (w 0x22ec455824d0422 0x71c10e83cd115e 0x1edc3df87cf0392 0x9cc09b886f0f52)) (q (w 0x216c3bf878902d2 0x85c174884902c6 0x22a23e7c7790ece 0x23143f1c89d1172) (w 0x237c43c88d31122 0x23942e488ef10ce 0x11e423d84251026 0x84441b8389082e))))) (q (q (q (w 0x8741e688af049e 0x1f4417481c90366 0x6743e787bd0f8a 0x4dc43787a90f6e) (q (w 0x1dfc3c4816904e6 0x1de43b3816310b6 0x90417781e48b93 0xcc01a824503d6) (w 0xadc143828b051a 0x171c23842998532 0x15a4185847309fa 0x14bc29085230a4e))) (q (w 0x242c14c89050ab6 0x233447588f511fa 0x233c46a88bd11ba 0x1f7c45a88c1118e) (q (w 0x227c3f588a7112e 0x22343fc88031132 0x21d442e88091016 0x20a44318869103a) (w 0x20fc41d883310a6 0x219c41388571062 0x224440288791032 0x22a43f2889d0fea)))) (q (q (w 0x234c3e4822f0faa 0x23bc3d688df0f72 0x1e4440988e50f42 0x105c23b847908f6) (q (w 0x934108816d02d2 0x8741e688af049e 0x72c0e481c70366 0x1ef410b82e91092) (w 0x4c266819d0f9e 0x1dac3b9877b0f1a 0x9cc09b85c907b6 0x1d9c42d81630efe))) (q (q (w 0x10ac17983fc8397 0x106c476442b889e 0x100421583fd87ea 0x72c22b845b060e) (w 0x1f3c2e483db0966 0xf3413981b305d2 0x23b21e6c44f10b6 0x113c1fa841b1042)) (q (w 0x107413280109043 0x10aa139c44f1042 0x100413983ef07f2 0x20842118427060e) (w 0x22cc00088908847 0x22f443288c710f6 0x213c118823510ba 0x20e44168849044e)))))) (q (q (q (q (w 0x201440a8825105e 0x1f143eb87e50fea 0x1ea446f87b711a6 0x23943c4879d11de) (q (w 0x77c3bf87910f7a 0x6ec0b08167033e 0x143c007840b0f9a 0x154c0088425036a) (w 0x514179882110e2 0x1de41e6885b0846 0x20b442542f3889e 0x14f42b7843c9097))) (q (w 0xc0c183853f0882 0x128423f84810906 0x242c3dd89050a96 0x23bc47a88e511fa) (q (w 0x230c46a88df11d2 0x223444c88a71162 0x217c432887710ba 0x204c4178839109e) (w 0x205440c8803104a 0x1fdc3ef88051016 0x1f143e887e10fce 0x1ea43d787b70f4a)))) (q (q (w 0x61c3bd87870f3a 0x20443c88773030a 0x1ee409d81410ed6 0x202447d87fb0f92) (q (w 0x240c4188827102e 0x22a444e889110f6 0x22f446688d9045e 0xa0414187bd1092) (w 0x6ec0d0821904fe 0x1334009884b0fe2 0x11b41f58011025e 0xbcc226846908d6))) (q (q (w 0x2084211802b028a 0x1d9c1e6887110b6 0x215c3ab880a85e7 0x21fc3f088670fee) (w 0x22843df88950fa6 0x22dc3d588ab0f6e 0x61c46587a51006 0x20dc0bf88bd030a)) (q (w 0x21240dd821304fe 0x4444054757886a 0x21443fb88810223 0x21ec3e988630fc2) (w 0x228c3db88910f7e 0x1e9440188ab0f56 0x225c0c281871176 0x8e411d8023115e))))) (q (q (q (w 0x1f343ab820f0432 0x1dec3c38797028a 0x10d40ba876b0ee6 0x21fc2d747578ece) (q (w 0x22843e988950fce 0x22dc3db88ab0f7e 0x22f43cb88cb0f56 0x1e943ef827f0f12) (w 0x1dfc41b87cd1092 0x4e40ab81590456 0x1d5c0898117026e 0xbc21a81750fe2))) (q (w 0x1de420d83f511da 0x1f8c44843f5889e 0x218c45e887b1196 0x21241138853046a) (q (w 0x209c418883b028e 0x1f843f988071032 0x1ea43db87bf0fa6 0x204c3c4813b10de) (w 0x1dfc3e688af1006 0x6940d581db03ba 0x5d421b83f502c2 0x118c232870b0596)))) (q (q (w 0xf84221844708c2 0x216c179812d07b2 0x1de43b383cd10e2 0x1fd441d811085e7) (q (w 0x1f5c43287e5109a 0x1ee444887c310f6 0x1e8445487ad113a 0x1dec465878d1172) (w 0x8d43b9885d117a 0x4ec113876b0462 0x1e4445788030ece 0x59c0d581db0efe))) (q (q (w 0x1f4c3df411182c2 0x1fdc3d487e10f6e 0x200c3c3880b0f3a 0x20443b981870ef6) (w 0x4ec0a0876b0f22 0x21044188827102e 0x224443d886310a2 0x236411788a9113a)) (q (w 0x84c1408837119a 0x1f3408887f10376 0x514096846308ca 0xfdc09983130056) (w 0x135426c83ed07e6 0x8942cd84ad096e 0xf34438885b05e6 0x144a42dc44f0ece))))))) (q (q (q (q (q (w 0x1fd444a880b10fe 0x1f5c45587e51142 0x1edc46287c5116e 0x200c46f87ab11a6) (q (w 0x6140c388ef0f4a 0x1e6441b817f11ca 0x84c14187bd080e 0xbfc3c887cd1092) (w 0x6ec0c181bd0266 0xa40a08145028e 0x53a44ac44f0f06 0x5dc01181bf0382))) (q (w 0x8641078445082e 0x144e3b38143027e 0x114423b847b1129 0x105c20f84450896) (q (w 0xf34438885b02ee 0x13b42be8488879b 0xc0c18384ef091a 0x156429e853f0a82) (w 0x15cc27645598a92 0xc0c18584ef0a4e 0x140427b84f909fa 0x15dc27645738ab6)))) (q (q (w 0xc0c18784ef0922 0x140427b84f909fe 0xf3444284310abe 0x4fc0a180228aef) (q (w 0x1e7a0a1c2170432 0x123608e82110426 0xb0c0ea457d82fe 0x80c15e81cf0582) (w 0x152434188f1011a 0x152086c10d0b2e 0x7cc30b803100b6 0x1a0c0f888230702))) (q (q (w 0x41c08482cf0402 0x23f4485810d120a 0x23bc47a890111ca 0x8bc46988df11d2) (w 0x227445188a9112e 0x215c433887f111e 0x204c31088311082 0x18bc31888271056)) (q (w 0x18f431f8817103a 0x1fdc3ef864d1016 0x19a43f087e70cba 0x19fc3df86750fa6) (w 0x1a5c3d5868b0f6e 0x1aec3c386a50f2e 0x203c358877b0ff6 0x11402583ff0ee6))))) (q (q (q (w 0x1dac3d28803110a 0x6140c381890316 0x20a440d857d0226 0x1aa442c88451066) (q (w 0x1b1c44186b910d6 0x1b7c45086d31126 0x18b445b86eb1156 0x1bfc30d88cb062a) (w 0xa1431183d1117a 0x8b40d7827f0506 0x10e421b84351092 0x1ff420b87f107d2))) (q (w 0x11942318461063e 0xfc43e6800308ce 0x4b4476848d106e 0x106c20e81751042) (q (w 0x113c3b383f30b9e 0x5141e68871028e 0x58c10e87ec8837 0x4b40a2848d0836) (w 0x5d60ba83f31042 0x1d3410c821d02fd 0x1d360c781c9091a 0x61c0e0801f0276)))) (q (q (w 0x22ac45088928837 0x231443588b71106 0x233442288d910b2 0x1e7c41482811066) (q (w 0x203c125881b10e2 0x4d440188850ff6 0x443f8842f0862 0xbfc221844b08da) (w 0x45408b8129106e 0x9940de8175079a 0x173c47684b91092 0x6bc3f64115889e))) (q (q (w 0x11ec008474d8e9a 0x93c44288e50862 0x220c47788710496 0x22e446288d311be) (w 0x21f4447889d1152 0x2284449812d079a 0x68445788bb1156 0x724090848c835f)) (q (w 0x11a417f4135831e 0x9940ba8129022a 0x6c208ac44f0b9e 0x13da0d8c4690812) (w 0xc2c27c851b0332 0x13b427784f30606 0x153444f88970a02 0x231c45c88bd1152)))))) (q (q (q (q (w 0x23bc46f88d3118a 0x226445388b511ca 0x215c43388791116 0x205c41388311082) (q (w 0x1f4c3f387f51016 0x21bc3d487b70f7e 0x11dc23d87891006 0x13243e6845d0efe) (w 0x1de43b383cd110a 0x10c422580108333 0x93412788850332 0x22bc3ef81bb0496))) (q (w 0x4b40d081bf0386 0xf3442481150e9a 0x4d441b818f0392 0x99447684b90362) (q (w 0x113c0ba85cf037a 0x14642b584f6822b 0x1384181830709f2 0x140c29984dd09be) (w 0x227c4638897117a 0x2174453888b116a 0x218c434888710f6 0x21fc418884110a2)))) (q (q (w 0x227440b888f104e 0x236445488031016 0x23343ec842f08a6 0x112c23683eb1002) (q (w 0x8f411d82390362 0x864457821710e2 0x13da1f5c1c3025a 0x13f428a85758aea) (w 0x149c181830b0a2e 0x22f429585210a46 0x1f6445c855b1196 0x227445188a9112e))) (q (q (w 0x11740a7887f111e 0x6fc0e188ab07d6 0x22bc01188bb025a 0x8ec11e813910e2) (w 0x5d408a82170432 0x12e4132818f0392 0x6f44768135106e 0x45622787670b9e)) (q (w 0x22a444b85730fb1 0x21fc447889d1146 0x217445d88691156 0x8e411d823d115e) (w 0x112c1e688850432 0xb2c0bc840b1002 0x15be2b784ec9177 0xc2c29184f30a42))))) (q (q (q (w 0x145428b851b0606 0x230446a88cd0a56 0x22a411788b30a9a 0x223c46f889d11a6) (q (w 0x219c472887f11de 0x215c13f82810506 0x214445d8849045a 0x205c41388311082) (w 0x1f5c3f287f51016 0x1e943d587b70f8a 0x1ef420387cd1006 0x2214225847708f6))) (q (q (w 0x2004165817910e2 0x4ac0b181850312 0x4d441b81150236 0x6f413288ed0972) (w 0x1e640e485cf079a 0x113c0ba818f0f22 0x15c421e41158f06 0xc1c29f84410a7a)) (q (w 0x13b427784f10606 0x237c47788e50a92 0x229c45888c311aa 0x222c3d288990a12) (w 0x218c3dc887b0f5e 0x21043eb88510f86 0x209c3fd88310fca 0x202c40d8817101e)))) (q (q (w 0x1f8441987f71052 0x1efc42a87d3108a 0x1ea443f87b710ce 0x1e1c44e879d111e) (q (w 0x22f4117877b1152 0x119446c87731006 0x23343b587cd08c6 0x13641f683f70626) (w 0xa0c2678801106e 0x1d3c44281b50502 0x6140c4822d10e2 0x173c1e6811b02c6))) (q (q (w 0x113c3b387f102ea 0x4ec0c188108e9f 0x1d8427b4313828e 0xc0c18784f9090e) (w 0x154427684ef09ea 0x206c280880f1006 0x20cc44f8829112e 0x216443c88451116)) (q (w 0x21f442b886b10ce 0x2274418888f1082 0x22cc40b88a9104e 0x234c3fd88c71012) (w 0x23bc3ef88df0fce 0x22f447287d30812 0x3c3e684251092 0x239c22684b70a1e)))))))) (q (q (q (q (q (q (w 0x4b40e184cf106e 0x93c16687ed110a 0xc4c10e824b049a 0x21bc3d487b70f7e) (q (w 0x4d43a7877f0f12 0x7c010813b028e 0xac20a841f0fe2 0x63c3c8841b022a) (w 0x1d9c0ba83cd0392 0x21ac42c41c98ef2 0x20cc447884510fa 0x20744548829113a))) (q (w 0x1fec46388091166 0x1f7c46f87e711a6 0x23943e9840911de 0x1f342128849117a) (q (w 0x12dc287800f0f7e 0x20dc47387b7089a 0x221443784cf0f52 0x1dfc125824f0f12) (w 0x4b40df81c30306 0x4ec1e6811b0242 0x1d9c0a381450282 0x58c0dd41838ef2)))) (q (q (w 0x5040a2848d0fda 0x20440c3874e884b 0x20462468425043a 0x5140a387910306) (q (w 0x7c010813b0282 0xac20a841f0fe2 0x224c441418382ea 0x22ac42c88a110d6) (w 0x231441988b7108a 0x237c40e88d31052 0x23943fa88ef1016 0x6ec3eb82830fca))) (q (q (w 0x21240a2874f8f9a 0x20c442088511176 0x1fcc4038819104e 0x1edc3e287d10fc2) (w 0x1e9440187990f56 0x62441b879110e2 0x57c0b18185030e 0x11ec23b844b023a)) (q (w 0x6f40bc84071002 0x9940ba82cb0f7a 0x173c0c188ed0972 0x132a08ec783089e) (w 0x724409811d028a 0x724409811d02fe 0x1fb610e87ec8997 0x204c08e84cb0422))))) (q (q (q (w 0x83c0a144cb8392 0x5e4094811d0996 0x9940ba82cb037a 0x204c0c188ed0972) (q (w 0x47622785cf0392 0x21b4424823910b9 0x20cc422885510b2 0x1fd4405881d1052) (w 0x1edc3df87d30fce 0x21ac3c4879d0f52 0x1f343ef88030f22 0x5040d7877f106e))) (q (w 0x4840ce81bf0382 0x11dc205811d0236 0x200416581790896 0x99447684b90362) (q (w 0x7244098183037a 0x113c3bc81750b9e 0x7041f5819082f3 0x8cc41b824b0992) (w 0x6461e68431110a 0x8a1f5c12b02fd 0xfac10c8139027e 0x6cc119824b0322)))) (q (q (w 0x4ac21884c9110a 0x99447684b902f2 0x7244098183037a 0x113c0ba85cf079a) (q (w 0x105413284c88393 0x22a40034265889e 0x231c3df88b30fa6 0x237c3d488d30f6e) (w 0x23bc3ef88bd10de 0xb340e18789112e 0x21242bb88e50f9a 0x514212877f106e))) (q (q (w 0x93412781290812 0x5a410882170496 0x3c0dd853b02c6 0x6d425884b70a1e) (w 0x11e43f885a902ea 0x173c0e4846b04ca 0x20422d4c7790ece 0x51c1c48791025a)) (q (w 0x8409d8141028a 0x5d40158553003e 0x724235826508f2 0x7e22785a90b9e) (w 0x7c0de813308b9 0x72423584790b52 0x72622781750b9e 0x23f43ef890b0f61)))))) (q (q (q (q (w 0x23ac3fc88f50fd6 0x233c40d88dd101e 0x22cc41988c11052 0x216442e88a9108a) (q (w 0x223c435886d113a 0x219c449887f1106 0x210445588571142 0x209c4628831116e) (w 0x202c46f881711a6 0x1f9447287f511de 0x1d3c3eb82831026 0x1f140a287cd045a))) (q (w 0x200c3cc87ab0f6e 0x6140c387910f4a 0x20dc099884902be 0x1e0c22785cf037a) (q (w 0x7240ba887102fe 0x1e0c0b187ec8f07 0x84410981ba8f07 0x101c09481b10f06) (w 0x11ec23c84770816 0x1ef417f81bd08ba 0x9940ba81330596 0xb2e0a3844f0b9e)))) (q (q (w 0xab40ca82e70551 0x7d40188033032e 0x1e9410281f103e6 0x1ee448287af0592) (q (w 0x1f5c47e87c31216 0x1fe447487eb11ea 0x234c407881311be 0x20a4462881b103a) (w 0x211445488331172 0x21b44478855113a 0x21c442e884310fe 0x72410b82390a26))) (q (q (w 0x1fd4405847b08f2 0x1edc3df87d30fce 0x242c13e42178f52 0x1ebc47a87a511fa) (w 0x1f0c46e87b911d6 0x23043eb88e5119e 0x6ec45a87eb049e 0x203c40988a70ff2)) (q (w 0x222c40d881d1132 0x20cc43c885d1052 0x215c422886710da 0x210410b884910b2) (w 0x202c40b88271062 0x1efc3e987e70fea 0x1e2443787a90f6e 0x22bc3ef880310d6))))) (q (q (q (w 0x6bc3bf88370f9a 0x6840df81c10282 0xb2c08d8121033a 0x102c23b847908f6) (q (w 0x6c422e8129080e 0x6f4476813305fe 0x173c13281c902ea 0x6f622787790ece) (w 0xdc12f81d907c9 0x90412182490062 0x242c482829d04d6 0x237c47488f511fa))) (q (q (w 0x229c45888c311aa 0x21ec42e888b1132 0x1f9c43188690fbe 0x21043fd885109a2) (w 0x209c40d8831101e 0x202c41988171052 0x1f8442a87f7108a 0x1efc43f87d310ce)) (q (w 0x1ea444e87b7111e 0x200c117879d1152 0x1dec0c388d90f0e 0x21c418988bd119a) (w 0x9fc14082830ee6 0x10943b58837043a 0x13643c887cd091a 0x118c232870b09aa)))) (q (q (w 0x51c09683d908c2 0x117409d8141028a 0x107c2a987f10712 0x173c13281bd0056) (q (w 0x113c3b381c902ea 0x442678884837b 0x5fc1e6812b0312 0xfdc0ba84430896) (w 0x874212417f837a 0x20042188884843b 0x20061e6812f0466 0x200410e882d02fd))) (q (q (w 0x5d40de83f70896 0x8740d081ba843b 0x10c42678010843b 0x112c10e824b110a) (w 0xf340de83f70886 0x242c14a41bd82ea 0x1e9447588f511fa 0x233c26187af11ba)) (q (w 0x22c43e188c30f72 0x22643f588a70fae 0x2174406888b0ffe 0x219c436881b10f2) (w 0x210441988571052 0x209c42c8831108a 0x202443e881710d6 0x1f9c44e87fb111e))))))) (q (q (q (q (q (w 0x1efc45987d31152 0x1ea446987b7118e 0x1e24477886f11be 0x20dc47287df117a) (q (w 0x1f3442481c30efe 0xb3420384090816 0x10940b18211049e 0x4ec0a08145028e) (w 0x9943f881bb0a76 0x12dc2878511001e 0x6d422684510962 0x173c0ba81c9037a))) (q (w 0x6522e7c7670ef2 0xa2c0cd828705ce 0x7540eb8033006a 0x584106829b03a2) (q (w 0x6ac0d2819f02ce 0x83620484070252 0x120427f857508fd 0x122c2488303061e) (w 0x241424b855f0912 0x1ee43d787a5041a 0x1fac3ed87df0f92 0x204c3fc88030fd2)))) (q (q (w 0x206448588091016 0x23d441388fd102e 0x225c42088eb1062 0x22f444f885111ba) (q (w 0x230c454886911a2 0x22c4459887f117e 0x229c460888f1116 0x130c466883510f6) (w 0x8f4479885d110e 0x20dc11382390476 0x21c40ee81db0356 0x2394288850f02da))) (q (q (w 0x102420381df001e 0x1f943fa88050816 0x1ea43db87c50fae 0x59c3bf878910de) (w 0x12dc410853b0252 0x1ef40b081770962 0x11343e6819f088e 0x1de43b385cf034a)) (q (w 0x13d42b78488906f 0x121c181830f0916 0x125c2a8847f0902 0x204c1e68233110a) (w 0x200c0ee88051032 0x20c441388171016 0x21fc43488531076 0x22cc454889d111e))))) (q (q (q (w 0x143c11a88bd118e 0x239447788df11a6 0x5b443881df001e 0x2124205823110ba) (q (w 0x1f943fa8837041e 0x1ea43db87c50fae 0x59c3bf878910de 0x12dc410853b0252) (w 0x1ef40b081770962 0x11343e6819f088e 0x1d9c2e781db034a 0x1ebc3d282610ef2))) (q (w 0x1f6c3ef87c90f72 0x20243fc87e90fd6 0x209c47e88171216 0x20ec475883111ea) (q (w 0x233c261885311ba 0x22c443f88c310d2 0x226444e88a7111e 0x21ec459888b1152) (w 0x22f44278865118e 0x8c411a884910ba 0x20bc41c8837041e 0x1fd44028815104a)))) (q (q (w 0x1edc3e287d70fca 0x102c3c4886f0f52 0x1dfc09484070812 0x5dc0b381610a76) (q (w 0x12c40b688710356 0x12dc41085110a1e 0x1f340cf84470f7a 0x237c46981a5089a) (w 0x77c00788e511de 0x3e3bc87670b9e 0x1134007802904c9 0x15043ad84dc889b))) (q (q (w 0x13ec181830709be 0x23942ab84f709f2 0x217447788970a06 0x22a443488df113e) (w 0x8f43ec884311b6 0x59c0b082390476 0x11b41ef81df0356 0x103c0bb884710a2)) (q (w 0x1fcc3a0888b07ee 0x1edc3e287d10fc2 0x67c1ee87bd031a 0x774235881303b6) (w 0xf3421888850466 0x1dcc3bd878702da 0xfe4476813b0ed6 0x173c20a844d0992)))))) (q (q (q (q (w 0x1056227876707ae 0x1f9c48287d504e1 0x23f43fa890b0fca 0x23a440e88f51016) (q (w 0x236c41988df1052 0x8ec11e841511c6 0x1e1c43782270472 0x4ec3b587730ef6) (w 0x8cc3e288130fa2 0x1edc1fb846908d6 0x13243de8803110a 0x10b42178431031a))) (q (w 0xf341eb83dd07be 0x5dc0b6816702c2 0x76c0d581a5033e 0x11342e781df03ba) (q (w 0x113c1fe43d78ece 0x173c416822687fb 0x23d416387a487bb 0x237c3dc88e90f5e) (w 0x1f5c3ef88d30f86 0x22d43f287e7118e 0x202c45388970fea 0x222c40e8899113e)))) (q (q (w 0x218c419887b1052 0x20ec42b8853107e 0x209c43f883110ce 0x201c44e8819111e) (q (w 0x1f8445c87f31152 0x200c45e87d31196 0x118c23287cd1026 0x10d421b843908c2) (w 0x2004424842307e2 0x67c0bb82fb0972 0x21c40ee81db034a 0x6ac22688af02da))) (q (q (w 0x1edc3df8235041e 0xf7408b886f0f52 0xf5c3bf878902ce 0x1de43b385cf02c2) (w 0x23f4485826285f7 0x237c46688e911ea 0x22d446388d311b2 0x226444f88a7112e)) (q (w 0x1f7c432887b1116 0x1fe441d87eb109a 0x206c413880f1062 0x20cc4058829102e) (w 0x21443f2883f0fea 0x21fc3e188690fae 0x22743d6888f0f72 0x22e43c688a90f42))))) (q (q (q (w 0x22f43b988cb0ef6 0x21743b587cd1006 0xfdc230846308ca 0x135426b84d907da) (q (w 0xff43c8880111ce 0x83c118823505f6 0x59c1ee8117025e 0x76c0d2819f02ee) (w 0x1134457816d10e2 0x5841eb877f0356 0x23920cfc7670b9e 0x234c46f88ef0ab2))) (q (q (w 0x226445388b5118e 0x2134432887b1116 0x209c40988311076 0x202c4148817103a) (w 0x1f9441f87f51066 0x1f0c43487d710a2 0x1eb444787b910fe 0x1e3445487a1113a)) (q (w 0x1dcc465877b1172 0x1dac3e68803117a 0xfdc231846510ba 0x200447384d507da) (w 0x6940bb81670f22 0x21c40ef81dd03b6 0x6ac22688af02da 0x173c0b083d70efe)))) (q (q (w 0x8c40978117033e 0xf341198885046a 0x15b426e47918ece 0xc1c29f84e10a7a) (q (w 0x13b427784f10606 0x237c47788e50a92 0x229c45a88c711a6 0x217444585071132) (w 0x214c431886910f6 0x223c418887f1076 0x22a440c889d104e 0x232c3f988b9100e))) (q (q (w 0x1f4c40188bd0fc2 0x2124409846308ca 0x10dc1f488210f9a 0x1efc3c883f107e6) (w 0x21bc44287a90f6e 0x83c1188233046a 0x59c1e68117025e 0x7740ed81a502ee)) (q (w 0x22bc0b6887103be 0x1dfc3c481ab089a 0x67c2e7816107ae 0x89a3bcc7790ece) (w 0x173e2e78779105a 0x12d42e74005800a 0x12d422784bc896b 0x1485cf000a)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 144 := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 144 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
end VSplitB

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27B (f : Nat → Bool) (h : Replay.Sat f 144)
    (b2 : f 2 = false)
    (b3 : f 3 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 144 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (144 : Nat).testBit z.val → z.val=4 ∨ z.val=7 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b2,b3] at ok

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem V36Whole.caseB : V36Whole.H2 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplitB.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
  have b2 : total l z d 2 = false := by
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j0.mp (eq.mp a))
  have b3 : total l z d 3 = true := by
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  exact block27B (total l z d) result b2 b3


namespace VSplitC
open Replay
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
def s0 := a0
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (q (q (q (q (w 0x5e00080170005 0x6600080190005 0x6e000801b0005 0xb6000802d0005) (q (w 0xbe000802f0005 0xf6000803d0021 0xfe000803f0021 0x10600080410021) (w 0x10e00080430021 0x4400281110011 0x4408b80128223 0x4408c8012822f))) (q (q (w 0x4408f80128233 0x440918012823f 0x4409280128247 0x440948012824b) (w 0x4409580128253 0x4409780128257 0x5260888148825f 0x1a0abc1570021)) (q (w 0x1a0b0c00502c2 0x1a0b1c00502c6 0x1a0b3c00502ce 0x1a0b4c00502d2) (w 0x1a0b6c00502da 0x5ca0b8c00502e2 0x1a0b9c0050222 0x1a0bac00502ea)))) (q (q (w 0x1a0bbc00502ee 0x120bcc00502f2 0x63c002418d831a 0x6460c88004831f) (q (w 0x2a0c9c1930009 0x2a0cec009033a 0x2a0cfc009033e 0x2a0d0c0090342) (w 0x2a0d2c009034a 0x2a0d3c009034e 0x6c20d5c0090356 0x2a0d8c0090222))) (q (q (w 0x2a0d9c0090366 0x420dac009036a 0x220dfc009037e 0x72400441c7838e) (w 0x72e0e580088393 0x120e6c1cd0011 0x120edc00903b6 0x120eec00903ba)) (q (w 0x120efc00903be 0x3a0f0c00903c2 0x3a107c00d041e 0x3a108c00d0422) (w 0x3a109c00d0426 0x3a10bc00d042e 0x3a10cc00d0432 0x88a10ec00d043a))))) (q (q (q (w 0x3a111c00d0222 0x42112c00d044a 0x42118c00d0462 0x42119c00d0466) (q (w 0x3211ac00d046a 0x8ec00642398472 0x8f611e800c8477 0x1211fc23f0019) (w 0x12125c00d0496 0x12126c00d049a 0x12127c00d049e 0x22128c00d04a2))) (q (q (w 0x2213fc00d04fe 0x22140c00d0502 0x22141c00d0506 0xa142c00d050a) (w 0xbcc00042f185e2 0xbd400042f38006 0xbdc00042f58006 0xbe400042f78006)) (q (w 0xbec00042f98006 0xbf400042fb8006 0xbfc00142fd8006 0xc6618c800285ff) (w 0xa18dc31b0005 0xc7c001431d863a 0xc1958006863f 0xc19680068657)))) (q (q (w 0xc1978006865b 0xc1988006865f 0xc1a8800a8663 0xc1a9800a86a3) (q (w 0xc1aa800a86a7 0xc1ab800a86ab 0xc1c1800e86af 0xc1c2800e8707) (w 0xc1c3800e870b 0xc1c4800e870f 0x1c1ea800a8007 0xf5c00843d58026))) (q (q (w 0xf6400843d78026 0xf6c00843d98026 0xf7400843db8026 0xf7c00843dd8026) (w 0xf8400843df8026 0xf541f143e18026 0xf541fe43e38026 0x101e203801287fb)) (q (w 0x4a204c4090025 0x1034009440b8816 0x1c2078004881b 0x1c2088004881f) (w 0x1c20980048823 0x1c20a80048827 0x1c20b8004882b 0x1c20c8004882f)))))) (q (q (q (q (w 0x1c20d80048833 0x1c20e80048837 0x1c20f8004883b 0x1c2108004883f) (q (w 0x1c1ea8422800b 0x1c21680128847 0x1c2178012885b 0x1c2188012885f) (w 0x1c21980128863 0x10d621a80068867 0x1a21bc437000d 0x110c00444398872))) (q (q (w 0x111400444438016 0x111c00444458016 0x112400444478016 0x112c00444498016) (w 0x1134004444b8016 0x113c004444d8016 0x1144004444f8016 0x114c00444518016)) (q (w 0x115400444538016 0xf5422b40098016 0x118400944578016 0x118c00944618016) (w 0x119400944638016 0x119c00944658016 0x11a400544678016 0x11ae235800a88d3)))) (q (q (w 0x1a236c46d0015 0x1a23bc00b08ee 0x1a23cc00b08f2 0x3223dc00b08f6) (q (w 0x32256c00f095a 0x32257c00f095e 0x32258c00f0962 0x32259c00f0966) (w 0x3225ac00f096a 0x3225bc00f096e 0x3225cc00f0972 0x3225dc00f0976))) (q (q (w 0x3225ec00f097a 0x130225fc00f097e 0x4a260c00f07aa 0x4a266c00f099a) (w 0x4a267c00f099e 0x4a268c00f09a2 0x3a269c00f09a6 0x135c00744d589aa)) (q (w 0x136626c800e89af 0x1a271c4e3001d 0x1a272c00f09ca 0x1a273c00f09ce) (w 0x2a274c00f09d2 0x2a287c00f0a1e 0x2a288c00f0a22 0x171a007c00f0a26))))) (q (q (q (w 0x16642e345978b2e 0x17262e485c68b33 0x16742e4459b8b36 0x4441ea87568b93) (q (w 0x4423adc75b0223 0x242c483475d8eba 0x23de47b8901120f 0x235c470c8e111da) (w 0x131a464c8c911af 0x108c26084290a76 0x108a29dc2f905fa 0xbdc17d83fd07ae))) (q (q (w 0x100421484c90982 0x117c183830b061e 0x13262e4845b08ba 0x130420085530989) (w 0xbd417e84c587fa 0x13241eb83dd08ae 0xbec26248ed8b92 0x1302262c5c905e6)) (q (w 0x131c480c3fd05ee 0x10a4183830b0802 0xf642628423084e 0x1324476853b08ae) (w 0x1c8438e44c98b92 0x1bc438783c90e2e 0x1c1c37986f70e06 0x166438f87190e22)))) (q (q (w 0x104318453b8b2e 0xbf431186290c76 0x8ba262c60b0c32 0x60e0c182230072) (q (w 0x22e445e827f115d 0x8be45988c5118e 0x16e62dc85b70a3d 0x1c943a587390e59) (w 0xedc28fc71d0e86 0x166408180f50782 0xee438e45b78b2e 0x1d2c39687430e4a))) (q (q (w 0x16dc39a873b0e7e 0x1cac07a80fd0206 0x165c2cc87490e3e 0x1c2c37d86f08b6f) (w 0x1c7438a80ff0073 0x1cb439187250e36 0xf341e887350e7e 0x1c1c3888719078e)) (q (w 0x131e2cc85970dea 0x1bec38d87150e15 0x44638e86f10e4e 0x1d0c39880ef01e2) (w 0x131c39a874f0e82 0xf341e383bf0e9a 0x1d362cc859707a2 0x1c5439887270e35))))))) (q (q (q (q (q (w 0x1bec3a7870b0e7a 0x3b438e86f10e86 0xf443a680f701f2 0x16642cb83bf079a) (q (w 0xf362b483e4877f 0x173422b83e308b2 0x8b413e81bc88b3 0x9fc116c2230362) (w 0xb0c0a941bd846a 0x4640b9814902fa 0x1bc20bec59b002e 0xedc37d874301e2))) (q (q (w 0x1d2c39a870b0786 0x1c6c39c873f0e2a 0x1c6439287270e5a 0x1cc437a87070e22) (w 0x16642cb87490e7a 0x1e343d4879a8e9b 0x1efc263c77b0f6e 0x1f8c3b387cf0ee6)) (q (w 0x202c3ad87f70ec2 0xadc2db88030ea6 0x1c5438586fa8b6f 0xeec3a0c71b0de2) (w 0x1d2c39687430e46 0x1c7c395873b0e7e 0x1bd438387110e32 0x16643a480ef01fe)))) (q (q (w 0x1c8c38d47578b2e 0x1c2c39c87150e5a 0x1bc43a186fb0e96 0x1d5c39a83c3076e) (q (w 0x165c2cc80ef01fe 0x1c2e12688968eaf 0x138c26488710872 0xaec159888511ca) (w 0x20a440e880b1006 0x21ac42c88451066 0x223c448887d10fe 0x22a426c889d113e))) (q (q (w 0x234c46a822f119a 0x222c47488eb11be 0x210442b886710f2 0x201440c88271062) (w 0xaee2e488cf11ba 0x223c43888a30e15 0x2164435887d1106 0x20744148833108a)) (q (w 0x1f443f387fb1012 0x1ee420c84390f86 0x1e7c3d187ad0f22 0x1f543e387bb0f62) (w 0x208440687ff0fd6 0x216c4238835105a 0x2284449888110de 0x60c0b948818b92))))) (q (q (q (w 0x49408f801b002e 0x172409e81a70286 0x10e426441838b36 0x111422183e109ae) (q (w 0x1d02437c5c9088e 0x1cb43a1872301e2 0x1cd439d873f0e96 0x1c741e483b90782) (w 0x1cac3a4874d0eae 0x1c1c38887190e3e 0x1d362cc85970dea 0x10dc46684d90991))) (q (q (w 0xaec46f881311aa 0x241215dc5c911d2 0x1d5440183bf056e 0x1d8c3fd875d101e) (w 0x1dd43e887690fce 0x1e3c3dc877d0f86 0x1ec43d087a30f5a 0x1fac3ea87c70f76)) (q (w 0x1d723abc80d0ffe 0xefc3b487550ec6 0x1d063be89050eea 0x220440e878f0b6e) (w 0x1d5c3c884371026 0xaec47a88fd1212 0x1bd438387110e32 0x1efc3e787e30fee)))) (q (q (w 0x206c3cd87a90f6e 0x209a15dc90b0b92 0x205c2dbc8411062 0x218c404885110b7) (q (w 0x221c3f388750ff6 0x229c3e1889b0fa2 0x231c3d688b50f72 0x23343c888d90f42) (w 0x172447084d907e6 0x209c40c48478b36 0xace40988310e17 0x132442b84371082))) (q (q (w 0x21e443388471092 0x22e4454889f1116 0x1f8c3fb88051196 0x1ea43db87bf0f9e) (w 0x138e46b85c90f36 0xa340ca82eb050d 0x7ac01980350332 0x167610581e503d2)) (q (w 0x23d447e8909120a 0x8bc46988df11d2 0xefc3d2889f1152 0x21e43aa87af1116) (w 0x1f0c433875d0f72 0x1da43e888570ec6 0x20c43ba87e71082 0x209c3be87fb1006)))))) (q (q (q (q (w 0x20643c788091016 0x10dc4098881103a 0x48c08f8119086a 0x1f8c3fb8805024a) (q (w 0x1ea43db87bf0f9e 0x216442288331052 0x228c447887d10d6 0x165c45788bb1156) (w 0x220646485c91216 0x205c2e3c8570b6d 0x1fec43c880910ce 0x1f4444f87e71116))) (q (q (w 0x1ee411787c31152 0x1e8446687ad11b2 0x2204264879109b2 0x229c45a88c10576) (w 0x21d441488871136 0x214c42288631066 0x223c43e886b10b2 0x22bc45d88ab1146)) (q (w 0x2054412882f107a 0x1f3c3f187f7100a 0x1e6c3d487b70f7e 0x238409288370fe2) (w 0x79215dc8c90b92 0x9140f5824105de 0xa2c1468033006a 0x241414c8881850e)))) (q (q (w 0x24243aa8757077e 0x23d43b188fd0eba 0x237c3ba88e90ed2 0x23043c788d50efa) (q (w 0x229c3d888b50f46 0x221c3e3889b0f76 0x1fac43a885d0faa 0x1ffc401886310d2) (w 0x2104406880f10a2 0x209c41488311036 0x202442288171066 0x1f9c43387fb10aa))) (q (q (w 0x1f0c44587d110f2 0x1eb445487b9113e 0x1e4446c87a1045e 0x135426c83f3119a) (w 0x138c45e82bb1092 0x5e4126886f112e 0x4f445787df0306 0x69c0e381c90396)) (q (w 0x111c22181230286 0x1dac232846308c2 0xf743bf811907b2 0x4941f08837023e) (w 0x242c2cb84450fe2 0xaee2cd85c911c2 0x5c0a4821702e5 0xcc0a9811f0232))))) (q (q (q (w 0x6ec01a817f0372 0x5a40de41bb8b36 0x9fc0d881bb027e 0x166c091801b0032) (q (w 0x64116427f8b92 0x4fc09281230036 0x8b62cd85c902d2 0x222c11788a9113d) (w 0x225c466887b11b2 0x12d426b84d910e2 0x17244708465088e 0x234c11788a882ff))) (q (q (w 0x23bc44588df113e 0x219c44b88e510f2 0x132442b84e709d2 0x2144431817f1092) (w 0x111c222844307c2 0x7920dcc8f708ca 0x242448282070572 0x223447a888511fa)) (q (w 0x22a446e889f11d6 0x234c461822f119e 0x23bc45388df1162 0x13a444b88e51136) (w 0x221c26484e509ce 0x48c08f887502fe 0x111c222844307c2 0x23dc485846508c6)))) (q (q (q (w 0x794173824082e7 0xcc01b81e90492 0xa740e881d503b2 0x23f44848905040e) (w 0x237c474875791ea 0x229c45888c311aa 0x2334432889b10ba 0x135426c817f110e)) (q (w 0x46443884c910ee 0xf840928123023e 0x118422384450886 0x9fc45e885f08c6) (w 0x1724485859708ca 0x744175825282ff 0x241410382b90017 0x23ac47a88fd1212))) (q (q (w 0x230c44288cf11ba 0x96c44f88b1111a 0xdc45488a703aa 0x7b4117889b0066) (w 0x5cc469888703d2 0x23bc43188df10ea 0x13a442488e510a6 0x4640bf84b509ca)) (q (w 0x111c0928123023e 0x9fc45e884d08c2 0x23dc485859708ca 0x21be273886e82ff) (w 0x8ec126819102f9 0x5f20b9c59b023e 0x6ec0d88219043a 0x6ee091811f0032)))))))) (q (q (q (q (q (q (w 0x1d8c3be87750ed1 0x1d543cf875d0f1e 0x5fc3dc83bf0f5a 0x1f9c3eb87df0f86) (q (w 0x202c3fd88030fca 0x20c441388171012 0xa0414181b91082 0x4fc0a58169045a) (w 0x21bc0b988970376 0x2054412882f107a 0x1f4c3f087f7100a 0x1edc3df82bb0f9a))) (q (q (w 0x1dec3c6879b0f52 0x1dfc41b87f10ee6 0x111423084630ed6 0xf641ee83e10886) (w 0x1724092811f0232 0x1dd43b542bb8b36 0x1e943c784070efa 0x17243d687af0f3e)) (q (w 0xff425a84228363 0xbe418183ff084a 0xf8c22c83e505ea 0x22da289c5cd0b92) (w 0x228c46c88ab118a 0x21fc26c888f119a 0x172447088710992 0x4e45b88aa800f)))) (q (q (w 0x234c44788c51146 0x23bc43588df10fa 0x13a442488e510b2 0x21544338007096a) (q (w 0x10b43bf400d91ee 0x4643d781b10f4a 0x206c40641b1823e 0x1fa441987ff1052) (w 0x1f3400687db108a 0x21ac447887c88ab 0x211445588591146 0x20a44628833116e))) (q (q (w 0x204c466881d11b2 0xfdc235846d1092 0x10862cd85c911c2 0x21fc45588a3111d) (w 0x215c4658867116e 0x13444248871117a 0x108422a84ad095e 0x205c41388311082)) (q (w 0x1f943f887fb1012 0x219a210c8d70faa 0x2114447885510fe 0x20a445588331146) (w 0x2024462881d116e 0x1fa446f87f911a6 0x204c47287db11de 0x11e423d88710f9a))))) (q (q (q (w 0x23dc210841d0896 0x1fc43ff87e88843 0x1f3423d80118fb6 0x2334477846d11ca) (q (w 0x172446988d911be 0x1fc21c4c8e111ee 0x204c3fd800188f2 0x209c40b88191012) (w 0x218c429883b1062 0x22a444f888b10f6 0x206c4068389045e 0x215c41f88331052))) (q (q (w 0x228c447887f10ce 0x22f446588b71156 0x12bc268884910e2 0x20142108837095a) (w 0x235c3ea87e50fea 0x1f943eb87cc8843 0x204c3fd846b11f3 0x4f440b88191012)) (q (w 0x1f843fb8805031e 0x23c62cd85c90fa2 0x20dc43d84af10e1 0x215c429884110c6) (w 0x238e43c88671076 0x10b425683f70a25 0x236e2cd85c9080e 0x21c447784e911c9)))) (q (q (w 0x219c46a887f11be 0x21042368857119a 0x8bc26888370a26 0x22dc45588a3111e) (q (w 0x22a445988c1118a 0x23dc471888b113e 0x227c44548ad8b92 0x8bc47188a9114b) (w 0x218625684d11092 0x212e1fd84b905fd 0x215c18188490602 0x20dc1f1884107ca))) (q (q (w 0x223c43f886710c2 0x209c45588311146 0x20144628819116e 0x1f9446f87f511a6) (w 0x204c47287d711de 0x11e423d88710f9a 0x107420f844b08a6 0x166c2e483d50b9a)) (q (w 0xdc12d47c191ee 0xb7416dc2db04a6 0x204c2b188fb05a2 0x9bc4198829103a) (w 0x21a442b885d107e 0x224443f888510ce 0x22dc45588a3111e 0x1fec46580f51012)))))) (q (q (q (q (w 0x21c43f288bd120a 0x133426784d11212 0x23f448184e90fae 0x23d447287cd0a26) (q (w 0x233447488ef08da 0x214c46988d911be 0x20c441d88ad11c6 0x236c4788849104e) (w 0x1d541df87c10fe2 0x10b420387630eba 0x1ebc0d887a50ed2 0x47c21087c90f72))) (q (q (w 0x5a40a5813f024a 0x9fc0c8818f031a 0x8b41418281036a 0x1ea43db87c5027a) (w 0x16642cb81230f7a 0x1724483890b11ae 0x10862cd88e111ee 0xc440181e703c9)) (q (w 0xb4441182d5092a 0x241407a82dd05c6 0x1d8c3ae8755077e 0x1f243dc81b10ed2) (w 0x203440788130712 0x20a4415881b103a 0x63c0c68123023e 0x23ec47e89090322)))) (q (q (w 0x23c447488f51206 0x1f5c3f287fb1012 0x2364466846d0f9a 0x1ea43db87c50502) (q (w 0x23bc472847b0fe2 0x8b414188d311be 0x17242cc8597027a 0x241c47088f70b36) (w 0xb6c16847c19216 0x47c07a82dd05c2 0xb6e2cc8597024a 0x149c21e857b0a41))) (q (q (w 0x13f4181830b087e 0x241428284f709f2 0x21fc44a888505b6 0x20cc41f885710ce) (w 0x63c0c6814b0f82 0x135c42481b50322 0x5a42738871027e 0x228426783df07b6)) (q (w 0x22f446588b71156 0x2424236827f09a2 0x23942b088fb11fa 0x2364466828311de) (w 0x240c09e822d0502 0x234c46f88e911ea 0x166c2e489070b32 0x235c48588f711c2))))) (q (q (q (w 0xb6c44a88848f83 0xefc433890510fe 0x1d7441f875510ae 0x1da441487631066) (q (w 0x1df440687751036 0x1e7c3e4878f0712 0x1e943d787b30f72 0x1f743e587bb0f82) (w 0x1fc447d88010fda 0x240c23d85611212 0x23d447287cd11fa 0x233447488ef08da))) (q (q (w 0x63446988d911be 0xa0c1408191031e 0xf6c3b584cf045a 0x47c1ef877f0232) (w 0x20d4416881f1022 0x220c43588591086 0x22dc45588a11126 0x9fc26888bd1196)) (q (w 0x5a42738871027a 0x242c09f84d71092 0x238447b85c9120e 0x95a3e0c8d70b36) (w 0x74412981d50586 0x200c3ef82b9053a 0x46424a84990b56 0x4f40928123023e)))) (q (q (q (w 0x17242d6826f02d2 0xb0c12243898b36 0xbb4129824104ae 0x49408f811905d2) (w 0x133c2668169027e 0x166c2e4859704de 0x23c4000881291b7 0x62cd818f1032)) (q (w 0x1f243d287b90f5d 0x1fac40787db0712 0x1fc43ff87fb0fd2 0x1f94406818d08f2) (w 0x1ea43db87c50fae 0x9f40f643898b36 0xae412981e504b6 0x1fec3f884771006))) (q (q (w 0x204c40e88091016 0x9bc46d88230712 0x5a40928123023e 0x1fd440d84cf031e) (w 0x1edc3e287d70fca 0x149a1c4c59b0f52 0xa7c2a185210616 0x1f7c2e181d10a7a)) (q (w 0x125424c880303ca 0x48c08f81190b56 0x8b41418281036a 0x11b427384d7027a) (w 0x16b42e2856108f6 0xff22d6c59b0b92 0xbc6211845705e2 0xc2c213845b0806))))))) (q (q (q (q (q (w 0x1224246848f060e 0x1ee43d787a50b5a 0x1f2440981d303ce 0xb543ed881d0062) (q (w 0x1fa43f58809101e 0x23ec3ff87fb05a6 0x239423d85610fe2 0x23f447f88f511d6) (w 0x20ac1c489051212 0x1f943fa88050002 0x52c23687cd0fae 0x6d40c8818f031a))) (q (q (w 0x4f411682830502 0x1ef43d487b70f8a 0xf6c27384d70246 0x20a440d880d07be) (w 0x242c2e488e711e6 0x9f40ec41e78b36 0xa7412081d10492 0x20243fd87e70fbe)) (q (w 0x11a42358813103a 0x236c41583890f9a 0x1fc448288f104de 0x239447e847b1212) (w 0x237c47488ef11ea 0x4640f388cd11aa 0xa040c7813f024a 0x1f4409e822d0506)))) (q (q (w 0x1ef43d487b70f8a 0x237441484cd0246 0x23dc48585c9119e 0x112c3e641e78b36) (q (w 0x1fec3f487f10fb6 0x236e3ea87e50ff2 0x11ac23c80110f99 0x236c404881d1026) (w 0x206c406818f027a 0x22c246dc59b0b92 0x217445381e71186 0x22444348899110a))) (q (q (w 0x20ec47188531116 0x22f426784cd024a 0x20cc09e827f09a2 0x21fc4338857107e) (w 0x5a42738871111e 0x172409f84d71092 0x1f943eb41e78b36 0x112c3fa88f88023)) (q (w 0x23c400087f1100a 0x23c62cd85c9027a 0x8bc000c8a91139 0x8b40da84d103ce) (w 0x23c44138831027a 0x1ef43d487b70f8a 0x23e62cd85c90246 0xc0c1ff84c31201))))) (q (q (q (w 0xefc47c83e307ca 0x101c3b1875d0eaa 0x1ebc0d887a50ed2 0x135c0da818d0296) (q (w 0x644210889709ce 0x237c469844b0822 0xa0c23d88e511de 0x17342e4813d045a) (w 0x223a480c59b11ee 0x134443f822f0002 0x211442b883710ce 0x236c4148833107e))) (q (q (w 0x216448087b90f92 0x2284449888310d6 0x234c46288b71156 0x11ec47288ef11be) (w 0x6d409187bd024a 0x212409e822d0506 0x139c438813f09ae 0x5a40c88421112e)) (q (w 0x24062e4859b11ee 0x1f24419882911b5 0x6c442b87b9107e 0x1d8c43f876910ce) (w 0x1d5444e875d111e 0x23e411783bf1152 0x48c3de84d10f82 0x4f411681b5031a)))) (q (q (w 0x21c409f84d71092 0x644210889709ce 0x1f062e4859b02d2 0x130c21182fb0981) (q (w 0xf8c1f28303084a 0x1ebc3d2842d11f3 0x20a446d87c90f72 0x21ac42c88451066) (w 0x22ac45088931106 0x233446c88c5116e 0x20dc264846d07d6 0x212443889010f82))) (q (q (w 0x108444b84d709ce 0x4fc09187bd024a 0x6440c681690296 0x4f41168281036a) (w 0x166c2e488e10b9a 0x75412d800a8843 0x7a40f68033006e 0x241410382b903ca)) (q (w 0x23a447a88fd1212 0x22cc46088d511be 0x225444e88851152 0x215c433887f111e) (w 0x20c440588411006 0x1f9c41387f70fbe 0x1f143e888f10fc2 0x1e941df87ab0f6e)))))) (q (q (q (q (w 0x10b421784310eaa 0x1d8c3cb877f0eba 0x1da43fd87870f1a 0x1dcc3ba88090ef6) (q (w 0x204c466876b103a 0x11a4235846d07d6 0x47c08c87f10992 0x5a40a581230f7a) (w 0xa040da818f031a 0x1e2c3be813d045a 0x20dc15d84210f36 0x165c27384d7024a))) (q (q (w 0x2e2cd85c91216 0x233c46e875711d5 0x227445488b31182 0x21b443f885d111e) (w 0x202c42b880310ce 0x20c43fa87df1082 0x1f5c41387e50fd6 0xefc3db87c511e2)) (q (w 0x1d743d287550f56 0x1d8c20384090816 0x1dcc3fc87690ed6 0x1e5c3bd88090ee2) (w 0x23943c4878d103a 0x11ec3bf87cd1026 0x1044225847708f2 0x47c08c876f0ef2)))) (q (q (w 0x4fc09187bd024a 0x8b4141818f031a 0xaec210879b027a 0x166c2e4890b0b2e) (q (w 0x1dcc1eb876a8eaf 0x1e1c3c4877b0efe 0x47c08c876f0ef2 0x233446c88c49203) (w 0x1f06455846d116e 0x103c1ef88a3000e 0x21c443f888f0822 0x6c62e488e10826))) (q (q (w 0x2c26487c11141 0x219c0d8889709ae 0x644208840f10ae 0x6d4209816910e2) (w 0x210409e822d0502 0x1f1447888271062 0x6343d287ab0f6e 0x1ef44808797085a)) (q (w 0xf7c41b81230576 0x166c2e488e1024a 0x90417681e48017 0xcc01b824503da) (w 0x9bc129825704b6 0x23f448489050572 0x2244474888511ea 0x2354451880311be))))) (q (q (q (w 0x1fec46088ab101e 0x1f94459885d116e 0x1f5c4548869118a 0x1f3444f800711b2) (q (w 0x13641fb8897119a 0x2c42484d509ae 0x10bc207811f1036 0x4fc20887f10862) (w 0x8b414081b50322 0x1d743aa83bf027a 0x1df43ba87690ec6 0x1dac210879b0f16))) (q (q (w 0x21ec445811907ae 0x20c4420885110c6 0x1edc3e288f1104e 0x10b40c687a50f56) (w 0xaec3de89010f2e 0x4941ef88370246 0x165c209816910e2 0x166c2e488e11216)) (q (w 0x231400988a08017 0x233444188d91126 0x132442c846d10d6 0x6c444b84d71092) (w 0x20cc422885510ce 0x6d4140800b1052 0x5a40c8822d10e2 0x1044207813d027e)))) (q (q (q (w 0x4941ef88370826 0x2e2cd85c911c2 0xefc48282b70b39 0x1da43b1875d0eaa) (w 0x1e943c5877d0eea 0x1ee43d687af0f42 0x200c3f287d50f92 0x205c404880b0ff6)) (q (w 0x24244208831104e 0x23d443388fd10ae 0x237444888eb10f2 0x22a446888bd113a) (w 0x22c445988bf1186 0x226446a88a71182 0x21d4477888d11be 0x3c43188cd11ca))) (q (q (w 0x1324429850f0a22 0x48c08f81191092 0x69c0a681430f22 0x6ec0c1824f0396) (w 0x2054412882f107a 0x1f443f087f7100a 0x1fc43d487b70f8a 0x242c2cb8125106e)) (q (w 0x16762e4859b11ee 0x91c0f282e50481 0x66c019803503d2 0x82c13981950332) (w 0x1d743aa83bf120a 0x1dd4009c7690ec6 0x1e843d2878b0efa 0x1f243dc87ad0f5e))))))))) (q (q (q (q (q (q (q (w 0x1fec40187e50faa 0x209c40b88091016 0x217448488411062 0x218c43288fd10a2) (q (w 0x2234474887511ea 0x22a446a889f11be 0x231445a88b91182 0x233444d88d9114e) (w 0x135c26c88af112e 0x22242ce84b709aa 0x20f4426885f10e6 0x201440a8825105e))) (q (q (w 0x1f143e887e10fee 0x9343d488850f6e 0x72c0c1879d0496 0x6ec3c88143034e) (w 0x1dac41b87f10016 0x104c216842f0862 0xf5c1ef840f0822 0x2404092811f0232)) (q (w 0x165c09182bb0f7a 0x166c2e488e11216 0x13241f685128017 0x13022cec59b0b92) (w 0xf9417e83030986 0xfcc1f483e308b2 0x17342e4859b0b3a 0xf8c1e683008b3b)))) (q (q (w 0xfd420d83e905fe 0xf542e684bf0012 0x1f7a1e6c59b0b92 0x1f443b587e70812) (q (w 0x1edc3bd87c50ee6 0x1e743d087a90f1a 0x1ee43d683cd0f22 0x1fec3f287d50f92) (w 0x20c441388171012 0x21e443388571082 0x22cc454889f1116 0x23bc46f88d51182))) (q (q (w 0x3c42488cd11ca 0x1fc42ce84b70a22 0x48c3de89010232 0x5340a1811f0efe) (w 0x93c0bc81cb038e 0x49441b81bb0306 0x96e2cd88f70b92 0x1fd4418870b1009)) (q (w 0x1f7c42b87e71082 0x50c1f684091092 0x1c2e2cd85c9038e 0x210442b884b1091) (w 0x201440c88271062 0x1f243ea87e50fea 0xc043d087ad0f72 0xf943bd83030f1a))))) (q (q (q (w 0x1c2c3b583e30ee6 0x227c445887910ce 0x23143e888b91152 0x237c3db88d30f8a) (q (w 0x23943ce88ef0f52 0x11ec3c888af1026 0x107c228845308f2 0x240408c825b082e) (w 0x47c3bf81230f7a 0x93c0e481a70286 0x49441b81bb0306 0x166c2e483d50b9a))) (q (q (w 0x1144260425b91ee 0xbcc17b84231097 0xffc21284c307fa 0x17241f183e50606) (w 0x1dc400943ff8b9a 0x1e843d2878d0ef6 0x1f243dc87ad0f5e 0x1fe440187eb0faa)) (q (w 0x20a440e88091016 0x211447e88331212 0x23ac42c885d11ea 0x21f446e886b10da) (w 0x2274460888f119e 0x22e445388a9116a 0x234c44588c51132 0x23bc43388df10f2)))) (q (q (w 0x22bc40988e50e16 0x114423b847908f6 0x494091811f0232 0x93c0e481a70286) (q (w 0x1fd420584070306 0x71c20487df0fce 0x1edc3e287d10376 0x23dc48585970f52) (w 0x652009c5c90b36 0xa2c0cd828705d2 0x9141238033006a 0x241413982990482))) (q (q (w 0x1d8c3ae8755077e 0x1dec3b884258ed2 0x1ebc3d087a50f1a 0x1f543e487b90f5a) (w 0x23f43ff89090fd6 0x23ac40d88f5101a 0x22f441988dd1052 0x22fc461884511a2)) (q (w 0x21b4458885910ba 0x226443e88a710d6 0x21e444e888b111e 0x215c45988671152) (w 0x20c446a88411182 0x205c477882711be 0x3c40488cd11ca 0x16743fd850f0a22)))))) (q (q (q (q (w 0x1f7c3f380130fe2 0xffc20384090816 0x1ea43db87c50fa2 0x10e442487910f3a) (q (w 0x20dc12d889709ae 0x1ef448081250232 0x2c3bf81230576 0x69c0a68143023e) (w 0x9340bc81cb038e 0x165c0dd8183049e 0x166c2e488f71216 0xc0c23984708027))) (q (q (w 0x148440985230936 0x1f7c406852f1042 0x1f643f487ef0ffe 0x1e8c3d887bb0f96) (w 0x1da43ba877d0f1e 0xefc3aa875d0ec6 0x207e40f88111002 0xa1c16a82d70511)) (q (w 0x3d416e82df05a2 0x242447d881f120a 0x239447e89030ac2 0x22f447488ef11ea) (w 0x236446588df119a 0x225c11788b911a6 0x49444e88a31152 0x4643b581230f7a)))) (q (q (w 0x165c45788bb1156 0x23dc483890b0b32 0x207e46488e111ae 0xbbc3d284991045) (q (w 0x208a24cc59704e6 0xadc17488030926 0x234c46388bd050e 0x240c47a88e911be) (w 0xb5414582d111f6 0x90c12280310066 0x49409181190482 0x1664483859701ea))) (q (q (w 0x23d447488de85bb 0x23ec463890311a6 0xb7414c82df117a 0x237a16ec9070b2e) (w 0x233447288d511de 0x23dc2b3856505af 0x23bc2b188e48acf 0x234c46c88df119a)) (q (w 0x225c44f88a9045e 0x159e47088f70ace 0xbc224cc49905b9 0xc3c213845b080a) (w 0x17242928529060e 0x13ec2a985408a53 0x170c202c4f70a7a 0x14c412082870b66))))) (q (q (q (w 0x227c44b85290a42 0x90c14488a9117a 0xc411788c7119a 0x239416a88d311aa) (q (w 0x23a447582d311be 0x23f447f88f511f6 0x159c24c89051212 0x1d8c3ae8755077e) (w 0x1e3c3be87750ed2 0x1eec3d887b30f46 0x1fac3ec87df0f96 0x203c40987ff0fd2))) (q (q (w 0x20ac40d881d101a 0x217441f88331052 0x21e4433886910ae 0x239c479881f1122) (w 0x22d446088cf11ba 0x21d44468899114e 0x20c441d885310c6 0x1fec4048817104e)) (q (w 0x1ee43e487d50fca 0x4943c887a10f5a 0x47c3bf81230f7a 0x20d441681190ed6) (w 0x21f443588591086 0x22ec45588a1112a 0x16d42e28849115e 0x1092421c8c91216)))) (q (q (w 0x1e943c7877d0eea 0x1eb43d789090f3e 0x1f2447a87b911fa 0x237c45e87d511d2) (q (w 0x1fec46988cb0fca 0x22a4404822f1172 0x2234414889f103a 0x20fc43a885d1066) (w 0x214c42b886310d2 0x20c443c883b10ce 0x206445188271122 0x10dc21c8813112e))) (q (q (w 0x1fdc4028843086a 0x47c3bf81250fe2 0x72c0e481c7029a 0x60c127824d02f2) (w 0x50c42481190ed6 0x69c45788bb1156 0x1f143e887e10376 0x1ef43cd87a90f6e)) (q (w 0x235c48585970246 0x5362cd88c90b92 0x241414c82b71101 0x1d8c3ae8755077e) (w 0x23f43ba89090ed2 0x23ac3c788f50efa 0x22f43d888dd0f46 0x230446387bb119e))))))) (q (q (q (q (q (w 0x229c3ec88b50f96 0x1fe440188990fd2 0x2174404880b111a 0x218c434881d10ea) (q (w 0x20ec41988531052 0x209c42b8831107e 0x201443c881910ce 0x1f9444e87f51122) (w 0x1f2411787d51152 0x1eb446f87b911a6 0x204c47287a111de 0x11dc23c847b0f22))) (q (q (w 0x1dec3c6814d082e 0x212445788850ee6 0x133426784d10ed6 0x4c1ed84ad0962) (w 0x7240c1824b049e 0x4640dd8143034e 0x48c15d87bd024a 0x165c08f800b0efe)) (q (w 0x17242cd88f71216 0x20a442288328027 0x220c435875710b2 0x22dc45588a11126) (w 0x23bc46f88d3118a 0x107423d887111ca 0x4f4116828302d2 0x212409283db106e)))) (q (q (w 0x1dec3b9876b07da 0xaec210879b0f1a 0x46408f800b0efe 0x172447b8013027e) (q (w 0xba40e847578b36 0xdc12b81d904a6 0x90412282490066 0x241442e826f053a) (w 0x21f4442890910da 0x223c44887df11fa 0x23ac45187eb11ea 0x203446e88ab0ffe))) (q (q (w 0x231440d88cf116e 0x22cc46988291182 0x211445488df1066 0x2394006889f11de) (w 0x139427384e9112e 0x215c3ab87f10b3a 0x20c447188411116 0x1f1447887d7104e)) (q (w 0x1d543d583bf0f6e 0x20dc3e688490f4a 0x101c204840b0eba 0x1d8c1ed83eb07da) (w 0x1dc43b987690ed6 0xa0c3cd878d0ef6 0x8b421081b50502 0x52c0b4818d0322))))) (q (q (q (w 0x1dfc009813d027e 0x46415d87bd0016 0x1e5c0928123023e 0x23dc48585971202) (q (w 0x8a215dc59b0b92 0x52411181530586 0xc5c18a41498b36 0xfe422783e705fe) (w 0xf542e6851307c6 0x167218ac59b0b92 0xf32111c4c9081e 0x10dc3c843cd881e))) (q (q (w 0x1eb440c87a11026 0x1f243fa87b9100a 0x59c3eb87db0fca 0x1ea43db87c503ba) (w 0x20243fc87e90f36 0x16da0a9c5c9102e 0x201c431881910a2 0x21c440185b790f6)) (q (w 0xf7c209842f106e 0x226c27388968453 0x21d443d888710e2 0x20da161c8991116) (w 0x2174420800b899a 0xb0c431886510a2 0x209c418883b109a 0x1f943fa88051032)))) (q (q (w 0x1eb43dc87c90faa 0x8a43bf878d0f42 0x1f4444587e10fe6 0x1edc45387c51132) (q (w 0x23043bd87a9116a 0x1e4446a87730f3a 0x22bc40988cd0ed6 0x11ac23683eb07e2) (w 0x4e2cd85c9089a 0x20dc43284cd10b9 0x52e41d8841109a 0x20143e287f50021))) (q (q (w 0x20943d488150f6e 0x20f43c8882f0f3a 0x2174432884d07d2 0x17241ed840b106e) (w 0x1f5c3e240118b36 0x1ea43fa87b70fca 0x1e44401879d1016 0x1e343bf840f085e)) (q (w 0x443b587730ef6 0x20c4413881702a6 0x6460ed81670296 0x75c12982e503a1) (w 0x66c019803504ae 0x83413881950332 0x1e94210c3bf120a 0x1ee43ae87af0eaa)))))) (q (q (q (q (w 0x1da448487c90ec6 0x1dc447e87db0fbe 0x1dec47a87e90fd6 0x1e3444288eb0ff2) (q (w 0x223446e87d71012 0x233c3e2881702a6 0x23043db8827113e 0x10243d488311152) (w 0x210445c88b5080e 0x144c44b88e50f3a 0x1dfc3c88837115e 0x12ec27284e709d2))) (q (q (w 0x59c2098419095e 0x77c0d5817702da 0x165c0d287cd0f7a 0x6523abc5c91216) (w 0xa2c0cd828705ce 0x7540eb8033006a 0x2414106829b03a2 0x1d543d2829d877e)) (q (w 0x1d8c3dc875d0f5e 0x1f7c3b489090f92 0x1fac3b888fd0fb6 0x1fe43bd88f50fd2) (w 0x20243c688bd11d6 0x205c0a988c311ba 0x239441388d511a2 0x14440078831119a)))) (q (q (w 0x20dc11188410a1e 0xf6c20384090efe 0x6ac0bb816707ae 0x6943e687bd03be) (q (w 0x17244858597117e 0x200c217877e8493 0x205c0a9880b0f1a 0x124c29b403783b6) (w 0xc0c240853908fe 0x23ac472853d0a7e 0x241448488fd11ea 0x76c0bb85c3056a))) (q (q (w 0x171448585bb03be 0x124c24445c58b7a 0xc3c29c84910a6e 0x13dc27c84ff0606) (w 0xd412c82530b66 0x16ec2e28287051a 0x159c2dc8521075e 0x203c40e88031026)) (q (w 0x1fa41df87f91012 0x1f243ae87db0eaa 0x237446688850ec6 0x224444b87690f72) (w 0x1eb446788d5117a 0x231c44e889f0eea 0x22a43be87a11182 0x8bc3c7878d116a))))) (q (q (q (w 0x13443bf88af0a52 0xf7c25884cd099e 0x209c4188841106e 0x1dac3b9877b006e) (q (w 0x1e443ce87a30492 0x1ec40a781df02ee 0x1fb43ee87cb0f76 0x22c440d880d0ffa) (w 0x1d5c438887b1116 0x231443a82c3114e 0x4c3e6819111a6 0x76c0ee823b047a))) (q (q (w 0x52411c81230f7a 0x59c0b681a50356 0x49448082bb0036 0x1f943fa8119023e) (w 0x17242cd85bd0b6a 0x22bc25888368b7b 0x22a441888b91082 0x225c40c889f104e)) (q (w 0x16f421b84391026 0x222c3f287f5100a 0x229c3ab887110f6 0x234c46288750586) (w 0x8f400987cd0322 0x1ef40ed81dd0476 0x6ac0a482390246 0x6c0b3816d034a)))) (q (q (q (w 0x47c09289010576 0x1d5e2cd85c90232 0x1dac3c6877b0ee5 0x1e4420783e90efe) (w 0x166c2e4879b0f3a 0x22bc26683cc8b7b 0x22a443488b910ba 0x222c447889f10fe)) (q (w 0x21c444b887b1146 0x22dc45584190872 0xa1a2dac5c910c6 0x664146819505da) (w 0x95c12c8033006a 0x241413882b504a6 0x1d8c3ae8755077e 0x9263be87750ed2))) (q (q (w 0x1ebc3d087a50f16 0x1f6c3e487b90f5a 0x221440787f90fd2 0x10b421784311006) (w 0x2174205876b07fe 0x2244484887f10d2 0x23d444e88fd111e 0x22cc45e88eb1152)) (q (w 0x234446088c311ba 0x2334472887b11aa 0x143c288800f10e2 0x22fc43187bd0976) (w 0x242c2e485970f22 0x222c43c88688b73 0x225c205889f10ba 0x104c27388a90a26)))))))) (q (q (q (q (q (q (w 0x16e445782231172 0x218c16188a71162 0x172446988c50b6a 0x21fc44e888e8b73) (q (w 0x217411788691152 0x12c426684d110e2 0x1d5c42885b9095e 0x4c3e687c50fae) (w 0x76c0bb81230f7a 0x8ec11c81df03ba 0x6ac0a4814f047a 0x6c092816d034a))) (q (q (w 0x59c2de87a90f6e 0x46408f89010576 0x17242cd88d31036 0x74417782528eaf) (w 0xcc01a81d504b2 0xa6c143828b051a 0x1d541df8905056a 0x1fac3ae87df0b73)) (q (w 0x1da43eb89090ec6 0x23d43ba87c311fa 0x1eb4475877d0f72 0x1e8c3d088dd0f1e) (w 0x221447288cf117a 0x13a446088c70f22 0x21c445a841909ca 0xb0c43d888d114e)))) (q (q (w 0x1eec3d8888b10ea 0x165c3f487db0f8e 0x1ee43d647c79216 0x1e443eb87a10f86) (q (w 0x204c3fa84370fca 0x209c40b88191016 0x218c42888411062 0x1e343f988070f8e) (w 0x227c3bd87e10ff2 0x1dcc3e9880f1152 0x22bc401822f112e 0x1dac3bf88370f9a))) (q (q (w 0x1184231846510de 0xf741f08443088e 0x48c469875707b2 0x8ec0ef81dd03b6) (w 0x5b40d281ab0292 0x1edc3df801b024a 0xaec0b385bd0f52 0x206c08c811f1202)) (q (w 0xa723abc59b0b92 0x232c3ae88bd0eaa 0x22a43b488b90ec6 0x222c3be889f0eea) (w 0x1e7c3d2887b0f1e 0x21443d687af10c6 0x20c43e188410f72 0x1f9c41387d70fbe))))) (q (q (q (w 0x201c3fa88190fca 0x1f8440e87f31016 0x10d421b87d31026 0x13243e68803112e) (q (w 0x21bc3b5877f106e 0x110c230846308ca 0x1efc1ec83dd07c2 0x165c45787a90f6e) (w 0x1d0214ec5c911ae 0x23ec3d182db0f1e 0x225c21c85610f22 0x223c44a88a3110a))) (q (q (w 0x1eec43487b110fe 0x1f2c3b5877f10ba 0xf6c1ef84cd099e 0x11b43e682230fba) (w 0x21c4007811f0232 0x48c3de88a109d2 0x1e343bf47418b92 0x1eb440187a1085e)) (q (w 0x1f243fa87b91016 0x1fa43eb87db0fca 0x23e23e3c8090ff2 0x1d5421048f98b9a) (w 0x1dd43b487630eba 0x1e843d2878b0efa 0x1f243dc87ad0f5e 0x1f943f387d50fbe)))) (q (q (w 0x200c442880b0fea 0x23e4216842f0862 0x11a42358813103a 0x133420584c90ed6) (q (w 0x224443f886910ba 0x22a43c8889d111e 0x236446288b90b6a 0x218c43d8741119a) (w 0x1ff43f6823d0472 0x22ec455881b101a 0x1ef43e287d1115e 0x13a40078871053a))) (q (q (w 0x6c0a4823b029e 0x48c08c811f024a 0x17242cb87a90f6e 0x1d06464859b11c2) (w 0x210423582b3100d 0x10bc41b84c91006 0x23e2159c5c907be 0x166c2e484c907d6)) (q (w 0x1d8c3ae85b891f3 0x1e3c3be87750ed2 0x1ec446387a3117a 0x229c44287bb116a) (w 0xb0c43d88910f96 0x52c44e87d90fbe 0x20c445487e90fd6 0x2024413822f0ff2)))))) (q (q (q (q (w 0x233440e881911b2 0x11a4235846d1026 0x1f943fa8805115e 0x1f662e488e10b2e) (q (w 0xc43d281970329 0xb4441182d5092a 0x241407a82e105c6 0x1d8c3ae8755077e) (w 0x1df447d87750ed2 0x200c460878f0ace 0x1ecc40788b50f46 0x204c453888b0f62))) (q (q (w 0x21ec41587bb0ff2 0x1f2c3f4881d0586 0x1f6c3e3819102a6 0x1f543ec87cd0fba) (w 0x1e843d687b90f92 0x1dac3b9877b0f1a 0x23e41ed84cf09a2 0x8e43c882b30efe)) (q (w 0x20343fe87ed047a 0x1f843f988af1036 0xa743de87c50fa2 0x53c274800f10e2) (w 0x49400d81490476 0x21443d487b70246 0x240c47e89090e82 0x23bc47288e911ea)))) (q (q (w 0x16f4414875711be 0x77c08c811f1202 0x6940d581db03ba 0xaec0b3816d02ee) (q (w 0x241c47b85990b2e 0x1ff62e4859b1216 0x1e7c3d2878f0491 0x1ee445e87ad0f5e) (w 0x1f6c45c87c91196 0x221444f87e91152 0x2024448888b0ff2 0x134440e88a310f6))) (q (q (w 0x225c3b58191099e 0x1f34111877f1026 0x10d421b843907d2 0x21443fe83f1081e) (w 0x22ac14e87bd0e82 0x242443888af1176 0x23f448184e9001e 0x23a447788f511ca)) (q (w 0x48c414875711be 0x77c0ee81db02ee 0x5240a7823b0472 0x4940b681a50356) (w 0xaec0b385bd0036 0x165c08c811f1202 0x23242cd85c911ae 0x1d5e47b89071216))))) (q (q (q (w 0x215442e88450015 0x20fc428886710d2 0x111c25883cc8017 0x228c45588bb115e) (q (w 0x21c444b887f111e 0x172446484190872 0x144400782d6853b 0x11b426442d791ee) (w 0x236444b88cd09ce 0x22e445588c51146 0x230416b88af1176 0x172444e88a91166))) (q (q (w 0x8ba3a0c8c911c2 0x23bc45488df11a6 0x225c4728465113e 0x139c274840b062a) (w 0x104c00284bb097a 0x21fc436887110ba 0x21543a0888f10fa 0x222c14e8837108a)) (q (w 0x172447b800b10f2 0x15e42b984048ffb 0x23ec29082db120a 0x23f448185611212) (w 0x11b447a88e50a52 0x237c46688e911de 0x8bc44288d311b2 0x228c4548895112e)))) (q (q (q (w 0x223c455889d1142 0x21c4457887f1176 0x12bc25884cf09a2 0x1ff41ed83df07c2) (w 0x1d5c419800b053a 0x8e411d823d029e 0x6ac0ee81df0292 0x59c0b68177034a)) (q (w 0x6c08c81250576 0x1724483890b0b32 0x166c46488e111ee 0x23bc46f88d28577) (w 0x11ec45c88e5118a 0x223c44e87411152 0x8ec0a7829d10fe 0x12f443884b3047a))) (q (q (w 0x86425f88af042e 0x1d5e2e4859b11ee 0x11ec46f88ef11c9 0x10e4462874111a6) (w 0x228c45488971172 0x8f411d814f113a 0x22bc45d88ab0966 0x172447b8219097e)) (q (w 0x88a0a7c59b1192 0x12f425983f1082e 0x14a62cd85c9097e 0xff2425c41d1095) (w 0x1304211844d07ae 0x115a2b0c5c91096 0x104c25d83e307d6 0xb6e2e6859b0b92))))))) (q (q (q (q (q (w 0xb6c26083cd0ac1 0xc0418183e51096 0x10a418283070802 0xc3c22f83090616) (q (w 0xc4418984cb061a 0xc4e2e683d505fe 0x172421183f108ad 0x112c1fe484b8b36) (w 0x10a422f884b082e 0xc1c185830f0802 0xbfc1828309061a 0xf8425784b10966))) (q (q (w 0x17342e483db07be 0x110c47c484b87aa 0x12fc18942db8992 0xff22b0c84b088e) (w 0xf6422183070802 0x12f417f8313060a 0x17342e4884b0832 0x154c200430587aa)) (q (w 0x108c1fe84270aa7 0x106428944058b92 0x2bc2cb479f8b3a 0x165c0768598815f) (w 0x165c077859881db 0x165c078859881df 0x165c079859881e3 0x165c07a859881e7)))) (q (q (w 0x165c07b859881eb 0x165c07c859881ef 0x165c07d859881f3 0x165c07e859881f7) (q (w 0x165c07f859881fb 0x165c080859881ff 0x165c08185988203 0x165c08285988207) (w 0x165c0838598820b 0x165c0848598820f 0x166c09a85c88213 0x166c09b85c8826b))) (q (q (w 0x166c09c85c8826f 0x166c09e85c88273 0x166c09f85c8827b 0x166c0a185c8827f) (w 0x55e0ab859a8287 0x166a0c6c18d0b35 0x64c2cd418f831e 0x71e0e3859a8327)) (q (w 0x166a0e4c1c90b35 0x7342cd41cb8396 0x8e611c859a839b 0x166a11dc23b0b35) (w 0x8fc2cd423d847a 0xb7e16f8596847f 0x165a170c2e10b2d 0xb9c2cb42e585ca))))) (q (q (q (w 0xba6174859685cf 0x165a175c2eb0b2d 0xbbc2cb42ed85da 0x17341ea82fe85df) (q (w 0xc6618c85c885ff 0x172218dc31b0b91 0xc7c2e4431d863a 0xcce2e68332863f) (w 0x16621bcc3790b31 0xedc2cb43818702 0xee42cb43b78b32 0xeec2cb43b98b32))) (q (q (w 0xef42cb43bb8b32 0xf042cb43bd8b32 0xf0c2cb43c18b32 0xf142cb43c38b32) (w 0xf1c2cb43c58b32 0xf242cb43c78b32 0xf2c2cb43c98b32 0xf3c2cb43cb8b32)) (q (w 0xf442cb43cf8b32 0xf4c2cb43d18b32 0x17341f145978b32 0x17241f4859a8b9b) (w 0x17241f5859a87d3 0x17241f6859a87d7 0x17241f7859a87db 0x17241f8859a87df)))) (q (q (w 0x17241f9859a87e3 0x17241fa859a87e7 0x17241fb859a87eb 0x17241fc859a87ef) (q (w 0x17241fd859a87f3 0xff61fe85c887f7 0x1722203c4070b91 0x102c2e444098812) (w 0x103620685c88817 0x172221ac4350b91 0x10e42e44437886e 0x11a623485c88873))) (q (q (w 0x1722235c46b0b91 0x13542e4446d88da 0x135e26b85c889ab 0x166226cc4d90b91) (w 0x15bc2cc456d8ada 0x15ce2b985988adf 0x16622bac5750b31 0x15e42cc45778aee)) (q (w 0x15ee2bd85988af3 0x16ba2ccc57d0b31 0x232445d45af8b62 0x232e46b88ca9177) (w 0x23ba46cc8e111b1 0x241c48148ef91ee 0x242e4858908920f 0x24261f984190445)))))) (q (q (q (q (w 0x75c12e82df03a1 0x66c018803504be 0x8341368195032e 0x9b647e890b120a) (q (w 0x1054187830d05fd 0x12e422b859d08be 0xb840ca4197896e 0xd4148819b051e) (w 0x7440e981d70062 0xb86482820d052e 0x98c0e882ef04b9 0xa4c018803503a6))) (q (q (w 0xa5c165828f0522 0x12ac1884297920a 0x130626082ff0996 0x132e00284b50609) (w 0xffa255c4ad1095 0xc462648411088a 0xb2e20884450b99 0xb2c22b83dd0845)) (q (w 0xc3c1f2842908be 0xc2418683030616 0xc4425c82ff0602 0x116a17fc4ab0996) (w 0x12b422b83fd0aa6 0x107c20d83db07c2 0xc0625b85608aa7 0xc041f683f305fd)))) (q (q (w 0x154e25885528613 0x1c7438a83c90071 0x1c6439187250e36 0x3dc37a87070e22) (q (w 0x1d6c3a9874d01f2 0xe615d87670ec2 0x1d0c1dc83bb0221 0xe439687390e96) (w 0x3dc07c80ed0e62 0x1d4c3a4874d0e7a 0xaec3b387610eb6 0xc0426584c08577))) (q (q (w 0x19c4346867c8983 0x196435586650d2e 0x131402186490d42 0xe0c2f785f50bfe) (w 0x186a262c52908ce 0x183c3a6c6390c5a 0x17e432c86030c92 0x178c33885eb0cca)) (q (w 0xbfc346840d0cfa 0x1ae435584c50d2e 0x1b6435081b30d8e 0x1b3401e80430376) (w 0x5b40b882510bde 0x177c2f2830102d2 0x188c1c383830bb6 0x103422582fe82e3))))) (q (q (q (w 0x17ac21985e305b6 0x180c30285f90bf6 0x17942fa83010996 0x8b201cc03f007a) (q (w 0x4c3de411182ce 0x48c08f81190886 0x8ec11c8219024a 0x6ec0ee81db047a) (w 0xc364808143027e 0x227c3f9888b0b6d 0x204c44b88030fc2 0x10dc21c84630fa6))) (q (q (w 0xc3417f82230f9a 0x16f43d487b70f7e 0xbf417d82f71202 0x20dc08f81190972) (w 0x12f443884b3024a 0x7740ed81770476 0x22a40a1813f0376 0x22bc46988c51172)) (q (w 0x192225fc4bf0432 0x18b433286390cb2 0x183c33e861b0ce2 0x131434b80390d1a) (w 0x1b5c36586bf0d56 0x1c1437c86ef0dc6 0x1cac38f87190e22 0x1d6c3a9874b0e76)))) (q (q (q (w 0x237c25f87670ec2 0x242c47e88f511d2 0x1a0c48287430e6a 0xf3c1e883bb0786) (w 0x177c2f284b90966 0xbec2f782f70bb6 0x10c35082fd0c46 0xe1411f86b10706)) (q (w 0x3dc07781030202 0x1cd43a5873a87a3 0xef41e284c58e86 0xeec1e184c48b6f) (w 0x183c2948038898b 0x18b4318861b08ce 0xbec17b86390c76 0x18a425c84b305fa))) (q (q (w 0x17d42ff860b0c32 0x5221f2c0410bca 0xb2e09281190222 0xb2e16581a50305) (w 0x14ec37f828504a2 0x8fc36e86cd0dd2 0x1b1435886cf0daa 0x1a4c35386b50d76)) (q (w 0x1994338867d0d0e 0x1a841f286490cb2 0x1b4c36386230086 0xe141c182fd005e) (w 0x176c2ef8003070e 0x6417d85ef05ee 0x12ac260428f802e 0xa4630d86108983)))))))))) (q (q (q (q (q (q (q (q (w 0xa4e264844707fd 0x17942fa80170bdd 0x10431840318bbe 0x18941a8864b0c6e) (q (w 0xc42ff860b0c32 0x199a0e9c2f50bb6 0x1a1c32f867d0ce2 0x1aac0dd869903c2) (w 0x134c20286a102ea 0x178c206879f095e 0x17e42fd85eb0866 0x186c30786030c0a))) (q (q (w 0x18ec32286270caa 0x10c2f786310c6e 0x5c01e803f0082 0x1ae40e98641039a) (w 0xd4c1a886d30d8e 0x114c227844906aa 0x186431285df0012 0x176c01885ff0c16)) (q (w 0x74e32c864905ea 0x1bfc0dd82850459 0x1ba40bc853b0306 0x134c36e89090992) (w 0x10c36286a10d9e 0x78435286ab0d6a 0x19ac343865f0d32 0x19fc33886750cfa)))) (q (q (w 0x1a740e9868b0cca 0x114c004801b0d22 0xd541ab8449089e 0x1b4c36386b90d52) (q (w 0x1bd437586df051e 0x1c8438b870f0e02 0xa42484c3c90e3a 0x64c31f86090c5a) (w 0x6ac23381bb0c62 0x12ec1658513034e 0x6c0bc8413083a 0x193c3a645138082))) (q (q (w 0x73430286410c1e 0x5b421981bb0bf6 0x111c16583ff02d2 0x8fc2898311036a) (w 0x1aec35086b109a6 0x6c35c86a50d56 0x19342ff8043007e 0x21601a80848e9b)) (q (w 0x264057809b00fe 0x78432f836f0cda 0x64c05081bb03b6 0x184430286090bf6) (w 0x18c40e6861b0c1e 0x18e431d86410c5a 0x199c32c86490c96 0x1a0c33886730cca))))) (q (q (q (w 0x1a6434386890cfa 0x1984337867b0e9a 0x18a431a86450caa 0x182c33486190cba) (q (w 0x17d433f85ff0cea 0x178c34e85e70d16 0x1042f786230d22 0x6400d803d007e) (w 0xfbc1fa83f9002e 0xc6418d831d063e 0x1aa41e789090982 0xa3c36986c70d72))) (q (q (w 0x1c0437a86eb0dbe 0x1c7439087170e1e 0x1ba436e49098792 0x1b1429d86cf0ce7) (w 0x1a9414286b50dfe 0x1a1c0dd8699045a 0x19c432f867d03c2 0x1904332866b039a)) (q (w 0x18ec324864f0cb2 0x1814307861b0c4e 0xfc02085fb0c62 0x19fc33a86690cba) (w 0x1a44219869d0d16 0x1124229801b0f3e 0xd441a9835506ae 0xfdc2ed82ff0062)))) (q (q (w 0x12b425b83ed07e6 0x1ae4354890907f6 0x1b7c14786d30d8e 0x1c3c38086f50dd6) (q (w 0xf2438e87210e2e 0x16741fb82da9213 0x1aac35084d30a77 0x19c433e86870d32) (w 0x18c432c84670cca 0x18b431c863f0c92 0x18240da86110c36 0x1040dd8193045a))) (q (q (w 0x19a432e864d0086 0x1a74345867f0cea 0x103414940a18d52 0xb6c2f5844d0bc6) (w 0x1a8430284d30be6 0x1a6430d86ab0c1e 0x19f431c86870c5a 0x199c32c86710c92)) (q (w 0xb2c32f82250cd6 0x6c0b681ab03c2 0x19fc33a8043007a 0x1954354869d0d16) (w 0x186431486350c8a 0x17942f886010c16 0x10342f585e28133 0x65c30282930be6)))))) (q (q (q (q (w 0x18c430d84670c1e 0x192431c863b0c5a 0x19f433886650cb2 0x1ad435286990d0e) (q (w 0x94436686d50d8a 0x2840d981830aa6 0x182c30c86290132 0x17ec2f285f10c02) (w 0x1042ef86230d22 0x6400d803d007e 0x106c20f80050bb6 0xcb41978331082a))) (q (q (w 0x242417982f90656 0x1b4c36386b9051e 0x1c0437a86eb0dbe 0x1c7439087170e1e) (w 0x18ec318428f8792 0x18640cb862908ce 0x1804206860b0526 0x17942f585f10bc6)) (q (w 0x107c2a985db0bbe 0xf417984150836 0x6cc00c86230082 0x24260d2818302f2) (w 0x176c2f383190bc5 0x5c2f780310bea 0x1a7434645f5807a 0x1ae433886a90cfa)))) (q (q (w 0x19642f3c6c70cca 0x242436686490db2 0x18142f985f50662 0xc660d2818304a2) (q (w 0x6418481710981 0x2be0d281830366 0x134c34e86af0d41 0x119c33e83ff0d1a) (w 0x18ec33286310ce2 0x1904325864f0cb2 0xc741f783f507f6 0x18643148635015e))) (q (q (w 0x10cc2fa85ff0c16 0x197418c85fb0656 0x1a3c33f86750cd2 0x1b2c35e86ad0d3e) (w 0x10c020803f0dae 0x7340d980190c46 0xc660d2818302f2 0xbdc17d84b902e1)) (q (w 0x1b1c35c41718032 0x1b3434e86d90d52 0x2bc33e83310d1a 0x1904332831d0ce2) (w 0x1974324864f0cb2 0x19d431686690c72 0x1a3c307867f0c36 0x5c4348869f0632))))) (q (q (q (w 0x6940e6818304a2 0x1b5c36586bd0d5a 0xc6600c86230036 0x2be0b4816d0375) (q (w 0x134c16d83f708b1 0x1a3434e86af0d42 0x119c33286710cfa 0x1924318840d0cb2) (w 0x17ac31c863f0bc6 0x181430d85f30c5a 0x18240da86150c22 0xf40dd8193045a))) (q (q (w 0x105419680430082 0x1804002841f0836 0x176c2ef85e50be2 0xfc19585fb05e6) (w 0x193431e862f0c3e 0x19fc33a86690cba 0xbec348869f0d1e 0x6431186ad0036)) (q (w 0x178c20683fe8db3 0x17cc16d85eb089a 0x183c350860509a6 0x1a7430d84670d5e) (w 0x18ec346862d0c62 0x19c4324867d0c72 0x89433586670cb2 0x6ac0f082cb0cbe)))) (q (q (w 0x18d432286550db2 0x19d430586190c52 0x1a3c2f8867f0c02 0x17ec2ef869f0bca) (q (w 0x107c00285db0d22 0xcac19784150836 0x6c35682f305f6 0x10c020803f007a) (w 0x1b6605780190c46 0x1ac41c1831f0981 0x1aa435786bf0d42 0x26e11f82250d7a))) (q (q (w 0xcf42e6831707cd 0xe7c260833307de 0xe7e219838309a6 0xcce18f83850981) (w 0xf441eb83e905b5 0x132c26084ab0602 0x8940bb8019002e 0xf4600d81ab0596)) (q (w 0x18142fd836f073d 0x18c430d84670c1e 0x192431c863b0c5a 0x199433386590cbe) (w 0x1a34350867d0ce2 0x1a6434e836f8d56 0x1afc1e882f70d22 0x8fc04d83330d62))))))) (q (q (q (q (q (w 0x6ac0f082cb044a 0x10c020803f0036 0x1984337867b0d12 0x18a431a86450caa) (q (w 0x17d42ff860b0c32 0x40434180190c46 0x144c1ff43d1879e 0x17ec350843309a6) (w 0x185434e86050d5e 0x19f430f84670d1a 0x18fc338862f0c62 0x196432686650c7a))) (q (q (w 0x18e433486490cba 0x186c33f862d0cea 0x182434f86110d1e 0xc6c1f783f90d22) (w 0xfc00d86ad05ee 0x144e2ff80430082 0x1a3435c86ab0d2d 0x19c4369867d0d8e)) (q (w 0x196437586650dbe 0x1a8437f86490576 0x177c1c1800307ca 0x10c28985db0982) (w 0x5c2f780190c46 0xfdc184439f8bea 0xa141cf83fb067b 0x4fc0ba8193045a)))) (q (q (w 0x2bc36c83d10376 0x1b5c36586bd0632 0xf461e781010d06 0x186c2fd860f0c09) (q (w 0x18ec2ce86270866 0x19640e98649096a 0x134c33e86710cca 0x1aac34e86a10d1a) (w 0x1b4c36386b90d52 0x114c227844905f2 0x19ec34486990012 0x191432a86610cde))) (q (q (w 0x182c30c86250c6e 0x134c2ce41d38bfe 0x17ec35784330d42 0x183c34686050d3a) (w 0x189c338861b0cfa 0x193c32c863b0cca 0x2bc0e686410c96 0x18dc021803f02f2)) (q (w 0x17fc30586190c4a 0x19fc33a86690cba 0xe7e356869f0d1e 0x10cc2f1840d0f3d) (w 0x134c2fc85fb0bd6 0x183c35086030c0a 0x189c34e861b0d5e 0x192433e863b0d1a))))) (q (q (q (w 0x19ac33386590ce2 0x50c0dd81e10cbe 0xa141cf82cb027e 0x1b7c37582bb0dfe) (q (w 0x18dc322865503a6 0x186433f86250cea 0x17fc34f860b0d1e 0x17d434886310bbe) (w 0x240e9c5db0bde 0xd5c224844f08a6 0xbf41a8835306aa 0x10c1e882f505f2))) (q (q (w 0x6c01e803f0082 0x1b2c35e86ad002e 0xf3c08086830dae 0x12b4257840487a3) (w 0x173635f86b0880b 0x1bac14282bb0dfd 0xcf619e84c087cf 0x1bbc37183d1051d)) (q (w 0x1c6438887050df2 0x1316262872b0e3e 0x144c0d581930375 0x6c1fd83f50596) (w 0x7841b74513815e 0x1ac40dd869d0d7e 0x144c11f813f0136 0x19bc33d86890d32)))) (q (q (w 0x18d432286550cc2 0x17fc30586190c52 0xc642fa86230d22 0x6c01f80410086) (q (w 0xcf418f83fb0032 0x198636b86cb0d7a 0x1b2c35e83190db1 0xf9c16546d98dae) (w 0x1ac4369823f0dbe 0x1aac35c86bf0d8e 0x19c433e868d0d2e 0xf9432486590cca))) (q (q (w 0x17bc31186a10bbe 0x6402181710bb6 0xe0c1c28003002e 0x1b64330802f05ee) (w 0x74a330c6d70d96 0xf401f80410086 0xbd435680170036 0xd4c1a882fd05f2)) (q (w 0x113c224835706aa 0x1af4330800908a6 0x1bbc37186d70d96 0x1c6438887050df2) (w 0x1c7434186618e4a 0x1cb426280f701f6 0xf3c3a1874b0e72 0x19821ddc3c90776)))))) (q (q (q (q (w 0x1c74341873f0e5a 0x3b407780f30e6a 0xf3c1e183c90776 0x101418a43c38e92) (q (w 0x112417e82f905ea 0x10160048453089e 0x1a0c1de83cb0a3d 0x3ee07b80fb01da) (w 0x1cfc38e872d0e49 0xf2c2db873501de 0x1c7c3958749078a 0x1d0c1dc871c8793))) (q (q (w 0x1cb43a587250773 0x1cac3a4873f0e76 0xedc28f471f8e3e 0x1c7e38f87350782) (w 0xf2434180f30202 0x3bc3a140fb81f6 0xf061e083b70e3a 0x1cd407b80ed0771)) (q (w 0x1ce439f874b0782 0x1cc439187270e5a 0x179a3a4c7490e7a 0x192436f86590da6) (w 0x189c15d863b0dd6 0x183c142861b0dfe 0x17ec11286050596 0x103c209843311da)))) (q (q (w 0x114c227835707be 0xbe42fa803f0012 0x18c417e801b0d22 0x1b7a2f3c3510082) (q (w 0x1b1c15d86d30dd6 0x1aa414286b90dfe 0x1a340dd869d045a 0x19c432f867d03c2) (w 0x1904332866b039a 0xd4c324864f0cb2 0x6c348835706aa 0x1cf6334865d05fa))) (q (q (w 0x784398c1830375 0x19f433886670cbe 0x1a84357869d0d1a 0x10143cf817509a6) (w 0x17e42f585e3081a 0x189c30d860f0c06 0x19542f3873d0c76 0x189433a86370c8a)) (q (w 0x182c34786190cfe 0x17fc2ef869f073e 0x176c2f786910c62 0xf402080430bea) (w 0x1af435680170036 0xbe417a86d70d96 0xd541a9835105fa 0x24229844f0892))))) (q (q (q (w 0x19040e681ba8d5b 0x196432f864b03c2 0x19f433886650cce 0x1a8435586990d0e) (q (w 0x10143cf817509a6 0x17ac21985e3081a 0x180c30285f90bf6 0x113c224835506a6) (w 0xfc01e800908a6 0x1a4400b85ef0086 0x176c2ef82fd0036 0x18dc322865505ea))) (q (q (w 0x17fc30586190c4a 0x10431882f90bea 0x1bdc339464586a2 0x1bfc36287070d9e) (w 0x8b435282850d6a 0x78434381bb0d32 0x734338865f0cfa 0x196432086650cd6)) (q (w 0x189c31d86490c9e 0x1974322860f0c36 0x1a2c33f86750cd2 0x1b1c35c86a90d3a) (w 0x1bec37586df0da6 0x1c4434886310e0a 0x3ec38c801b0082 0xd4c1aa83570d5a)))) (q (q (q (w 0x1bbc37182fd06a2 0x1c6c38a87090dfa 0x19ce1e186f10e92 0xc6e18d832d0679) (w 0xfe41fd874d0be9 0xc7e179831f07de 0x2842f286010be1 0x107c2ef874d8bf6)) (q (w 0xcf42ed832b082a 0x5d40b3831f0996 0x64311803f027a 0x19fc33a86690cba) (w 0xc6c354869d0d16 0x1ae435586a10706 0x944398432d8086 0x177c2fd86cd0132))) (q (q (w 0xcc420a841b083e 0xcf42ed832b065e 0x64311803f0996 0xcc41fa831e8663) (w 0x1b5400c8623065a 0x197435286b50d8a 0x1a2c33f86750cd2 0xe0c18d86a90d3a)) (q (w 0x1b1c35c86ab0d42 0x1d32196c0430da6 0x107c2ef813d02ce 0xcc419584150836) (w 0xc74265833d0bb6 0x1a841c1831b065a 0x1b5436386b90d56 0x1a9435a86c50da6)))))))) (q (q (q (q (q (q (w 0x643118043007e 0x144c1c1833c865b 0x1a74357809b0d42 0x1b6434683190bea) (q (w 0x1c14388871901f6 0xcb436f86eb0df6 0x1af400c80430c46 0x1bbc37186d70d96) (w 0x1c6c38a87090dfa 0x19cc1e186f10e92 0x177a357c6870d32 0x176c2f7862307ca))) (q (q (w 0xbdc17d80170032 0xbde33286590c92 0x10ac22b830f08bd 0x10ae1ff84230962) (w 0x10ac25784bb08b1 0x7340dd81770857 0x192c318864108ce 0x18a40c986350c76)) (q (w 0x17ec30c86090866 0x17fc302860b0c22 0xfbc1fa83f907f6 0xc6c19e85f5063a) (w 0x183c020803f05ee 0x64311862d0c36 0x199432c86490c72 0x1b1c35c8098863b)))) (q (q (w 0x1b7c0c986d30376 0x1bec30886eb0c12 0x17c448487050c02 0x1c642f285f30e22) (q (w 0x17ec07d85df0c0a 0x107c00286d90bb6 0xcac19784150836 0x186c307831d05e6) (w 0x6401f86230c5a 0x1c2437e86ef0dc6 0x1bc43a4871b0e2a 0x196432486390786))) (q (q (w 0x19c417b831b0cca 0x1abe33986af0cfa 0x184617d801b0d21 0x1c6437f87110e0d) (w 0x1a3416580fb050a 0x1aac3588697047e 0x1b3435c86bb04a2 0xe1436986d50d8e)) (q (w 0x1ba437b8003070e 0x1ad436286cf0dba 0x19f434386930d4e 0x19cc308831d0ce2) (w 0x6c34883830d42 0xf0c37880430d5e 0x1aac11f85cc8c53 0x1a340b886970596))))) (q (q (q (w 0xa14388871901f6 0xaec37d86ff0e0a 0x1a8431486df0dd6 0xe0c1c280030cfa) (q (w 0x10c18e86910ce2 0x19cc35786110036 0x1bbc37186d70d96 0x1c241e186f10dfa) (w 0x1d263a4871b0e2a 0x3fc07c80f10e3d 0xe0c348471f8e92 0x1aac34e86a18d42))) (q (q (w 0x1a5c021801b0d52 0xcf400186fe8d2f 0x6c1658513050a 0x17d62fa80190c46) (w 0x89411f83330d61 0x1a3434b86bf0bea 0x1b6418e86710cfa 0x1b2c35e86ad0632)) (q (w 0x1cac39046d78dae 0x3c41e585b70e3a 0x3fe3a480ff01f2 0x1ab418c80af0dad) (w 0x1c3c38b80ff0d06 0x41437a82bb0e02 0x1be437786e30e92 0x1c7c38c87110e0a)))) (q (q (w 0x19f4338831c8deb 0x1ab6356868d0db2 0x1a9435386990d41 0x1a4e34980430036) (q (w 0x1bfc11f82850595 0x6c1c280030d62 0xcb61968698870b 0xe1c1c282510d99) (w 0x1bcc381832d0d22 0x1b3c36a86dd0dd2 0x1a4c35a86bb0d8a 0x1aee36986c70036))) (q (q (w 0x181405085f31211 0x186c2f8860f0c02 0x177c04c862d0bca 0x19242ed85fb0c72) (w 0x105420d841f000a 0x1a44179832b065e 0xbdc18e86590636 0x1a1c33e86710cca)) (q (w 0x6c00c86230d76 0x1b4c36386b9007e 0x1b7437986e88d77 0x1b1437f86cf0e06) (w 0x1a4c11686b5050a 0x19f40f086870376 0x19ac0e686710cbe 0x193c32c86410cca)))))) (q (q (q (q (w 0x186c313863b0c92 0xd5c32286310c1e 0x1aec1a8835306aa 0x1a0c07f87170e1e) (q (w 0x19d4334865d0d5a 0x1ae434b868b0cfe 0x1bac36f86d30d8e 0x1d2408280410dea) (w 0x1c1437c86ef0dc6 0x1d4c38f87190e22 0x1d9e3b387610eb6 0x1e0c3bcc7790ede))) (q (q (w 0x65417682868f07 0xcc01a8199051a 0xad4129825704b2 0x15ec29042ed84e2) (w 0x1204292847f0edf 0x14fc2a08303060e 0x24142aa854b0a7a 0x23f448582ed0ec3)) (q (w 0x1ebc47a88e50f4a 0x23343dc88e911de 0x23643e488bd11be 0x8bc3ed88cb11a6) (w 0x200c45487e91172 0x202c44f88850ff2 0x207444588911012 0x1fd40a5882910f6)))) (q (q (w 0x228c3f288511066 0x1f5c41888690016 0x22ac42e829d112e 0x8ec11e87c5104e) (q (w 0x1edc0a988bb0472 0x1e3445781491026 0x76c0ee81df0f52 0x16f4438877b0356) (w 0x133426784d10376 0x10d421b84390ee6 0x1e7c0ba83f30832 0x1dfc20684050ed6))) (q (q (w 0x17ec2f584330bc6 0x181405787cd0bf2 0x190430781cd0c06 0x18dc313864b0c36) (w 0x240431887bd0c76 0x46408f8123024a 0x17bc01e803f0082 0x113c224835306a2)) (q (w 0x177c00d800908a6 0x17fc30586190c4a 0xbe417a85db0062 0x1012324c7670c92) (w 0x12222ffc3db07be 0xc5c1ba460b8aee 0x1922336c66d06e6 0x19b42a24649802e))))) (q (q (q (w 0x1564341853d012a 0xd441e385970a8e 0x104c004845306aa 0x1521e3c433085e) (q (w 0x95c30b803300ba 0x9bc34182530692 0x241408381090572 0x178c47e890b078e) (w 0x23bc2f588f511ca 0x182446f85f911d2 0x184c30a88d50c0e 0x8bc30f86211182))) (q (q (w 0x18fc454862b1166 0x2244326889f110a 0x217432e865f1116 0x204c334866b10f6) (w 0x19d433b886310d2 0x19fc428881d1006 0x1a2c4208809101e 0x1f9434b88310ff6)) (q (w 0x1f5c40d86b9104e 0x20a445186c711e2 0x20cc45586d30f8a 0x211445b86df0f6e) (w 0x3446286eb0f56 0x236415d87a5000e 0x6340c78193112e 0x5cc3f888cd0dfe)))) (q (q (q (w 0xa0c14287cd02fa 0xb2c0d381ab0502 0xd5c1aa88710bce 0x192432c86650bbe) (w 0x10c4217842d081e 0x20dc26c84d709aa 0x1dcc3bd87870f2e 0xf42f783d70ed6)) (q (w 0x1ef41a880410c62 0x17ec302860f0246 0x89408c8017007e 0x112422984130446) (w 0x4ac1ef8009089e 0x176c01884330036 0xc63b382f905ea 0x91c0f282e50481))) (q (q (w 0x66c019803503d2 0x82c13981950332 0xfe2b9853c8867 0xc1c239854108e2) (w 0x1224245848d0606 0x10cc48285590936 0x23d447288fd1216 0x1ebc47488ef0f4a)) (q (w 0x1f2446a87b911be 0x22d43ea87df1182 0x200c45387e50fce 0x202c409889b0ff6) (w 0x205c40c88891012 0x2194413887310ba 0x2104426883110be 0x218c4178851107a))))))) (q (q (q (q (q (w 0x223440a8875104a 0x22a43fb889f100a 0x23143e888b90fc2 0x23343db88d90f8a) (q (w 0x71c0e481cb0f52 0x1fc44578885112e 0x93412780af0b7a 0x5a40b6821d0496) (w 0x1e1c09187bd0062 0x4643b587730ef6 0x103c1eb812b106e 0x894218842f085a))) (q (q (w 0x88c26c84d709aa 0x113c22484530826 0x4943b383df0012 0x50c00d82ca8447) (w 0xba40ca4031834e 0xd4145819b050e 0x90412282470066 0x9cc45e8299048f)) (q (w 0x1ebc45c87a51196 0x1f2444f87b91152 0x21d442e87d5111a 0x1fec43188690fca) (w 0x207441d880910a6 0x20cc41388291062 0x215c402883f1032 0x21e43f088670fee)))) (q (q (w 0x228c3e288910fa2 0x1ea440988970f6e 0x221421a84370872 0x13442ff85bd1092) (q (w 0x240425684cd099e 0x5e4125824d0b3a 0x22ec455803102c6 0x4f43de87f1115e) (w 0x6940d381c9026e 0x113c2248143033a 0x494111800908a6 0x1d3c39f42e98ece))) (q (q (w 0x1d7439287550e5a 0x1da438887630e32 0x1dec37b87710e0e 0x1d0c39a871d0de2) (w 0xf141e583cf0f1a 0x1ebc341879b077a 0x1f2434b87b90d1a 0x225c36384550d72)) (q (w 0x1b7c27387a50da6 0x1bac2ce8837080e 0x63415d85ff080a 0x1fc40b986ff02ea) (w 0xa0414182850376 0x113c1ab82cb0356 0x1b74374800908a6 0x1a9435a86c50d9e))))) (q (q (q (w 0x19c433e86870d32 0x1a4432486590cca 0x3f407a82fd0036 0x49408481070206) (q (w 0x47c3bf82e9015e 0x112409187bd0446 0x94c17281d0820f 0xcc01a825703ae) (w 0x8340ca81990336 0x1ee43d787a504e2 0x1f6c138c7df0f92 0x20243fc87e90fd6))) (q (q (w 0x21044188827102e 0x21e4442886910a2 0x22a444f888b111a 0x237c46988c51172) (w 0x44477885d10ea 0x239420384090816 0x13a42028837112e 0x106425784e509ce)) (q (w 0x1ea43db87c50fae 0x1f3422487bd0b7a 0x1e9212bc767089e 0x22f43dc82ed0f5e) (w 0x22e43ed88cb0f92 0x22143fc88a90fd2 0x222c4488809113e 0x644414887b103a)))) (q (q (w 0x2c45188511066 0xa74409889710d2 0x217421a84370872 0x133426784d10bfe) (q (w 0x22ac12b859d10e2 0x16f445d81dd03be 0x8ec09f88af0376 0x1ef408382190472) (w 0x47c0918901015e 0x2422984490232 0xba43e681250446 0x1d82174c767089e))) (q (q (w 0x23d447288fd1216 0x237c46688e911de 0x22a411788d311b2 0x222c405889f1006) (w 0x644414887b103a 0x21a400588511066 0x10e414e8813112e 0x13442ff885d086e)) (q (w 0x114c2ce8871099a 0x2bc17482230012 0x8ec11c8219044a 0x77c0ee81db047a) (w 0x1f5c3f287f50376 0x16f43d487b70f8a 0x240408f8119027e 0x1f3422481230f7a)))))) (q (q (q (q (w 0x148214ec767089e 0x149c23f85738ae6 0x123c181830b0902 0x157424b84890916) (q (w 0x206440588131006 0x21044188827102e 0x21a44858851120a 0x222c47a887911fa) (w 0x2374466889f11d6 0x22e446788d51152 0x234c45a88c51182 0x217416188df114e))) (q (q (w 0x2394205801111de 0x13a42028837112e 0xa7420c84af09ce 0x1f5c3f287f5100a) (w 0x77c3d487b70f8a 0x6ec2de81db03ba 0x8ec11e813f115e 0x114c11282190472)) (q (w 0x1f3417482230012 0x240408f8119089e 0x112409187bd015e 0x21416c429d8ece) (w 0x27404582d300fe 0x165c2ae868311f6 0x23f4483890b120a 0x237446688eb11ea)))) (q (q (w 0x22cc46088cf11aa 0x193c3ef88a90c82 0x197c3f5889f1026 0x1ffc445881d0cba) (q (w 0x202431d86690cd6 0x189c33a880d11c6 0x19fc40d88310ff6 0x20a441387e50c36) (w 0x1f5c307868b0d1a 0x180c34b883311e2 0x1ae442288df0f8a 0x3447787b70bf2))) (q (q (w 0x23943d585eb0d8e 0x1e942f186d3112e 0x1b7c27384e91092 0xfb42038409081a) (w 0x1014375859d106e 0x6340c782bb0bfe 0x1fc40b986ff02ea 0xa0414182850376)) (q (w 0x1e5c14e82cb0356 0x2bc2f786310f7a 0xf402081231202 0xbe401687cd002e) (w 0xd5c1aa835306a2 0x24229844f0892 0xbd42ed85df0036 0x196433286710cfa))))) (q (q (q (w 0x1d9c17482230c92 0x15de2bb853c8c93 0xc1c239854108e2 0x148429185250606) (q (w 0x242c48285550a5e 0x23bc47a88e511fa 0x236446f88cd11d2 0x227c454822f11a6) (w 0x1f9c43a87df111a 0x202442987fb10c6 0x20a4418881d1076 0x20fc40c8833104e))) (q (q (w 0x219c3fb8857100a 0x22443e888790fc2 0x225c3db88a30f8a 0x10dc21c87a91026) (w 0x17fc2de8849110a 0xf6c25684cf09a2 0x22ec2ce89011156 0x5e4125824d049e)) (q (w 0x1ef43f888af02c6 0x72c09b813d0062 0x6940d381c70392 0x11243248143033a) (w 0x88c0048453089e 0xba6092876705d2 0xbfa2bdc57b0911 0xf5c476822387f6)))) (q (q (q (w 0x1054208840f07be 0x6343d248ed85d2 0x1e1c3cb85bd0f56 0x4ac3b587730ef6) (w 0x1d9c3d4842d07ae 0x1e943d587988013 0x2409a81570f22 0x1e0e3c1842d081e)) (q (w 0x1fc43ef87f70fc5 0x1f3c208819f037e 0x6fe3c187b70f7e 0x201c3f881db1005) (w 0x1f443f087f30fee 0x20140df87bd0f8a 0x1edc217841107ba 0x21dc43841bf8f06))) (q (q (w 0x213c41b885f0422 0x218c41c8853107a 0x217c426400990ea 0x20dc438883d10ee) (w 0x24424820f042e 0x22e446c88c48013 0x86411e88af119a 0x21fc4508894826b)) (q (w 0x22dc0abc8671156 0x236442088c510ae 0xa0441388cd1062 0x6cc0dd82cb11e2) (w 0xfe4189802f08da 0x20dc1fb8849082a 0x48c3de87c507be 0xba43c187b707ba))))))))) (q (q (q (q (q (q (q (w 0x22ec0ab88568627 0x76c0ee88af0566 0x1f843f983130356 0x48c3de87c50fa2) (q (w 0x104420783dd10e2 0xfdc42487830f6e 0x15e427b431391da 0x145c27d851502af) (w 0x14fc2a08303060e 0xf742ab85470a7a 0xfdc208840f07be 0x128a2d7c5af11da))) (q (q (w 0x128e4118303094e 0x23b40d980af0625 0x7740dd4313824a 0x20c441388191026) (w 0x21ec43188511082 0x21c4454889d1122 0x85c09f8135106e 0x11b40df8313041e)) (q (w 0x23b40d9846908d6 0x21440c8431387be 0x1d04448887b10c6 0x21c40dd87cd03be) (w 0x8ec11e813f0286 0xf7c09582170472 0x11340da8411081e 0x24040928119096e)))) (q (q (w 0xf7418981230f7a 0xbac14341918ece 0xd40cc828d032a 0x7940f481eb0066) (q (w 0x11c2105c2b70416 0xc3c23984ff02ae 0x122424584910606 0x82c482855f0936) (w 0x23f43d7890b0f4a 0x23ac3e488f50f72 0x1f9c46e87d50fbe 0x200c46888bd0fca))) (q (q (w 0x204c45f88c30ff6 0x206445888091016 0x209c4538897102e 0x22344188899113e) (w 0x20bc42b80091082 0x22cc41288671152 0x2244460881510f2 0x23343a082d7100a)) (q (w 0x71c0e481cb0fee 0x2bc2de87f111ca 0x5a40b6824d049e 0x1f840c888490596) (w 0x1ef441b87c50fa2 0x46409181251202 0x143c288800f0036 0xc4c0da844d096e))))) (q (q (q (w 0x10b421787830f6e 0xf741ef840f0822 0x4ae3b3812b07ae 0x1fec42b885b1011) (q (w 0x1f4443c87e710ce 0x1f7c3a087c51122 0x6740e381cb0f7a 0x1fc4127824d043a) (w 0x2124108883702da 0x1ea43db80af042e 0xffc3c884090f3a 0x114425884b7079a))) (q (q (w 0x1e240b48447089a 0x1de409581630efe 0x23e42258310879b 0x216e2cc84f68f3b) (w 0xc1c24084fb08fe 0x14f429f85410606 0xb6a2a5c54b0aae 0x205a208c3e1088a)) (q (w 0x1fec4188809104e 0x1f4442887e71082 0x1ee443a87c310c6 0x1e8444f87ad111a) (w 0x22e43c687df1152 0x65c462877b08c2 0x107c46c87730fe2 0x225c466876b0f22)))) (q (q (w 0xfb41f98309106e 0xfec25684d709b2 0x934108816d02d2 0x22bc09581630efe) (q (w 0x71c0d9821d079a 0xba405781370396 0x219c2e343138ece 0x224440288791032) (w 0x1f8c45188130fee 0x1fc43ef8897086e 0x11844378411106e 0x8440b683e1088a))) (q (q (w 0x22bc45d88ab049a 0x7240e3821d079a 0x1ea43db87bf0f9e 0x5a405781370b7a) (w 0x58c095877f0f12 0x1d9c10b83131092 0x22e445445c78ef2 0x234c44888c5113a)) (q (w 0x23bc43388df10f2 0xffc40988e50e16 0x167420b847908f6 0x22bc1278211106e) (w 0x7240d9821d079a 0x1ef43e287d10626 0x1ea43db819d0b8e 0x5a405781370b7a)))))) (q (q (q (q (w 0x58c095877f0f12 0x7920c8c7790ece 0x9140f5824105de 0xa2c1468033006a) (q (w 0xade14c82b7050e 0x11cc27e885b08e1 0x148c29385690616 0x24142ad852f0a42) (w 0x23d447e890b056e 0x22f446e88cd11d6 0x230446388cf11aa 0x229c44b87df116a))) (q (q (w 0x200c44c889f0fd6 0x2024405888d0ff2 0x21a440e887510ba 0x20cc429882910c6) (w 0x215c418883f1076 0x21e440c8867104e 0x22743fa8891100a 0x8bc3ea88a90fca)) (q (w 0x237c3dc88d30f92 0x23943d088ef0f5a 0x11e423d87911026 0x5b40b4841708ee) (w 0x22bc127824d0422 0x71c0d9821d079a 0xc4c42481cb0392 0x6742e387bd042e)))) (q (q (w 0x1dec3c684d1099a 0x6441ed876b0ee6 0x58c3bf80af026e 0xff20b1c7670256) (q (w 0x10ae174842b05e6 0xff61fa841b0679 0x116c18384010856 0xf6c259816308ae) (w 0x6cc18985c70322 0xba409583cd015e 0x106c294833c879b 0x23e2294c2e907ea))) (q (q (w 0xba4294884b0602 0xfbc1fc842a8603 0x109c18384010602 0x60a213c5290846) (w 0x4440dd4401834a 0x224443d43018802 0x8ec11e80110e82 0x6c09282cb0472)) (q (w 0x77c3bf87bd0f12 0xc040b08167033e 0x23e41ff81b50f9a 0xbcc29488710aa6) (w 0xf3409584270802 0x1fd2215c2e90ef2 0x1f5440c87e5100a 0x1ee441887c9104e))))) (q (q (q (w 0x1e8443d87ad0296 0x22743c688511122 0x2174454877b10d2 0x1dac11c81350ee6) (q (w 0x21fc00d81190596 0x22ec45588a1112a 0x1e443de88af1026 0x67c0d581dd0efe) (w 0x1334097816102ce 0x1f1426343138ece 0x1dac3bf88f10ee6 0x1d9c08c811f0376))) (q (q (w 0x238c4188827098f 0x8bc454889d1122 0x1ef442488cd11b2 0xc040d082190502) (w 0x23e409784d10626 0x1134235846d07d6 0x4ac29484010856 0x6ea215c3cd10e2)) (q (w 0x218a47cc18302ea 0x2104448885110f6 0x4941658837029e 0x20c4174833d005e) (w 0x1fcc4038819104e 0x1edc3df87d30fc2 0x1e2408c85bd0f52 0x1dfc3e688031026)))) (q (q (q (w 0x6ac0ed81dd03be 0x10dc47c8161034a 0x10440ba83f50836 0xf84221844708c6) (w 0xf34438812b0856 0xb2a215c7790ece 0x23e60d583e18036 0x1f8440a88050fed)) (q (w 0x1efc41787d3104a 0x1ea442687b7107a 0x1e3443b879b10be 0x1dcc44f877b111a) (w 0x5cc3b5877f112e 0x22a43b38119023e 0x20dc46688d9045e 0x1fc418082130502))) (q (q (w 0x100423287cd11f2 0x13641f683f7032e 0xfec25684b709ae 0x21c4095842b044a) (w 0x1f12215c2e9079a 0x20c43db882711e2 0x215c3d288410f56 0xbfc41b8849080e)) (q (w 0x63409f84ab0612 0x227444844ad85d2 0x8bc41888a911c6 0x131c42484d1104e) (w 0x12b41f783fb0f3a 0x228444a887f10ce 0x234c46288b71156 0xa0c47288ef11be))))))) (q (q (q (q (q (w 0x1e5c0dd813f0222 0x49448081830f7a 0x112c228847b0246 0x5dc20b841f088a) (q (w 0x4ac1e688710856 0x1dbc21e412b8ece 0xc0c185843f0a4e 0x141427b84f909fa) (w 0x1f243dc87af0f4a 0x2334414855b11b6 0x230c41f88d51066 0x229c43388b110ae))) (q (q (w 0x223c0f3889910fe 0x22743cd88971116 0x22a43c6886111c6 0x22f4117877b1062) (w 0x21242688773104e 0xfec3ce876b098e 0x9fc092811907de 0x6ec0c6887102e6)) (q (w 0x47c476877f0502 0x234c09184450f7a 0x11ec47288ef11be 0x6c05782cb0506) (w 0x128c29143fb8ece 0x156c34185210412 0xd0a2cbc5970a56 0x12941a084a70ad2)))) (q (q (w 0x208c1bcc3790702 0x241408482070d06 0x187c30a86090b2e 0x1974326863d0c5e) (q (w 0x19d447e86691216 0x200c475867f11ea 0x2334345868d0fbe 0x1a5c3f5880b11ba) (w 0x1fe43fa88cf11aa 0x20ac3f288c10d72 0x22cc11786c71012 0x1b4c40e88f10fae))) (q (q (w 0x20a43e288a9112e 0x1edc44e88a30dbe 0x1eac44786eb1066 0xe443f82bb108a) (w 0x219c37f88590f4a 0x212420384090bbe 0x176c2568003106e 0xcf4255830905fe)) (q (w 0x224c441886b07f6 0x231445b88ab1142 0x239447788df11a6 0x11e423d87bd1026) (w 0x494091844508ee 0x24043cb80190c46 0x63c0c6887102e6 0xa0c14081bb0326))))) (q (q (q (w 0x6c05782cb050a 0x19f400b85ef0f9a 0x1d9c174831d0ce2 0xf6411184108f2f) (q (w 0x10a4185845d08ae 0xba447687970846 0x108e2ba853c8f2f 0xc1c21f8541087a) (w 0x1224245848d0606 0x237c47788e50ab2 0x229c45888c311aa 0x127443b88871136))) (q (q (w 0x20f4426817f10be 0x200c4128813105e 0x201440588151032 0x1f843f387f70fbe) (w 0x1ebc3df87a50fa6 0x1ea43fd87b90f6e 0x23c43cd88090f86 0x1dec413878d102e)) (q (w 0x22f442087731062 0x6e444b88cd0ed6 0xfb4230846308ca 0x167441b84d709b2) (w 0x107c2a987f105b6 0x1f343bf879705e6 0x49408f811911da 0x634438817304fe)))) (q (q (w 0xa0c14081bb031e 0x1d9c00d80af0596 0x15dc21e479785d2 0xc0c183843f0a82) (q (w 0x141427b84f909f6 0x155c3dc87af0f4a 0x23bc46d88e50f92 0x235441988df1052) (w 0x22c442b88c3107e 0x226443f88a710ce 0x225c445888f03ce 0x22a445688e3113a))) (q (q (w 0x1e6c45e822f1062 0x131c3c684d1104e 0x49408f877f05b6 0x2bc438817304fe) (w 0x48c3de81bb031a 0x1dac3b9877b11b2 0x1822263c7670232 0x1854341882306f2)) (q (w 0x241430f8109040e 0x23f42d7862f1216 0x193447a88e50c7a 0x237c32e88e911de) (w 0x230433a88d50cd2 0x1a34459822f0cfe 0x227434b88a90d16 0x223c44b87df0d72)))))) (q (q (q (q (w 0x21fc0d887e70d8e 0x219c3fd88030da6 0x215c404880b0dbe 0x210440e86eb0fee) (q (w 0x20a441582bb0fc2 0x19f437f87d11062 0xc3e288271066 0x1edc40c88450ce2) (w 0xc742f7833d0072 0x10bc3c181bf106e 0x131c1ef8415085a 0x224c441886b10b2))) (q (q (w 0x231445b88ab1142 0x204c46685df11b2 0x21242ed87bd0fe2 0x11a4235846d07d6) (w 0xfdc1fc84430896 0xa0414182850f2e 0x21c4165818f0326 0x2bc0dd827f02e6)) (q (w 0x494091801b002e 0x188e17480190c46 0x13b42ccc5990911 0xc0c18384ef091a) (w 0x156429e853f0a82 0x242c48285598a92 0x23bc47a88e511fa 0x230446a88df11d2)))) (q (q (w 0xadc44d88a7116a 0x21a443a885d110e 0x20c4420885110c6 0x203c41388131006) (q (w 0x202440d8817103a 0x1f9c41987fb1052 0x1f0c42a87d1108a 0x22f443c87b910ce) (w 0x1e84423888b0f5a 0x1dec454878d113e 0x1f7c46c8773045e 0x119444b88cd0ed6))) (q (q (w 0x13641f6846108c6 0xb6c2ce84d509ae 0x71c09181190fe2 0x69c45781cb0392) (w 0x93c126813d0f22 0x47c0d988ed0efe 0x92c44284cf106e 0x49409586230306)) (q (w 0x15cc276459d8ece 0xc0c18584ef0a4e 0x140427b84f909fa 0x1e9421989050ab6) (w 0x1f543e487b90f5e 0x242c3fc88030fd6 0x207447e88091016 0x20cc475882911ea))))) (q (q (q (w 0x235442288dd119a 0x230442c885d119e 0x21f445a886b10da 0x227444c888f114e) (q (w 0x21e445487f51116 0x1f7c43388b90fce 0x1024205870b118a 0xc4442488d3080e) (w 0x23bc3e884d711be 0x204c47287c5112e 0x11e423d87bd04b6 0x20dc2ce844508ee))) (q (q (w 0x1ea444287b7099e 0x16f4125824d049e 0x4f40c188ed115e 0x69c0e381c90396) (w 0x46409586230366 0x24040928123023e 0x182c27646238ece 0xc0c18784ef0922)) (q (w 0x140427b84f909fe 0x4ac44284310abe 0xa6413982468a03 0x23f44858501120a) (w 0x22f446e88eb11ea 0x22c445f88c311a2 0x22643d788a70f4a 0x21743e4888b0f72)))) (q (q (q (w 0x219c43687d510f2 0x21043ff88570fd6 0x2074418880d1026 0x205c41488271036) (w 0x1fec42288091066 0x1f7c43587e710b2 0x1024205887d0fa2 0x223c3e28897080e)) (q (w 0x1d043db825b07fe 0x1ea421882d7119a 0x23940e381c90396 0x93c05785bd110a) (w 0x21240b4824b049a 0xb2c3de87f1106e 0x12dc2878511001e 0x111c22684510962))) (q (q (w 0x6c0958623036a 0x494091811f0232 0x6ea311c7671202 0x14820dac13f0286) (w 0x149427685798af2 0x1504181830709de 0x15542a4853d0a7e 0x239447e890b120a)) (q (w 0x82c47488ef11ea 0x23643d288df119a 0x1ee411787af11a6 0x1f4444f87c31152) (w 0x200c43c87e71116 0x202440588670ff6 0x20a4420881d10ae 0x211441388331062)))))))) (q (q (q (q (q (q (w 0x21ac40288591032 0x1f8c45e887d0fee 0x228c3e784e3111e 0x225c3df88ab0f1a) (q (w 0x1edc45d877b110a 0x204c125824d049e 0x20dc45787730fbe 0x7240e581830f52) (w 0x118c23281a7038e 0x212c2b0876b08c2 0x16f4424877f0fe2 0x10e41f485290376))) (q (q (w 0x105c20d8435086e 0xfc41f983f5081e 0x24040da862302ea 0x46408f8123024a) (w 0x188e17487670256 0x13b22bac57509ed 0x10c4442456f8ade 0x4ac097823305b6)) (q (w 0x6ac0b683e082eb 0xa1c173819487c3 0xcc01a828b0336 0xa6c0e881d503ae) (w 0x59c0b0820d03af 0x4a40d581a5033e 0x11fa0cdc409080e 0xc3c24084ff0aea)))) (q (q (w 0x122424584910606 0x66c48284970abe 0x1f243dc87af0f4a 0x1fa43f587db0fbe) (q (w 0x202c40987f91006 0x205c40c890b1012 0x20c447a882711fa 0x237444b884111d6) (w 0x234445e889f10a2 0x22fc46188a910d2 0x222c45888b310fe 0x21ec45388c1111e))) (q (q (w 0xb0c16b88cd0e82 0x8ec11e801110ba 0x6ac41b83e10472 0x5b443881dd03b6) (w 0x3c47285110a1e 0x102c204840703be 0x1f5c3f287f5100a 0x16f43d487b70f8a)) (q (w 0x4a40b3877f0f12 0x12c425b85290526 0x111c3de816102ee 0x69422687cd033e) (w 0x463bc87670c46 0x122c27a856f0911 0x12042438303061e 0x221424b855108fe))))) (q (q (q (w 0x2064409812b0466 0x202c40181dd100a 0x20ec4188827102e 0x223c43f886910a6) (q (w 0x231c45988a9113a 0x234c2878235117a 0x3c47288ef11be 0x21740b6887103be) (w 0x83c424840b0462 0x1f5c3f287f50022 0x16f43d487b70f8a 0x4a40b3877f0f12))) (q (q (w 0x12c425b85290526 0x111c3de816102ee 0x69422687cd033e 0x1de43b3862303b6) (w 0x1ee43d787a505c2 0x1fac3ed87df0f92 0x242c40487f90fd2 0x23d441388fd102e)) (q (w 0x237441d88eb1062 0x21a446782d710a6 0x223c458887f1186 0x22a444c889d114e) (w 0x231c43d88b31116 0x217445e884f10ca 0x83c11882351092 0x209441788390022)))) (q (q (w 0x1f943fa8805102a 0x1ea43db87c50fae 0x102420587890b7a 0xa4c3bf8129080e) (q (w 0x6ac0bb816702c2 0x143c258816d10e2 0x1ef425b85290a22 0x11343e6819f088e) (w 0x23bc46f88d3034a 0x188c0ef800f11ca 0x1372149c7790ece 0xc3c26f84910af6))) (q (q (w 0x13dc27c84ff0606 0x242c48285030abe 0x237447588f511fa 0x1e9446888bd05da) (w 0x1ebc44b88bf1186 0x229c3dc889f1162 0xb0c42e87c91116 0x218c43487db10f6)) (q (w 0x21043fc88510fd2 0x2074418880f1026 0x21fc41388a91036 0x223c01b88b31052) (w 0x1dec40588c11066 0xb5c46687fd0e82 0x8ec11e87730fea 0x1dac2de87e50472)))))) (q (q (q (q (w 0x240441b87d70292 0x8cc3e2801b0232 0x1e0c40188850f6e 0xf5c216842f0862) (q (w 0x1ef43e688e50526 0x143c288800f0a52 0x111c22684b1096e 0x5dc0b381610256) (w 0x76c0d581a5033e 0x5b443881df03ba 0x1372223c7670c46 0xc1c26f8541007e))) (q (q (w 0x13dc27c84fb0606 0x225c28188e50aae 0x237c44f885d11de 0x1d5c00988a910d2) (w 0x8e411d823d026a 0x77c0d5816702c2 0xacc428846d07be 0x222c1fb840f02ee)) (q (w 0x1f443f087f30452 0x1ef43c187b70f8a 0x204c0ed819f07ba 0x221411981dd08d6) (w 0x1e1c0b6812b0862 0x4643b587730ef6 0x111c47683f9067a 0x1d9c1eb8623082a)))) (q (q (w 0x59c0a4422985d2 0x5260d581a502da 0x1f9c48287d504e1 0x23f43fa890b0fca) (q (w 0x23a440e88f51016 0x4c41988df1052 0x8ec11e82290ffa 0x1e1c2de81490472) (w 0x4643b587730ef6 0xcf440987d1005e 0x11a423582330f8a 0x22143db83f707f2))) (q (q (w 0x1e0c47687bd1006 0x1054216842f0862 0x4ac1eb83dd07be 0x5dc0b6816702c2) (w 0x76c0d581a5033e 0x111c31181df03ba 0x22f21ebc2e90ece 0x22a445c88cb03ae)) (q (w 0x83443d888b113e 0x1ebc42887a510c6 0x1f0c41887b91082 0x1f5c3ef8905104e) (w 0x1f943f3890b1032 0x1fcc3fa88fd100e 0x23a43f0880b11ea 0x20a446f87d3103a))))) (q (q (q (w 0x1f3440188971026 0x10d421b8833097e 0x1184231846510de 0x20dc3fe83d90886) (q (w 0xbec259842705b6 0x76c0d2819f02ee 0x5b443881df03ba 0x8940d58447115e) (w 0x1efc11e823b0472 0x4e42de87a90f6e 0xf5c3bf878902ce 0x1de43b3862302c2))) (q (q (w 0xff617483fc8967 0x9640e882ef04a5 0xa34019803503aa 0xa6c15a82870516) (w 0x229c45a88c7117a 0x20c43ef814b0586 0x20643fc88270fd6 0x1fd440e88051012)) (q (w 0x20cc42887e51052 0x1f2400588690faa 0x242c3dc887f120a 0x227447e87ad111e) (w 0x22a446c88f50f42 0x4d446688e90f1a 0x11b446f877b1026 0x4c3b9846908d6)))) (q (q (q (w 0x217444282f30aa6 0x13443de84270ed6 0x10441ed84cd099e 0x12cc1fe879105b6) (w 0x8e411d823d0272 0x5dc0b3812b044a 0x7740ed81a5033e 0x111c457816d10e2)) (q (w 0xf5c3bf87890356 0xba43b3862302c2 0x4e631183e10ef2 0x1ebc47a826d0f49) (w 0x1f0c46f87b911d2 0x231c3eb87df11a6 0x1fd445a87e50fce 0x227c40588a7112e))) (q (q (w 0x20a4445881d1132 0x20fc431883310f6 0x219c41d885710a6 0x223c413887f1062) (w 0x22a4403889d1032 0x232c3f088b90fe6 0x204c40188bd0fa6 0x118423184650f9a)) (q (w 0xfc421a84370872 0x12e40ba8849084e 0x6940cf817705f6 0x5b443881dd03b6) (w 0x83c0d58447115e 0x1ea43db87bf046a 0x59c09c81170b7a 0x5841eb877f0f12))))))) (q (q (q (q (q (w 0xbee3bc87670c46 0x23d447e890b052d 0x236446f88cd11d2 0x225c45a88c711a6) (q (w 0x222c44c889f114e 0x21343ef886510f6 0x20c43fc883b0fd6 0x205c40d8827101e) (w 0x1fd4419880b1052 0x1f5c42887e5107e 0x1ee443f87c310d2 0x1e8444e87ad111e))) (q (q (w 0x1dec45c878d1152 0x200c45e87731196 0x119442e876b0f9a 0xfb41fb846108c6) (w 0x14ec26a84d709b2 0xbec1fe879102ea 0x4bc1078231046a 0x5dc0b38139022e)) (q (w 0x21c40ed81a5033e 0x6ac22388af02da 0x188c0b083d70efe 0x156447241398ece) (w 0x231c46988df11de 0x222c44c88a7116a 0x20ec426886510f6 0x207441388131062)))) (q (q (w 0x20cc4058829102e 0x21443f2883f0fea 0x21fc3e188690fae 0x22743d6888f0f72) (q (w 0x22e43c688a90f42 0x22f43b988cb0ef6 0x21743b587cd1006 0xfb41fb846308ca) (w 0x1e440ba853b09aa 0x76c0d2817702ce 0x5b443881df03ba 0x1dfc0d58447115e))) (q (q (w 0x4e4311816107ae 0x8d4118812f022e 0x1d9c0958233110a 0x14f42b684dc82eb) (w 0xc0c183853f09c2 0x152427684ef09e2 0x234c46f88ef11ca 0x226445388b5118e)) (q (w 0x21ec42e888b0a0e 0x20ec429886310d2 0x209c447883110fe 0x201c4548819113a) (w 0x1f8446587f31172 0x11943e98803117a 0x1f34424881308c6 0xfcc21b83e90a52))))) (q (q (q (w 0x1edc3df817507e2 0x8d42de88850f52 0x4bc10782310466 0x5dc0b3812b022e) (q (w 0x77c0ee81db034a 0x111c457816d10e2 0xf5c3bf87890356 0x1d9c09c862302c2) (w 0x108c26e41ab8ef2 0xc0c18384df0a82 0x14b429085230a4a 0x227c45481350aaa))) (q (q (w 0x21a443d885d1116 0x20c4420885110c6 0x23bc40c88e5104e 0x1fcc44b88df100e) (w 0x8ec11e84bf0eae 0x200c0a487e10472 0x118c01787d3106e 0xff43e684ab1026)) (q (w 0x10dc21c83e90a52 0x5dc1f883f50836 0x77c0ee81db034a 0x4e4223816d10e2) (w 0x1ea43db87bf0356 0x1dfc3c481670b7a 0x1d9c311816107ae 0x21ea3bcc77905d2)))) (q (q (w 0x152c0a58897114a 0x202c41388031062 0x20a4402881d1032 0x1f9441988510fea) (q (w 0x21fc3ea800b10d2 0x23943dc888f0f92 0x22a447787ad113a 0x204c09a88df0f42) (w 0x11b4186885d0f1a 0x8e411d877b08d6 0xbcc1f087730aa6 0x13343de84270ed6))) (q (q (w 0x1e4416d841107b6 0x67c0bb81670ef2 0x21c40ef81dd03b6 0xf5c3bf844702da) (w 0x6ac09c862302c2 0xf820d5c2e90ece 0x6aa311c623044a 0x5e4311c6230232)) (q (w 0x104e209862282f3 0x188a20cc4190c45 0x14311441d883a 0x12be2578622800b) (w 0x188a25ac4b50c45 0x12f431144bb8976 0x13962728622897b 0x188a273c4e70c45)))))) (q (q (q (q (w 0xba418244e989d2 0x188e3118005096a 0xfe431143ef87de 0x1420e83148c47) (q (w 0x12f420984af0976 0x118425ec3ef0832 0x118e23184bc88c3 0x1daa232c4650979) (w 0x1dfa3b5c11907de 0x20da3bfc11f0826 0x1d9a41bc125095e 0x1dee3bd876b0ee6))) (q (q (w 0x1dee3bd878d0efd 0x1edc3d4879b8f36 0x15e421e47bf8f7e 0xc0c185843f0a4e) (w 0x1574244848b091e 0x22c446188d5119a 0x5fc24e82c3114e 0x214c3ef87a510c6)) (q (w 0x1ee441e87e70f5e 0x204c41787fb1006 0x2094404880b0f86 0x205440b88f11032) (w 0x1fdc4188805104e 0x23bc3f0884111be 0x63c3e981b9112e 0x5cc45e88e5031a)))) (q (q (w 0xa0414181bb0f9a 0xb2c3f88183037a 0x12d425d81491092 0xfbc20984190c46) (q (w 0x118425e8179083a 0x139c23188370f36 0x6c23284e90f7e 0x49408c80190246) (w 0x6210cc2190033 0x8ec00c42398472 0x8f611e80188477 0x6209fc13f0031))) (q (q (w 0x6d400c41438286 0x86425d88ae8033 0x8ec2738896915f 0x4fc20c8790912f) (w 0x50c31187cc827f 0x76e0ed80188f9b 0x620eec1dd0031 0x1e843bd401983be)) (q (w 0x118c401413f827e 0x13a447241db83b6 0x10743fe48e58032 0x5e4257823d0432) (w 0x8e425a823b024a 0x1eb409f40198032 0x23be47788e48f5b 0x1eb200cc0191065))))) (q (q (q (w 0x23bc46f47b98f72 0x20a600c882891bf 0x234a3dcc7c30f71 0x20a440d48d391be) (q (w 0x1ee43eb87cc9037 0x119425d822e8f73 0x203c0ed422f91a6 0x1f943dc481b9036) (w 0x8be11788a88fcb 0x1f923fcc81b0ff1 0x227c44b47f58fea 0x1fac3dc422f845e))) (q (q (w 0x202c0ed47f98ff2 0x8bc44547f58fea 0x1fe423087de9117 0x205e40b87f48ff3) (w 0x1fd63fa88291039 0x205a43cc88b10f1 0x7744094817904e 0x20c440b47f58fea)) (q (w 0x205c4208836902f 0x218e431885190a2 0x2146428887910d1 0xb0a43ac87510c5) (w 0x218e431823b02f2 0x2146428823910b9 0x21d643a822f1119 0x2212453c8a710c5)))) (q (q (q (w 0x22ba43ac87509ca 0x2304453c8a7116a 0x229c46988c69183 0x233e46788c0914f) (w 0x230646088df11a9 0x229e45384651179 0x233246ec8dd119d 0x2392460c8c1047a)) (q (w 0x23f447a88dd11d6 0x166426e490b9216 0xc0c18584df091e 0x14b429085230a4e) (w 0x1064311841d0aba 0x12d425787f503ba 0x12ec1f788510472 0x241211ec23d1182))) (q (q (w 0x229a11ec23d1216 0xa6e11e87f90536 0x8f445382b510e9 0x119414388a6856b) (w 0xa6c10c81250246 0xa2e1458219856a 0xa2a10cc28d0431 0xd410c40338066)) (q (w 0x75601981d4806b 0x74212cc03504b1 0x1fe408c84610536 0x7560ea81230286) (w 0x47c27282b504a5 0x9640bc812510ea 0x964177823c84b3 0x3aa)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 96 := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 96 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
end VSplitC

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27C (f : Nat → Bool) (h : Replay.Sat f 96)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 96 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (96 : Nat).testBit z.val → z.val=5 ∨ z.val=6 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b2,b3] at ok

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem V36Whole.caseC : V36Whole.H3 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplitC.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
  have b2 : total l z d 2 = true := by
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b3 : total l z d 3 = false := by
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j1.mp (eq.mp a))
  exact block27C (total l z d) result b2 b3


namespace VSplitD
open Replay
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 := a0
def a0 : List Nat := [1879213191]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 2 s0 1158 (Replay.Compact.unpack 2 1158 4296278022)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 160 := by
  have h := step0 (init c) 1159
  rw [show get s1 1159 = 160 by decide +kernel] at h
  exact h
end VSplitD

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27D (f : Nat → Bool) (h : Replay.Sat f 160)
    (b2 : f 2 = true)
    (b3 : f 3 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 160 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (160 : Nat).testBit z.val → z.val=5 ∨ z.val=7 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b2,b3] at ok

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem V36Whole.caseD : V36Whole.H4 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplitD.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
  have b2 : total l z d 2 = true := by
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b3 : total l z d 3 = true := by
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (CertV.slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  exact block27D (total l z d) result b2 b3


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := V36Whole.main V36Whole.caseA V36Whole.caseB V36Whole.caseC V36Whole.caseD
