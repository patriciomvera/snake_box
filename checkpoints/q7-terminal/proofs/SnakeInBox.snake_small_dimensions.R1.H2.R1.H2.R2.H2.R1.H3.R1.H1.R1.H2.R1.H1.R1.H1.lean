import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib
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
namespace VSplit
open Replay
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 := a0
def a0 : List Nat := [5100635271,9395602569,9395864715,39460635789,43756127375,3490022545,4026893459,7248118933,11543086231,5637768345,6174639259,7248381085,13690832031,20671923364,22819407014,27114374312,22819538090,27114505388,27114767534,391706724463775440137487536,53957919922,55031792820,57179538614,61475030200,3228670945582637653257380627641,178140481815738,195732667860155,230917039948988,160547756868797,21208925375,28725118145,20669891779,24430216389,28725183687,21206762697,28725576907,24427988173,28722955471,398961164933269543421543633,55568729299,58790347989,63085839575,21745796313,24967021787,29261989085,178142092428510,208928418006239,244112790095072,173741896598753,23356671203,24430413029,30872863975,22817637609,24430478571,30872929517,23354508527,30873060593,24428250355,30870701301,408633752081824888564286711,57716475129,65233585403,23893542141,24967283967,31409734913,22817703171,195736425956612,208930565489925,261707123623174,191334082905351,24967480585,25504351499,33020544269,27652162831,28725904657,30873388307,27113129237,28725970199,30873453849,27650000155,30873584925,28723741983,30871225633,427976565483924520178877731,62011966757,28189033767,29262775593,31410259243,27113194797,230925093012782,244119232546095,261711418590512,226518455518513,29262972211,29799843125,33021068599,28724004153,31410718011,31947588925,33021330751,30871749953,37316953411,39464437061,43759404359,39464568137,43759535435,43759797581,3822993396831870252159535809870,437650461001039,40001701201,40538572115,41612313941,48054764887,44297192793,44834063707,45907805533,48055289183,6391138,55035856228,57183339878,61478307176,57183470954,61478438252,61478700398,546468121146503971635070320,4496476307207549783285581415793,459649822459250,477242008503667,512426380592500,442057097512309,55572858231,58794083705,63089051003,55033824637,58794149247,63089116545,55570695555,63089509765,58791921031,63086888329,553722561615998074919126411,56109729165,59330954639,63625921937,55033890195,459651433072020,490437758649749,525622130738582,455251237242263,57720604057,58794345883,65236796829,57181570463,58794411425,65236862371,57718441381,65236993447,58792183209,65234634155,563395148764553420061869485,58257474991,59331216817,65773667763,57181636021,477245766600118,490439906133431,543216464266680,472843423548857,59331413435,59868284349,67384477119,58792445377,62016095683,63089837509,65237321159,61477062089,63089903051,65237386701,62013933007,65237517777,63087674835,65235158485,582737962166653051676460503,62552966617,63626708443,65774192093,61477127647,512434433656288,525628573189601,543220759234018,508027796162019,63626905061,64163775975,67385001449,63087937003,65774650861,66311521775,67385263601,2098674,6292979,2295285,6489590,882108939899982128676850989852383313528312,185757468153,578279212540,578816148989,579353085438,108037633,106726914,105416195,104105476,102794757,19635690198174948502402635433346571,19635690198174948502420228158162469,2396934838644402893361844258360,287800680329158290048582,17656087497169634888,37330211983593440848,1108698412464112620919166694747531249258,57184502513531422320,1129129475248206984700501231231,2507594167127280133691147908,168281795932565430708164212941391493]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 1158 (Replay.Compact.unpack 512 1158 17408762866707831512616075909723243826219951683134547138245501417211130297950745214007196554485173397622492700808369938550786485323198475145940487872630184056027175106291873396886469824724131707399875264451969271729167169632384847119811202249216954464880039498254738666846819025608441156186324247946121871541177257972182004644815212610814296999517683769005781635501661879201177716737528052924404438534754401725388722764196169205598957068238535578137439924490003475630873813540398278948061475452647580839721949236320935484294806831692864746385739238758696709049053595154663604218544340495497037200232265694058113183649580027430243126390119174349187511584646012270524257636485745062728182317236130598432743549316366451060257761498744717926114007467541417573850750070990728689427927210479190918037868310574365793209334028579626027685727300629202613458133164880827681020540196182068169165780054514526145867534962473390101216711715575744441142951527992654944460847078658385412431641587762411390913922824779533225298507263229243603630700540391249393686868514521887030870190924267106368792177670546377223228913296462265997717089441927698130827541153707743484745606472560187788197910125858377839149561276950252125808524042670546664979112613478801052706216914610429666624777296224109397484434318596144983325680852481872182692319110264526357175570089835477690053349975260459391363816393938762722856224307961452350284135739921867586457128543839932667909019897282312474703009948373902914120795637689515373185064726761695762550774205561838153822578306729063542287600670237377228810363783825630343330877099147938273309181600325973763749263065333940133845967516647565834311269537351814280592999402517038129078795710807103545618966234189878054696386409379514536130131750423491884191019196759990598639883342821332592843929181665145268305060833918659035754777761178211096205195653956383230135965980233331006231124163540843855254260603489943075613369433911508819795615836593665531752112675281381400774918974456143044445976786999621550514264560655801518473266531601920221929425857648377132271051856077401657866536829429244843048561892435657370965686649633674101229172232174626247243829768205870335952936657715943770970598518490489046723207354753436755385287061100273561926534524280087422843951583814370244356567284952273664483545550944116546661175538145363200376455943685006807490225761529438767523747882058778670627321287907977965462298587454080581009871982726824240144696919339909631936680259878549963221648038555339129033727528783101356231321920856429761642939453169652338426411099219338169266589205873916892483865249282763198553332981201086643273198992245280510924232420131490145914821387006512327408292808902078601301424702930899003588595167228695728907917503551828145487556150550968457025609399262061168100033705910184679031419644495600444706362328556415901759205191921942503931203560480359678698014505682901287530639539342192787807989446821738583136669026540853864918145794398038570901394425576258280030293442386226680613727559626846148138571187348373462784050673932363586706491472933839711524228573338180313627678147556900126549326551706339474137118112788970466962170498849954502500712966655039884591190472586849389295440182882675380764331073112089215711983654326893779670727220884806106393964721196171277271872615666764935735092529574589862966756812876618713410437733149434970389210404086297493925882405403638096535172944945829759927716826270354255474929446301759315523733617471988756964662042898965472222862942148457307682090342742179848297649777403282048391973926757855045533758632614409670203999586820936881460206396252487686)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4561287216400027,270386989952405704541853,9141794716706493587585687549339422443100073162920920790,19353593214428036443789411747548,37401737595740784382,19635630762543886825346844531951363,8519622296585776552528016186672906,9493217590986012566728673652705040,5085147091957210292196510078271540821387052822,1332266803959893954618591012,622611556010169612506367782,70457359891139638563532871763149129518,75774109615002473727228507526933907250,75774109615002473727228507525054859059,37365708798715365264,753319249809,6263539543738259,50554306654643357590,52067608641179125655,231140449542098103428061799409452990,64163055551,19635630762543886825351243653973963,6175557138352092,292594141857393599637293046,139866834935,29614496945721551495446431961319423,47671651013971609607,49148831691748902932,49112798496683427869,468452527469953220675617,1317728863055455667255627614407665375119400,3543479493238532533258618936,474650669507517181790270,2396934838349074835400766654542,35864578228400033237082,3494173864941847968695945320,582736781502970339764799593,18986613474356920134015621745870965,3985087758105525422934132857,75774596511692130395373727440393406590,724426910804999923449758578092201485880266892450695301]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 1670 (Replay.Compact.unpack 512 1670 5273861299523854324374041378869059829542513263957457078630261993743716950814448495869656431213689271060407751343361817018818900663289589550758256410243296757015551765728613301899548023286031474611767908742255495290044790193476603897447500574832077896512306705363547214925090868131563595562626092643036610244191271022101780824348372229692389592075643445253031599580514983347284848330314179859398783305162272465633157555696179632478705632179984343462070634174403769803877761190736268326162093008543948220043968454102637553316824877322866975871968500346654575831493286329657430647566186291350077828317232074442303304538859764969572440878679030866098601105501460620650505386162235616996543839249676782786536022672578151275131420060857696765055710467783407873977545083412996907742130533746427486439282215296190573265312119052566576190626283879155621272175582280690912273381889304429968249296990709502064883283333533807292464388886698559418838711870962505514530650234456758254396104244905487242145248727648943686813198529757339135139309841343280647634796333902203006900315450896834431634802695521063496248708439929240983705559655212714766842822136613703556892690164506139822825522873487470108060057428561907489613233574477409307658947959184779421416081478786847252644883510449050456275588236355500477606931299489840882943339573432439258691087701426704787834171001442784889290408529557452808424241454623358792389595140738474605915584110762619843994589534408608475146794325795858876086557118294386121209476125112917846200633254105285354810057218952430836585342798469831613328827956986207009749664061876916914357078694592885751196812366215081190429185550608045611069967613814908249691508712684101175908906098453321495494974582778013303900554325754292528400516838909112071402262492400146671209624950663924513921571897562713190102799172715413550715170760162502824697726981832655672306925120927544319209609576141684524590180321002941666938989887346633939566718210503091970167569503184982309660225697708433484428181165222201094196153273086066497957532225914827327837298282967524976940879299639677873083061140774297484873177998117782227554596886314725400043541299850073081996685146148467958650426472735650527664904624136101956085053055325890335591741367060776922707884594126164885642862903537711820672913722821849726573730805525712085084521334534060672173716661301371396346899826455907985903509842104561079565820952601070290593396188332862066415600508686451143563710293169278649161096456477201370399132033341035227502303926929193236830944214911799660167895141934656354831798611756006584610311953549062760099982347922990780580009491814791383905578908312394534848769939164288902532412347545564558877080144568506142493455572809257227403137559794939998133338094212830412654266626448409235309206816762731924187071413904138882959545179559407569368255967635222562688)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [160855087206757102136158405613622462601,2396934838644402893361844455563,4378000272021489804,54950356422566938795,432147844362213740644530,47635437682899978422,27000194327766412643341055690941,2901770134327650075881507016,217939198166999842576756610469071063,127039434672418356163367477568984710743136798945,19635690198174948502415830111619301,52788364717027625196,432542984271551211571450,57160220865990428925,2002500637725077329954017227966458038544,11846294056337024254438206806821138,1855683159203645720,52800560504834853169,15953924120536371203735111051493345845447024,1342783146578888136888238124757644946664480219424041959088944351612,12180548946673386503863952883260904886634974,4143777905682516453,138792634854,1486883416341980633069448085611869243990,934060701084667742796272870424158954776565822392842756262120257682904181901339961577289597307578256005]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 2182 (Replay.Compact.unpack 512 2182 36338741341668782232128691738221810595892947721292099019332541012820593859199958138470540939382163541228982776544495561556035844035094876229550655959669663104132206683627536344283700414195982786206959709337903113170006548005348636316277421983385669562871786013923673136076131642631836623889148945564439689217648518575894720283829865741550236548183127462166463327420197308882708665081046623694038155778728061346002770712038993185528289520980567871242278637478314669183750326433686890507024664305200532336880816917379929203098684597014415737460328413807015358794905246874329912717431351263934982560532603176266884013103311373514509879456830087056932606464947718913557135684809729667058551449159952067516474761750363725333507280371755538993090679727269558137691612222016566833925863229940390713140949808446478486239825770685069823017442449920084413118410777358739709908756294027040022864837370512540365987375124202140712965753974739290650808358336038278194707082474907145009053536274554228668446938555166219948553206629520188045294726524621776551250982030869712303110099251954230366890980113771319920586898582491943248376919140851523844691838460100424241755550038597471423174175054805803052941658735823401555424185798106167424592526829962499494058142364888357044977951358581089764110404489467079007358037176242945250916229569941366179657334892796612007323223501497621652162766227353730165412349841735840029062817436171382267969078416295116809898788548222509315876467585352879089431662999647681323364608602427940480824807696220440930935915357182386895841919650535731583596945789289773893289807318794713951496195533409041630960257274487304191742027744052391693515185118551747631006645344469757177306902646791596414988787400652627078240078946599366716707470584693482171219051638278992380423554808333787073373303839446356845941566857478046365824209728359751375010547392309497737725179628694208623562358171017623693427693110441016079721248241781878692836524298019452411669589162018017097825323704153723716865827765257423037797253129608675952345634952165205141094378055580221283098449249545992853040002601934479191663889311094961246794857509444777387286804249967520573817209215571894483782570810691457125011301660345811677288812282010444810340678896597573362952312380659351562113368937394609532391764999949616096463056559282825498663972503692264073198356891735282863533274921670331230716994472967281527191045465557112739890445047823361652040101158700395318556618165071590423691517344874555798429910743715712121064692721833075914234290994764529723873187940706364259765321725781773998552231149604670614942131220298720024947957852453904355558991994850383317548564727870220745832064448451197192050669349962627539070534520378561350812933714611096)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2278085338660568443930600999657,33946134713978690145058,70457197631860391498530334487257156390,124531757001440616377355053,2396934838644402893359696710566,35864614112042992995344,34684022491325581691933,3090552130820812957780500087953493407661823357526771703392043488259754988539013]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 2694 (Replay.Compact.unpack 512 2694 959865339508882431876693456810690818223795635931554428926029512024170363750205992272163684486798078554028891632647308323192280682014719164542709960677663243790012585322002922011719709245035849195093882134798140013283108931841413435498153389538166000702570917165554048741484696467052034506204469281801853042099170403687910746451468473418497962399320367329566286536760853866497719787150463400910958539026683003228497214760072526530200585299256999185857576758847705471260901581959618023861970728055484673790302216375258165324281445212869256589604652806558875668054806959055949923904390050451123422462924725249443414667727493350140421784814742044507446523779531814050074594447187708091815852175461399981997902431415056435003513367613287535104659777901215679143750513781500934610044100239828597375483192951661861004969971913465612333556079068348019841860357270301417388003980089423049624147315034339642505860314375015447772812208604533367433438316090437345126432860484952385746878928469442134325053242705491196676957053009096581484460450634785580091879115885590582946781567635124862887208490899079024407364998151246201545902790150848649101456743906725760394192879519682788194348677992658640327543253178715029445397880835705582098140025647313154223488678867451059345957531649585237252635229424417691685426113320088129884312296321555680398805751716069318942932805661698544175365221214129569297662288789010376966001478547524304825840184470725358197278326095975485529859833556691356416864266937603409724235516661985048578598362389706452435969365423638732825800316664616615834482910118909515560770702134169033825861955972870000523929351659437042500923709027782596339150069700165407767697967687205307490185958431282553649725485936356541584642036165087106629653962095216975323761855910285313997956370920677097795316976213172193055329895951752523688422308473884409461603566436716066636823828854098344483491090644058492742988443398562546126759508369755408370464474374685231465507765693606987006829037815409716595467066219305676483074451228568884749863380665049998800556508759437718150164979421362896822079636341311003067909472324661983993030852221994604285120171945639006806510175800635281421215219326999362773366194294482912792979376492733311517387228102844147576275106299530505911256319242944257970804362804477042257469458931868947612413189981583291803269655584931367820137588824210792526413057352317006231113566982728103289879546058341887913787237111916681661359610770489283946570769334142818732126203711983685145759619205976045619117043024458690640329395863038380864251627824814338770182643863302890336609475882890181325978512869601413441116870601665525446291932727151156311490418591471374205)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [145775365361,155538337482896685709545798202418203893,2704625178633871807377182055,1049896478506529819664165571946,70457359990165170004586413944800939379,22156289463370947970308858056171,1455945647390560913519613709806,2648290305341787631,22156289463369470653291638689379,2648351877992943204,41701763274584853882398880139972200,2648193548318543465,97707507479250559742144015785399553648,237955626397624715759293470558457463,2396927583318345559734722236025,1248258571024741182080764158303774673608761359601285]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 3206 (Replay.Compact.unpack 512 3206 26669963238523471370131151613641890498155562906470720538052179756209643511876220269522139516400800573340566953461525279302368467128468092632025932089615296868381564719120758959759891511889385848022359327981116431106998734155994533773340574870238554151964653592960029717047333773737706451422856070979067239543769838812461225368400191242309458211898492366619444030234624905400402711375110930029071400586062947366678889942158600546497658195769969047492087675663730228325157685587974467917582271772623197994410612816968933463228896115223506096256034064293538759899367599390159978454440052856622630669907934022298592711862155338772323123661042791233204205233486159599363849226871814381830488194090754772600110082254206018366085923796479985397074010248987751874690536523250606170035458286916463801980989001384350934209197605470746951591371982505083745790217242088996052662626863886159030218678133582444632612781419474346901138465491534956845896762615734787901471114133738804551984509043772032404719669591043758691133398143855307187511531944457797154985208379550313861409978752935802139003155228083902744623593498676104871780242448106004646519625638133764094957568138055286400003715643440517000617402630174617712486317537599006754192960878328480174935642883530761854172535406585732450986052262402679639652553315119984223256613537169781814397099433512497853981892729851876892853832257633054942810541902701501264898704663178808287947765832616033781141673127789772556738178093541859922719718375315205465825922862441789351823728953146761087095098979364146634452776690434536970764692562483893989597265573723043259336711127879821605431696356273217389235469021368537065123113503068704355981012600359821056969310671199779075851643505485452014445969948509263929472868278006181058962212650515123837971186676137124507812409880119549222687534938754288282105347112851408055912641156422301287215591729003387127264421144906960520009402635993339694353820857544132751258436701720016622343055498342248944889544530635390702773384652290607474163617189724840777319978260285311056312966503876604320339670016202669019079108975541405028969093660001201398556386974014325641275247389455048700520388990550031628795989505757781450156108102006676536881166100716063584901177465617470097397814160468205171208212497146221771414792705921115587528303895976458761285520750430567345418702747872187374111240308313144697584228437777923028656092579469683499417788102820649725403151868795959401972651664545480531475507375837991870662660947980516011435292796092899899089228378935464500011563503719763831883315598263215132494318559666176577608964517494291231308190371174955803135590407909661391326719711629457893591633790007695747060920)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [72576089886552,72576089493337,72575552884570,72575552622427,72574478880604,125358553993053,134154646622046,134152499138399,138553230069600,16913436514,16913305444,16913043302,16912519016,34630242154,16376434540,16376172398,16375648112,15302430578,15301906292,13154422646,34629783416,34629259130,3169281252226150223904815189883,68992143229,21208797055,23356280705,27651248003,23356477317,27651444615,27651706761,394124871286943072905269130,21745667979,23893151628,28188118925,19596087182,21745864591,25503960976,29798928273,21206896530,23893610387,25504223124,31946674069,23354642326,28189101975,29799714712,31947198361,27650133914,283708095369115,283708095238044,283708094975901,283708094451614,283707558367135,283707558104992,283707557580705,283706484363170,283706483838883,283704336355236,56966464353268075270054,44833148839,3882421773157893877671754207144,3882421770796710636236931600297,3922040690708600324141097553834,354085430529963,494823455821740,354084893527981,494823455756206,494823455625135,494823455362992,389274098110385,389274097192882,389273561108403,415665598402484,415665597878197,420063644454838,51277369272,51277238202,51276976060,51276451774,50740367296,50740105154,50739580868,68994109382,49666363336,49665839050,47518355404,68993191886,66707534319641598103503,55572729809,57720213459,62015180757,53959954391,57720410073,62015377371,55570567133,62015639519,57718050785,62013018083,548886267969671604402851812,56109600741,58257084390,62552051687,53960019944,56109797353,59867893738,64162861035,55570829292,58257543149,59868155886,66310606831,57718575088,62553034737,64163647474,66311131123,62014066676,565217436012533,565217435881462,565217435619319,565217435095032,565216899010553,565216898748410,565216898224123,565215825006588,565215824482301,565213676998654,41071448063,42682257408,44293066753,45366939650,46977748995,48588558340,56105668613,59327287302,64159715335,830834053128,841571536905,852309020682,863046504459,873783988236,905996439565,4442965864330499048893428819746542923812880,22156289463369470686276987523090,12180548948950295164961296275015904809586813,1204006360027964393389023421821588693101882613436549]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 3718 (Replay.Compact.unpack 512 3718 2812904278408870816542775013175987938010947968969894902465627712161532868381897930107331830341786290915586890012596205866041384501660129838289956836756288954901370983647584906312984029338496086930269705033522993931598701742448032369086633247879625560070031518838823208373723164602125820814924119831874216071353192563866644361908978999581069351001604815484592039953605925917059818965555635226750314991962562641855175154902223665419447545634574728383179402614502791565704978219178582362656945760587823345294452848975954821977231414394227473005322818048522518903647693409167509141265517609118933486943558275530505959139081974342647117193909359472283227961356897863661763603002799295252683247241751165895370081991985319412632936695353423641579028054271304016061008280588269313579278746267353945649076941110754204155301952061199632307996046958150934147994321012991861783237443943821943439914804273487861217094387264052547682975124612117026843071215467090543879438697584685207558296523345963380571697654739834041367456659685836883666040679444035866681075142244829356557220301400119238780475593937685904637671303418195191038696442632973718605694992998476033512801911413056648038811727619047572328836269348369104780554508953758191438047266852428464305592276917754931846698367849242629211219145227272010733129982068114161596038056391478416625036760387473279614999523890073379399487696927843891401265561718866289594327599469213973225849166040168624069763850756446790775236797478613585915832070739715759617326405262928082296455139581796440119915634355852969867805766298875196053549280507388853952060977951408183286695874898679650539793990148292385824190476634178813525059855392934710512102042107648336720519944367082735207940014485207448326075893368398879049352911158791842288077791718178716933671828433033100318316512436595921388840737160021073527620098108560155450483186281811879723751178011063785647717469074985329412213832356377800881912804925329459845878567783504526618678601745355602266787970890436805741714194323416396743410914209562285004879708167634544691833473721284200921388512401979450863881643474299226409972185873693463352051995819160234752861875024813913658237552259189055208945759312042691405501582043859821283009007805824236642128533722890884008526854494591732703694255233086301106814098300287987283947923564700381837184463587383916897076578932184202567117890071006946894244193414194757224853832432053339414250528603685287845192477506280118632746587413273403704962955693599411013499374346303451709031654594721785127563717273029920769636756558946164971872117219438552622233806687746361177149158226055781366133141479894429081454744239199452323439876856505536325975746058807024654558084709625379976041218951544448950334401879869932822923758261190077661215266944213004137388581564039836310534354079996446949174919056194320396799108402149385438830140203461603917047838785497833026766196564771116392062758417729172518303184470137118191066113649962454133205076448537923448569967349169313155655028948071575747975041936529079328557338462082018739397071432623588281670876997761546443648339462909470151090289734195413484955425522402108646162319297863359620460806608275793432281215268938144498289641017819282464141431950894841973308091652767353957168133982330860901357851434422537)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [292593699135540229459906792,231303521064734243645613989275957072105,73525949172471708793841449667047050807289703857070071022489834,22156289463369470664286754968006,228644740554610753473007525609244725703,22156289463371056056699914949173,6841004563988123874950827899565789280161754123112734765505856135205085945855940811301805490251249440002693]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 4230 (Replay.Compact.unpack 512 4230 18214564480652739966228557221169768858432404952629316466417311608475552313534625015397711045392812520989169781498856003537371881371858810488174546180094832596515745261075266217382007177630981552149346689067661165664733521090571928292993213722740765860883425966304240486973545212736195605685057475846964021921104619765484110747134257861834280139749428621680991698926132923595958185263031488072328806970865087516722796033976118355177831320438997538855918597832522641849834790387960606587037547813121459117577499663664244071998186736441323371788967800671233968881148423366721319297194886933111773585436329720774135033646523968005657519530234046668416252828576314723153556201019179017915532999185727576569373100969316604147271109152741084075551146867582252145583788312860977805486745013811100173772670654564235159187642386026224157890582944662132288020367329656574559137601255237533829965860747566644557626170591036064755232569429275284519028610597592427030496451164421074801517944341850773013643377748548066554472384966569303540541179465544088058686947868787058003310203653815061019679614228215011230540508221237865422989584009323571445303660339704347507463058297379745949600052984098152903671241349833365837556709698053406094028672550762987890506364541827475819226517375833120772915640199902433503085430559222081239768847450927458023134489464268421505758165518172853283541531290390458999793827352629131040736969108376544828560364393347689295670478331896121246258276632297839938701322305770714539474918760305747933594132633638303640214912645470550708522344937571093417703415324429944205512577724518270461446906670957781749372410436874005322939096342144876627312145992703823757587240074920822553742717540381637924113749525896485613579610763844617795389914828042308254968328814478647948341293061649649602868327842367316337965346842026496368516310687492070506551785910993862500442764482735353912590220123839867380471672482225636471635811440832855968921999442124398028661231679707356426002460546875732924873244673825112505322242431401082668370722728208434966521489085344778777875447257251599061943870207158787877376791351638962472853806969569882927426209302742135151751326463847959324873355257377802566188891416514077446016545355207913971583002602447648262667050654214074493490236696667213161339399711683357795657880831415170061464177288240673557589647687672815624323517459027232640659403372271632893947347400324243510502443801120096642438917944441028482133489857874567285658095366844977705814637026103971623772124652441449527686367912763635843980745804547083472365584575615471965820730811286546809706461621931143903275991260147292099972064025384952)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2704625178633968564400427682,18986623377877824748910155231597226,223327179534363773127794598273672811179,404837513528743000000167216433119925197398705134936300821646938803,2317703047581359776890353816255,19635690198174947493464359789859523,516809661027024,2704625178633845419098116834,163913958352549734305081347724172763348055254193523772484752110,620745494623682896996644296664006447535197,163913958310645559716265391204206157886845675929966959189562494,2704625178634118097981805695,48110946202019147486337,987860384042306988784633585853995231635336594297328773]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 4742 (Replay.Compact.unpack 512 4742 984749621562884514306160577731662945399395642574555941950095197062640416777397710931809475273336528366817290284403303814998692689489014010196695685583516317131017918079886567630800455020210308312023956934883027889754031511350328542141371800905876708748124038596322407114930706259783798598855833744774346434450662505247942404062285642577552246881441225174718445369960059287469115371566864223756331529381199565390016533331378525075448594967421023420172601465327136389258058558151156919105801396590520593986510994993722555008579469445239510176294709468006534637583788416626982890727338340830728182186807875969025070415435666493060016838022054066095869138885773874207456726258620048765778156822698689794331986309723980156523383007592115234441790158546291718222493752829998883328192022371880764044663174203874188623695808927280176772933078375246866512989991209866795523407268168676951976875017741914675604798319321309282477618234774033856249268714790771304761909330616212546237532759156734370549247363823685730511918194700101441421884700026891324609771987049070010964925409315465406046974605039355227868545407357283537840843418986454561964552469562747595861086888457004599634354574489127341758239045120491914859349725365512715838643735062257947311309674808632082196872136135267975667978806497449082718624540008023347194957383288790751467039752611369898512945939705994258014325961889833517090048912680608331905974244066460111979332441700611694097545233935591907488174552822464824780381326179939021268621833708905193350356305007247461463842646273517584125435645249082699534367336326778023883356166259593666496521289503121218930094951658657281350649524001290896353886628517796980586557283861176399840348641123658435251148744101205574529067718600527718003118990957850488155261481422457790514949457138534206986337092751228236336852969099701771421181261987131854703885663801638547408099840003841746655496462461609529333753558701885915758600963981885360660315715010674114688345048115218737968211350725476145622818196830217206687235560370669018749432868170533085839787484924042245876108600136435258763357905686349060126357853133995688058182816622086810563267639661633558533304062636506632904793991880208035296054542155667463829254318442073187495868661614797954215604918094780460711636445721926180605507320811206184560811554330618970973718970098048049435782529116095300480294894748636192360981430581903017339406719121673791226500008221269599525650790758116861931191303977778145091528828050570696212616741418151969235576461819581309687333301050571744955999269263824274317566645679744123606539551840312591707615490955543493420889470649619156192333962530490078289012756798951294991643127056770038890631972931956777273)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [75774596511692130985813679367937725597,4125618353115174046,2396934838644402884563603559585,2396910656585731177117772879028,817422802707743258132020977301204334836190105703710,247050883026022907770614032558920666446026313565245406442434024376457368951,16579304110072605139693523539969039384512707790921498336269325556908434580169692628,16579304107864424388078369911056576187887213343803901729779958858536014252538467879,292593846637285671918835247,22566579377910932316128095855605789447509957237233168054528796780073110031873129658985107792515913464790709314194250012293]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 5254 (Replay.Compact.unpack 512 5254 118537043468415431362699917208547080676420040342560072586951500363692391738688959473301835052049808209221033657407706411922260286232381311310093949686643187566026770364719937796775226263580276080869985083947125242873156800952136041961394455094119645621680852094583503237558662194930280847859179887220540435568760011669324777854100957788083326061678440333503625229106216317859549992425698392258852190350596225967077335869778106354118523683684983432515117567662620631627900548488621747790402494802342078826339203889907052150364151608392781607037279575285254227630375245133419512883778019649529493109391093660518787679237203463550254704833735308882682782803876947376256373371237068183881938792230626640985903233519186272854632170410951516455854741199531565359160939626336179551874262661001359265035028548862791672317528371281086750269301847180655089757886532166694720191030300596385491697287732185728256281837133118950458477891250126065238050852098986406533924166804558740863935960054973733770733019355837449128472240533976880706450186242199093704242745056028290630243283287786060519333421406760494945598095467491439208054567516117272070052857926581077769195217919523534437848086286528006857237252484411553666961700427500215559365094342844385870544878139026409971550230582890959493894286576609601613691836776226585251047116828376234399021755888685116840441086812045685177279315977020545732792627915515468194906900745433976272269045559822721832270910853100806798403090687617419303881609600890544382158454960008649835591085856166296840891318520071423831982459052609191504562987211184062552908845784321384530141335196575898425190197069972450676449867806384890561027198330500662335691107758122593256835847213779641623532372115564233497658022577526397739780011647237643142637917597545617372293137109094403937140478277778269128824692797464600732827539115700665015716016823208476642860677311354639734147362951806378918988412598604165386516276844235991195079343439004037258884563645715748552231701477786829368850500359612447113621318076215404040006831513816861548721668520845619387635256698925171173670504465293668228229366485494608125060285124526624656406563565396456664852583756964848345342225146679803036964567157158176109538956494810584293111866601724147189994057208043206697602385703224551890875092346292061042211528359538010872657684940744677221910068488329478035472688483501944713935309070230914182903631135286843621642960239678494671000287748283117511496481543951770362959107483506283756365386207568738936020829808483249632255965207973948526726969851406710725792539753705704835493787310179704659417388965262137615807702206555283242212399050515811138235335768818620412072484)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4377819932247922672,620745494623781937035490405544525276780529,181504323283916653330096429373462537,34093438450590724331530,78832336961265421611986827821343812084871633707746111789084,1486883416341966117547609342602763180152,163913958328603760728189607400986606136387587779002060543105154,29092660605252096581957010637281475009700117362708864233230087596808325]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 5766 (Replay.Compact.unpack 512 5766 977145102419236471558958837890858919416079878411443855583048083005726788864862359289399241642830775115666225860951307351337742909508453413038934020380859757392326617161629048550186498181019011121110289066092065026528147447951319529071361004716707271508376761903595417744293457829897301239303873458523832559192550590926146100220909028503068532883883904882942959826622451010637934528882263433519877629549415511763726392719837408497387460673803817759445352279365610002817286482518897613657902642401860893348755219911535631139508506136924894396952160778590502954208782244220801977380489145265130230174325015491005284970394939686847164720965787504681777535888268155449257969465669116290424194005525180033458338697356080774098507298268786590152757177060889706327405648677227272128838332955222089777184727246106765099029172489622615848250562135383126248356971813309751948538619093857533206647160419221163260335758300465533872611904500947304456843552612391676353488593776491128138708243405828063710133046872977055064493298179496077290644960663802642531892036365747351344035242637327562632242672512071502847656032754793939679569523134573003196404433621060986707584924081704934649472814678480697138595474500178183398331128746082192422600803901136729015613934629662966155543965816538179955219579760677462843774930610175237426238896439149496111104133085015545975472311334721009563404936779027438936286511263594416927416152998697298238566260103857952817266670164613898944642287932408576413707486250464190990058586518637371053464554159233073617331214619008609618412556683025815109296379890215954324480915146986549963804331899209970963838399960829446536162704188585701808277200753853904979594240953366258441713016518992665957224285634464316031695660591048428670830157799693406686230296603310008022564202172227323884167963887661586718594014309772187702423860645079442542295642515152353954053253530261365785303469211109466133498509515317777560692480263897099533299683253697323829192337592953251063439005098669666923263228254023350802334722233139053121614343254111826768032471269954671605554991875865145121273263058044410867851759937286013336607244795958656496752129745790854162316226983810373296142531807738826871040460077583748967602250233583654893448050981932489334635366655763230705794281856729912030093432850972800982721421160740888006842118035212340378707743978585001151745762963646930267550413714804537865969301723225526477180675519661932686724124963968876460545755954717427631652784220346925261645637026170939521357927554686153397849096395079166615790632397744977237964052930883164068340186807666743742313493018215352355001552632092070754661221292853443946063012710653759457)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [258731672726006333897316702,2704625178633878404446951787,163913958310645559359453468027716187622273740755650218840824183,223327179534363775488977839708495419873,33798290545411639941716,2704625178633832224958585437,67798741600676478495590551568850754145,177954427343622122516173454996482642134983687212630092848750369493886116104378023025285]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 6278 (Replay.Compact.unpack 512 6278 21077261017534752848886339485317383139283304868099665929990452474157328270605088580882891712208943575285435319072627229728574461220729722011585453628959051846512074850813479149234533586619002797208951105574035677293361043575600180634107952284726428315299297613330862688775797625095866592222758058187964914319307430107870154219779681175843084690416529003957124765401971825370748677960631947241700612505841783922185975286643500534957550137676351728518266297390400532852981591030085893200112628357619096736343515249949671194800372891888883302997427920921476543989678153187390804650425893106124219562837906343772459348266145543166878136282436780928011904371163160912677304583684764633969214708745199683895862371798782799722674244572647814148321313804835480806441248507608771777699095565256615869937803804125230547436477898451254642971620028357082978540234567863539692308661779225376561033060360108489559992860992852986733759065308905787781562693883710423702873056432111788580177479901608774558795293077896971587988706372562043716565664090402369383910220264321075978382780881219628888100748200157356185205523561588176653972291461317908208668465995678212596710296065329764814780458237152847498047152340970900789460201299677436112883915583207344129772065239728873126209033552083099363532862733076152439866434071311302169642568424637894666495873394391210648512209603314270567805924411123520062309988247666944319592724560871215585964232557277134414502607649117779817404791611965233316346495175102148260876902399954581873722317498941432660457538991329700531853562552948214062926587816394855041237276175945721360660034625323690513287720767396190472467403336329994855729257995211237830141234529172387915530800941108730096776582301235038153390966813209366025005230104200393021018316886867486781107508244173352632674082176356485636711019159583945395015663309256491285086234315953920310699258705560990103236787725484480223397120856533724187157172978477555700709654274713836462383751416864981535447568763570207052951827333329170637904738362809830986271843157156962592238031969463339339138495731540580220777704894924546993307306814126590489543317367587349883176250669650817767694876922856128470127040434041210883613491617186326326008608061763911868404105723801349755876333367319809943029136566876113971724811675597877224781233363343187109258636079639721147504199593308089129521057200244836305309706892315989294057100987493678293769256809211523332893750039903267581137790083584132595373440555556641536008413730023731233663849292841749520864448695207551170237386583402005622211498429340635865175826327830517796388581374824977804110668328407298536786150767733816914186478939553844)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [31508808072880593664,24056481852341799230211,306104244692480648157960,306104244727665020246794,1624970884484379335558044445,3974611039265972211214018894477618634169120,402689240524088016553025854598441823470991530138473,19313881125174612673878261111704,33944927749278554856345,2243190283443101,32560405716058335556422058439332883823401966497,1108678703508680668276481592609348918218,1455857384146233735360398105558,9082322523698264075496370471632537135488095,158205072932155550692652984945482884,103895251486165474745477]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 6790 (Replay.Compact.unpack 512 6790 382769794764965615423980740424336427263552760844510753361205701801454223514907258004929138942706464856908629007837521638744947466493851363417945100449937408890554560121289823513135277259964740480875281154276896634652139761025599933782246458558542222089207488348942977516659694511353389617315394732712389259019730291737362129695705550892795754462705411342716617317895489960178273791350209050027338036114575138675536018167650599453526228158284246135860386605261559476079232887592486285886700194561725450995404344376997024615336835408165027293353527295931116982646899935709083943677357794323481000203063192049193249229651363340269066697832298688694214251040661030789187301938600168875436299407040129113016817058060433441459038459508723059159650758958983393465649080708357393512681301528540597861572885758947322339405561755368098304445203361845931443654596592055945781878253003942530075197177143774892823833839474200685372659288160961068295612030808304607138713082928762722809942813201697190167463077443232238040166294382530596604396518744791845167904419890780429096305137457278359656549931378638762823505971107115882894138955289951259893194390586368365146959235185803347947146789471656142128045269248118140205675142828463571974730577828142444229950016783473635513035117584050222804686826812815851634927309745974433849205685546924413157523978258862884910735813860547070932038989785454329889481760900699973673534808675546221901499576401593270820123147588426046699111762169280072273401217564094470371960749872484632227018466734234911750619362511790141039882528859664082628871410513000431978173134932520345787043031161155844975196923924846955539750014852246533225235760801566119944702553409909821500289031481782521227007431988124571413191023045359525348686687045524394481093172856786446212006270936135339095561157182962923338240737811820561067857194802224338541631838560143952100845427373803388635882622022645012503200248674032447072203719473238001156465499719458479921494889562994837797749219008638870861857368700545483369420145824590613999298739970957521302488923174629944232204496818092789309911949677990187211425998151916892853539332532174525084519590281571050424717685366636235914463810298044783633586373227263838419653863557680374462124575423866907039828578955668468385424842075329077725297496096643190458088075489061439266981992697412288078182386040666559927690598809794990326826810428049133216283175553323050144935871248911962054196860188007287392609200056406378768792273708416320038504313763571784843034739741109320730307133256738484707300695544534692177340955198736646747445248191592632204184798197543026290279665385948190166795716161390972073631201500084529970267843595421845295474179379882546346696773488)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2396934838349074831001109535969,2357431469847047134660140258,437063687395,4143678933260639461,4161647150134140134,18580846423113973118676360612748639,151714176936131073817026835813375439,246477846638373957148122,174452968546977848827362,49156401431163087938313900885469631302212918831,4999149725130714043532736080221264045369492264980717189]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 7302 (Replay.Compact.unpack 512 7302 39514940201267689829482741183259471375496014688371412276464970442671612469825783382748437768248249888763249070475318867779958257898825007579585908431445400697859977944986407103778254281983812405132016959314714634218217106242191173375998656209414330749601738135689586068213826654802180829925675528513251433630132739418453914976204013864586477099468842856136348373402280004500220168326365206659990979786556450927209746294865648769314508381637535274704995209874637695890246749287494181938329563671845962356467804385230810902452831923925183683151584256726169495392506529016281986657291651062319372613560161125026328604508441417899110168901281430076107176252572260350220180941157699275543511264241088595790259508848657728887955237081323847507781112204704591110575401826938566989627224714275860036887123654667443016717559846059787547405553394905031732143269456148789344706811399507542759423468586760706503207167963375774030943872747495897830933952580549253075342025419252357017464951313259323499344162941960818672252255290944647547831637749613784291786854499820819085694212572590621085866103491689647384117499001344804162211903426907066622032360837050922125716636507122617663253793168933810343577920164962066825763566843221881671755518905994528416929905418131194679875459922672463372071737962659419296767855207362744427759514594066312288639140945114740081232497146876474217153706452819012611709188843179874804808170546193157706966788731801931222393169153112355284494633878031955084673145615693780475466777074588074968654278066479564729701413082260551387298026308494975590282514241611580286827257670143846366171430170567550954755479275574526653377199309647686376284172619953158700245859347552271511198254265123251918977137686682977047247690882341273874121072589131032963358745547576642513851798831158986107139356720187218077508546940535380756303163606538559356721634385324859341209428618024249895913395773129253436458736545503251671677121904409413074710113100609227585842913191402876862754309035986536947145222567020449039156820834529997289193934910403952577907791666921782590581355711610446845382163466947834173909117354329532103317858434173944830227111303429458380573078484176229908012800000526521800136705042250929817452932532602664856347098092961262388603727307779922407016794458987100785978264859619751062258074913035467225953671334073335686945972086539727537845386486602215075626667778842927611179300086902909393695324723518019890290744863947124104881822423738788957518355207421885168986497546750524108461257890541957939135843207827019717760015655219451202354176700293939203812325803710702530660411927291061090465954339381292853188424883182346401534992249969433988173007978460431818917279815437253)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2019012522512915894504660623,2918653652979883664,306071566325079785742179,246461489529342975418281,3711414747389337520,478579196441944019445423408751590088631,110398755623628789587897,3476373396566319965580811309354260231147940901434534938237617996029829406847711608626302415187345666812379982737712463232467154679323620609805403133690650757]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 7814 (Replay.Compact.unpack 512 7814 2793302599594538650850325207913780957624140788582203314880046108079759072191377153108319456321735907038973661011371194847002930056707238658862443874722797820085355199969595247713771267159730120321589510376829120178541392102622057784545699997593191843190039190009823776884876106788948793461437310981951397060389798384905374464811603181919491242650284576497156520274199426219980576649458514517780355036808578116621745989024852453729903643653909978359177080977141742051955870237082899765205288746522302191355153195792250263895189234911010511713394928121427758978312548705519839724692947733851007265116465676973830795513712595352890497923514422376307313581499472071317344165805294029495941629569722291166708825099813688386207922600483182749670041327310910185912200624379377498543400366561890928654189760789485533964607735714152883065675441575835756542976768522468927683241735019080563363538554509345256831834930750533405653279734351184629474979614757490385511628271030949925397101447046947694955750910277884648569728590725731045239575477130350224111680098286538914744909367266538306983506326807209250404806046004271606137754115338006069982498989867107751831110772518362856490738459473390695495301291550233431986934604035679749039897373710927819253009672157321135485901480322768732751650008154427908885170365971195850023969925524458808318375161497143102512617085467183042309358515221619158627003309767850786997938753155927624035799737627555642368753291873424043930845520450605918161273131799432649085399472633811102296426024116183506846474302552332885262404675438502586905995567674036133738476613707985027551261577593683323690110170869417402731860740019687200584046241632510034869010367912798308560685267155698732502260316884196594801345149692129769662123948566294497191593467752814690707668158508726810243493971370615897236688665605312661066756292965452123771705451555046491257662678138494108640485981143751727665533973913555545653217591657178623377445589441229297714511715857123387412033010789719970790498956971772770354856872680123716741151812242944693265109153493162054118244582204143944131822986024518443977864701065277770611093753107358020987227173960584079834966401173640176743630273814011027552323939979784006601710755656835643849415039324947131656382697446176500512506903527731322139377250426209207227289457463905991827654065477501946184870378490293366720928708231215019814082453306471431689453955147195180303304716872414833758331361567195765290381718547717379612808104284242065643522130219528982046488716637660458361130940134293011339193881630128086104591511003964495357716130635981588562614824072604899441690709221656051209848070600436279756027185036887793714122460064)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1378467847008919190822376795959170572706,6972407150330287317717619057087,1378467850079010488250119877708998648369,4572486867097011519855818734830601823865278095579815569551641065457437676653161536326338364672597344032473749594861767701666182173945471722237614427465720453]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 8326 (Replay.Compact.unpack 512 8326 23518425617122142546741975521538632835716074362245058449340527050378156080323922871991576726251914836133951047410684773855818483034572108353219446546096021918804816992404490169992398196941378088261882014559989011697009026847882682946066349031326127660937621842420251657928289137539150473896675892737444456924515232624754331599769313490318847696817095949787371589594914493730091167008600088867288393919909240223030300049605117331414710935597740839361408318371570232348162888306447294902308612341594881494005164895293516462086606461624374270639234510265966618442997834881966832682692386735663241761329798067272636632382361611429746673911509515979350035948788936770682293024159648250757596010427728836949155582055722207255802209013228918855704557250828786584794004356808970793443932369112788073324823379414681375269196396403614156265659237310231137843270976520657168315329980550974213416710672884817491468759736673983736610000085482676407328058512720872699909604973286552294314274762945775911052373866250201174817270244557723177419259391810185220278523492184463279676394652025891690312840802863247062817757637065318888003078341057581494765564586566412320148201488742430646746732746244770633788419849686512186671501600416156431705237919166073859437096360836982993604512827049934651605334688709972989316235160049764624707909076736915601848520201368844118470830747615196576878528873414447322678823073743688324657689378090461336760875418644441351657927116180648761374673576882075454376989040395928499138477412495024968564771821590702898392401387690127698299079357312712499008215565473773905251147395761936027986255496898867956631560225547774584887588954313505777853030757335136090989897476204423395072833655079335688190035565799273342460137824420112680643317717263444141290970184304806479907488769823754890684129779653454506226715185246210058018321121529420451366084995258769144393156272551390976684925408543441697288941927170401976975147519599968473769626168364083040079797360078787523444819144696174259823522529254824154668050420849091125078881046247123331207985907451217977386368322615673187806432423627171866753786340869143680722824882661497466256921233941947061177465930580576243177455412548591725156214690165885207952794800815627207626444662382671385049032709673545536255869540231748861951880123907387560606462656474468802522202647677260913189439430116904310182392737443933657199056936446672016729508716036640473313095790254206806913098883172211657151465279957824550182610184094533210452036428886614602353162344439601467283078988301320361516129986752932379254687936148617795634488176520919166761573431642813451914169497370491146298415212745867973892245)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5085147083981517779119061934733598025905742650,306102803322896050299777,4561287235773318,4992956209410948307823491816095362709996391405847782289,246156001223079738090458,556797830151,306071025893124501283857,292591337736018242664866839,198342328948541150602310,152878907896049379574786436560822019151,6446987749477737213939645321097089116152918,5226643050738603757299532592824241340002215643748377700,9964468007306212903124924976742971927045231,32916869107669550480780630722436435263732458611,367627981729680675545995444785513499279183047958635100881691781]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 8838 (Replay.Compact.unpack 512 8838 1189975250238285854441902624645252314303782877052044739196743975554983832432407610828600365562025478757039808560646804257142766249758889092666565790115073826958260993564947783901649804462676527575216000472640389811739146792753001179658605055503792094351067355652463330946628926781521296872793253551551373245843991349351005912262001878841856229358519048108410489615314496410623388143881573376174229426559657081083970245507911063202103843805615788147154389286220816220693814025673186399548134924016497103151860524767483142203229848051821150488595337942287685791073601239646680196896642236173063689402478579712126304422760690789272245272610341393082096521042088678232881897337792744621809639078139719573582975679825832198252702033057701348051781770154041087334784158728647419626764323408911752879002265750021390519289870391429292248343432577739861550410568993702299950082425087635814554944686424479720484441746575545892632002273008204176871280603538314224891786297912317667660443491225860633051449398797457844151124678197537456569173173021025395454987539944202627566426442197340005648476398580376958763302261877374364221395885510467002515948858736219267544489602249257522351551327149749839137186016241129547217610312854043768924106983104657867473454798772625954654753677235429529194501975877991118506101240161491491342955109901738967781929738599194055236268796720939616526829537953967587940547050556049537665106096738877418909369457784719596801635731221074476122187359640725185814290850489496415897535084379972807219077027407031179017845922434024196985874737687390221833919523781881561537401491129700617307042519146348200342679265409950068388683737851464881242768466157437628752153867912884189288732793668574211713040266370850822875279301772589192844315873777816908316546848187533910389369626789398547933435883203148536289572454721065945406641587746945773420425933788548194664306001057713885474244691514424651572105800405751635652233431725829113612293102909289907994695707162991221452195990083687703660856348275739486806651325203305792408180594950095288747263459696984613090436367767844953030710925990220100879089757538649482491657746556264261142921211176217316321562823952113926038686665932570711110836788358611373046575123257152824837384837869583282444489764094607180804090453603411376418230827906294584825319728869028800463548688371135779807778811103782003822131247929062622898733642788480602280191468094408734321064579902439334799426881944642691791797578042707203897221096713629575158649442986780615300448004170579048126557017108940506325213615877421842252132385549548247841192753492025131553800461950833403252065860989536614791186545737960282776280160936533087480168234875136049917880199593467460239396396073512078433)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4917017610167670,5092939470611832,5180900400833913,24211674854773106081,1528112786449352252025087424,503631628051906,7545829422907099891250015910114012867323871362971477521,4754023982051913549682667032965046967978611027062471635362009523758,12518296319816643756154515760771,22772801200762594949]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 9350 (Replay.Compact.unpack 512 9350 583300025756462200075763844732773856315396598973790782262184226687301567050280668681185801391086315080233135203438942346262465172351745912896109330405646494821231570925515115678737527380421401179794395852348040948035513694541375438637916708783287833747146525658856105653055059825070080013243921274193973555754773795901084942969968400725416791694619504261231150412563205759528835856204186841528743224938833203922689081809616129652036437167378267890152794590159435688366708173958105921455640358280423220000807753742424483147677957262569916109207547435845676049465220667985801914619576781028869363147249719539605772866433671999923596977532195747660567931665982591089182174981840475465982187979458223295596724800075261819609379284954567555282436818471876593910791421746462133911998121268757870657728631744053280564790530489321770603708978395293339989249435157588688277567170436248734339941481815528182387042510973882288083327655300107236514834495476919170311867822294350408331916122633890792840848429811893186627311383747462255176965506494474842210613881857536758640697820176970045035472592087277289341682237508181335769913336400125715367914694507056915012621342344527236861904962557848649406981269334341284986952516057167228140328403775670299441374280501668863510989103137916665845293298372730210082059384153193877734972510049157751921870332349461834668809997963511984317816318058047635240408755828001229336461976118372893781804484239270559850674485742196932373892140411154996147321741280227550662012995188288141640303360667497831613010180800252398554704730125757495969116324649627169858680702100414099511048725029234667835096815010729265541167746784794595735486080706736051564139363503486492427180428241265287465276763442389726668862022084755304851842839641388446116585890514053740913712145222202508068247006088047784914838631503707574284948061057825113027552205644798330649267279981844196977485280466791842256075238678089799748014982034822179987403007271797049461206543859878472980557490021167842399644871607954160754303263492179833223918497468620365760279263205656342394494249666370830328153108280474278799915565453711850673319638863233911933962932109659579804799111257719091453229738713732167986564166849900272723747563357911056521902557718558921867298768593710709915242972414529386377619456538979636062107164598047278459640073546293796959888896667780463271672527695650066499556553951320209471401306185094952080392155169474962465384640003794145927970392540888709738718091660701059702566646438613434776506941156404582931930221268940512780160629459563579216462656498838154145026806915928096436433010090458699632025241246350415176483163711046354519588155988804590623615884956693303900)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1528112491301447072672261796,498357791670440035777663129347127617178895352900519659925808863,645794357225205847746084312552787003273854388748509395030386411,186536124368054374246213,6972727515672485194448916195199,186537151333904949586019,867894956594264528233875406005780231027412940682091337302063721765088263944583464355166397975673284741]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 9862 (Replay.Compact.unpack 512 9862 21641100830827785113569120130931638703779049477031284753006057818601293667692494563860951909307341881007401240401179838909912430585987197917242481798101816584309760088769730607456760579661247080597845261612538103799626173496416400665768926892140917804065458508986887459902517420194818386347278365112305845175543260288950348251324720324614459766468495054151290013337516225937365167555465269647604914085434118155479543164364554150209888806228269367009236902377097537327649656697764113379974646737957553396616079384326826114554540438805393530216626204188977533134056043967406531922280737891922331828356337751701465612477873163460409151082615549562324583368840783103845349486195892088583208681961151619364093777258537025894035730660615400711430176233310003987737837777234995498899312141067130508277832496152632078808734431338677470741172311056294509599329339728919058783662382847981613258035082955868859431944102388125502441700249571763006143376770319386264681536153653294192067617837721561496375827416418126131854287809788613156360626779482188626966224445397750126492082193897283848612317443805348665131819119682703512019689061274118133563918660443065176510651916584493947592094154681976725868473749990988589785831225958231948642732253097149108184388895154398757257013296269199758657748664247097247743873278846448627047184895721202292716690044314058136757005944010987235835925915761766158124410898338268288028976554569492283055008979905047955940509190345557625754205420695676215902849479573611365312240378457506007761570981269822891257147904277001065542842464809546356479168490563795383370315407923387055325285875479891003926382997243160528531009388083876698571207780360886889783010848828911793070428061321059311950583152371766186375803589329803652404042891513167285141690842630169975827258973783992375393843624447580094747830821000745892597142472761268361236509673430300575532720841292875648276386332262986991000024604824231005779765035650949966452998291034842448832087387066555300908843254706235269812327483535245481054822434431335539782927954967849289728291973002420072687052487648991692482001678588319136957055895021643631865738764451996972783555809687536982726251208025020947039840226720068579607610115095774111101762542143047547808152948798536366752673067738734514829784386919748528135066810030053257885464540868684665416560059850097945952211182040612816225101368131326209101008620590525342875002930218502654449943229825848363315854176089810163883132253129188294603157870357454933787290718810715240906095868802629001450139634834666716846932119286446659999428639502431536155043957998349207115430320033364730262588203171060056868699426888561046445955275701848)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [22770522974014548236,8276213562210298065002411992426800,332327851788999052048566142018178918717,3693274952473127347,21695695110193115441653,70457359990165169413606005865200101878,177727740123956161963764219,21695695079406789863933,5787367718801857975149374944211063976208864212592424659464,187849282367276241295217662782447989366318735489174105989377107701648208455270735686277]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 10374 (Replay.Compact.unpack 512 10374 40703181186566299524654570484983878932399176159119124366927604607424484873963938261693572248216272471465628962540558629410548105336328903341893396869679281961397702787788474978079588836811606851573506424094684536368734608188016735813501815296155987947357463120342718289781649577503988476418792702216753851184890331994676972996837899492954859642039363210833474228430255300670283274322445721145056033761374197037625544751229946685087204485728414193887181771486775119631286945557768364984942378042753826974075452143795469230513332181088662208934727621531771651742624259251770479232375973028471518989487272895549289962241444163577001431379886638259937512797199787373279152968162477710314992782412513107105558648123797839669275285000274372435424305968053342349763162328735667694992022111530215519218179097453271961866644443952752337112944839007194135221171901327031711444801162817261258378833792417679362895881546097785575091383708512741263836771023712917127366854667858716240778115503942812568538359024839921547950073015299798019327007495089436997574982519407713343586932755054578957616484127525024485862665639289609038056963711256139513168098545240120302170853649307693922644805364428369685797372360065880889718589459030993664806046481316607121082246996350263270192555715055448899610305122500527579980395053506452219129605690035212263520201416167584901334166010466135831151794880132848067620866419890640238719017879816706948591134388501001804777173420456080880499660849188877127433723006214712044440646549965371065856362891247740067906829858160381265908659520815222394390614161795806671053841730419525104340393770414756852087379548583838237785574987054782289630493127968199178673205451184077743749506117264274412357333118304686861575340723484229856754918210135688185798789406705034780935049832832562863600584634074512701295698556594805839520140961844621421254690891526842678627009563872222352464948658737012446485190919418832234122487904482701671220300118856730565382542407798700299822943989016478596268272367830577888812241891317397012365281645243716225676348851394480370682265499990120019854692035636298205388890666938978691229191599619765350475055057985123153101246402806591854818674791648407411593695909544124193556116842593043778754929502955642925077250389798013518926080102074957878090625429435405405097640853770132856591377647639795808101161035117301097641716913841149667561810239177662491436323976148949701923834046592380207526414939185040560629453310004734035416823906111900564922939596267044664633936299600266697010507096168866278501784746531501657281829031181654405116939106443435818605838561093401671082577024589175464477796405019728948629841)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [333657079774886492531432889603076074316,323258029321109,332327851789003887751844600534877744022,292594584507178326966807454,43955583164514184116,3148074713943365965792291773,3196431746727977521059605447,396092380311570918550487,55719075614513409008,26601121559724233463433953160179,8040582096918262477124280025811085262327458556343888886,240957343775084692583482664568368147,4257760528472142856257237600554533706214422,7913876280707495923361731718237,52788360503418858591,64668195375040686279418273538911358,72832225014579256111807274947113004889829987513532097440901]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 10886 (Replay.Compact.unpack 512 10886 986425794286821630243480760200765226979060764912419986702614441507137208117603879368154728067455909154088992754255866207395325896660909019831681471914759705894852476863597468503347741562954886248647529588347566509641516142455280105777171707490585279363318461521508698558624426106132235363980692591792558016201986632291073747487563599938308381814807991519925916342708256683040168322542141322968847815935081252484263051027417495193093633688759440027498883525345727554097593229974719728474238391241167128263464617404252095952677904523130895519330639406281597504981137137164118337204431180842357163014833669762862644152607277179243476404575294584276707136813104568025966497374089216642607240390483617572731140573970122745441224956257199554176534111409207294944569197249258798183484205322286532311632505614474613261560736692593292893155281369254226538054701987174303878546263495603992412686026216820540719816453895712473111153236781648593394019035458864026950210829955888193008023478737302081903871835018200728424401240808962438055370457922805405014017710494442681801266610911148295404643885026225821977324824405118388320897468534001965052535208282644194917420349878539588277922983156278490235832110245267967576803262848162174858974208694794933896458391656450572050524283361294626662553578152210846724113232097466658276379608990915977540026298857729974343745618291024229864900186671020070830080621138955733710859505845573472814430855566956690259881445764806947237139128834410592783210904952172138456383967530693461644496912891997821099763448808988283020742319626512939667062875290205252010406144332456382385562316302026412857077708636682148782015777823667823435061801752343743438712847211822997893324335879953106441809141962852177866139851720084174094234646041973649268878045835941873947509003300930218610831407765488221526267908116672014264915407864911407441564793088150387303950971605554645472521241559765233874581704803067040772534739323559409344001214140439083468362393717280131841221569365347212111989773074781727551159612712214040997240853152045839036049782616612967792193541970735500063475014666818957835596448110518856062469868032423528833656677500417955166449539309693958530283885692976003504749301692484736517555100718976202032703071524733132449099879576795253755162528358707965949628379081351384854469253981849941502595401420313657206629202947202903010176964279447036024053422180890885610876338405796353491287806309068250643612160072405968354263200369880000759442653208843893983890520008724704343176064202701814640684367901427481004754432999278380265196006215902804468514349645166572104825990972399296845943176395331899855483656132856390146403239319738879287705771413023372198064032999266784090612973600)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [16170373613203405237574743791511553886530709,7893398285658747909412678151467,2129504712418219862723838225719,887526870289797692391071353617448712678713,11463949768880360006991431362546651042934828434,19225779230022060013438940835097044081047672272025897741755,157497583452340715630091803321114985111942531847049861468597693,64662718751276478095548704253685319,465102773788804193084402542912161194968324413903397372435319546622035104084157169363509485461708733509450497928837]
def s21 := Replay.carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 11398 (Replay.Compact.unpack 512 11398 22193697212731871790828636736285394331884387527251545556285930500233972572866344797746193380635856630482402975049958564830070865879257868624100598080258820244812675104380423237326554326542746419636069426789055949028055035964309119245234579805028425635662625407146966132238667221921519367468582845153162354589978825439839074358082438091707774897417047360190530367222935934146712441298559708064296384561123762941243432422367421009589310927437954045646426426407321791444942117282784040866782490380486377016558976486538404643128652978867478114964172187768758586020188018721384606687249411717641045563214903417259069132870673512657768462755238499565530751835257497764467479940879534097161747878324336720406344997092119270301591947577143244369794703948499415833744420097746531976283959590298050349999844337387288821081628989606159698377904291695064588242347627062178722675512618590375199142168621884429078877929375379244178900337636939925151493832811391273928796333387328721794258696186997738878199995287736356049851453590663079194457790204871377850806792585217786836506650978045216377062228945854129365342856156990096771596766111587789258632858177648974181263698123045249079677403112691933211703047738975769689180951260119739031190741094810818599494315830439424220140348367051919048315121455160611259129215462437789252365651766940009946046779991301459913060297567508114710332203748728958535618942918661694788838874940113475041029172599651659509392855589980249262329515812144802494908189847230759473520577852935315647961211437338438591235319313786811202593698038626657605950927818989255837392005069692373052788436689760370901707335226124089599057188615900907386979314394979471663489500017154632169695554239317499379154233020759709045824200797250624627455198846993817002324873124144009776215089364893616647468807786069201384019494961611615791802566211585596091762784483314437896086675409352993014883936988628786069751073965875615669514868860506030887586547932154661545772267740724680570516812714485112861315133199916423075690009567316810710166810544586553157710713772660782129401401958407250011022757235296820460002329535530360784019952394399383881859092845159715262259885036449435345317479153487909239486608486847587138430175598686564143458538563215015452569170707230116404535867158379371398276105472911287099078930760593663313023921962593021463915478522604972933842569654734418336600391360391864575322454465368322415349249110418706429079850160961261529234214541238801209290884510325516216853952313543360967541429343630638970390381045898741481708812481655331865533249313878581216016638247219890580479836561910943736431065739133990116987390569072724074689637939112875422696441473183821)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6351511211454180,426239027145876460515045,620745494461423620167430933272438637735844,117620656034024698032072,753317949385,432438610335508306702285,963549742918943291927048214,19635690198174948394316244378202175,328340167791729902159665489108337635392,15792016397680330813529,292594584795426348998209627,64662639518278408216746389909155943,22634428879038109276276930331907781915715238245270313859951862160165642596360794245]
def s22 := Replay.carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 11910 (Replay.Compact.unpack 512 11910 42035627677068801927878092036801665923778502582761854404820588878321641222583961804411329608032233753481060644105167565436335869553680185546224897477409595935055419273449621528962007208519330293081246226202757086276182227362157072974420356492958825731784911858668784824004985457503379913247217502084344953598717588227034566975198643197445774209619127526292586419054333330854455276865930437283479166658065012684276102211014631159305446975152294409199125919704454853194967284144674682059743164392544430005026381004640580453755920341626276331295214456687638838821713697078156190451003507924539409622109716356531324915150199682616944651031735288565163698614269024644401977369703051518135315749553093851797696053939916583815447152470269190865073984112641365551272109995414948072651927785901162649925304214356047047232205886002141898584947242007484271961680556825958790102663038122742248158528401232634634215382669617983388418980989625024585336132682720374107315976351373821320768045018550614963804949906742726560526690705970705134612414144759610783639957274057460998266783398613567923988816986081275696442120410992404992245577779210627246165461547127791293177189028973265612376233957072083907447092958873032867837977154700632831898878157605096168100011325524708022767307939887399234873673282399728378404707349003669204060901142951747860066982519337899311211139170617707940453834283337761479863397951577661797012782110796468514443527651834451615189046681453562225486053735226955379780642029973273551113875120792894304245828662161097754175139005856620301265944723091419380786183065164669855246491770919672172310577260898536575302591751182905470877210090567110963870203113932670801895571021272515839626042175740288865107628488577791999542797380744648463878250913427021594722193702478548238399437078247197903416881368491036619254615282517722132414947395477889070236413667467062486478446542696095699802833932856263162763741337924711145265969953801498319183588958949072878965901322755742188437420285734820134800354193154758470644959340564806772227878773217866147290152121767173485662887675885064134398823490543270855246952616902444494127951428455455401744446652864663085075259497781203614281882507551376767519155397273382067003520796875717096759531478482772031187107820057669322729182234227379121662875039708376836966279948045216867485076933840382951353529635713942280742709360995608412178839194571552625376349333264009633916839472954350153098006392634945186087900708011844302463520290225397178771323502377781110288197416271188069505758997366230759872305645768286933912519686204764147672688493375013366915249587256373533392059899080951253201243055196158275196337293898469468752561691749141348138711925279436458895608399270584)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [455241305239980,117620655818520418988476,33945828603309009809856,18986613462267366645699375832117708,620745494623682896996644296655210354520568,117620656062612000354922,13225180958057919924719567209902701,1165235165019701721468466612772330883134067,3947725543711943551165699642053085790638335569647773464540815241861]
def s23 := Replay.carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 12422 (Replay.Compact.unpack 512 12422 35689574424488921477459039060947168114969092684373618249413194374300969507466100314114454122914100062356604652029479397838498585731007857012821491368457174882959714460358304600239982205551246779323924996259896973290849998361465005526677284430448763609625002947054095015340328358709090368932935044383922299807288785813108598262464306812848674453751466391895258537007532956589882973376361713657031791768122654288922564229384783450483393668304231348633245314227371699409377393144547692816631024647033453189190178975056553568268675775660393465444481975081527966679269850875643591143313823779209488727653195613636027570803814880609811741646861759257183631576509320694364344498991800349130476952568142166097878210099777397816495529932516627284363393739087610270342082814513209177142027685883644341930276056681336479515351046159507599825372579987023783421899322963810907317964558697724030667402601280165766643978270993762855510952396512933816634740021931691962177184947094099919891368244840716572922299748848521241758936870553129214484360956105621907894602155134176033550693839035720024038290011699724252469123263246695180141301364396901110661232145565966417959479258074450794445543927990449547215634416358273171409417360609572135832206755795323885906866701672103290749333096428667478209556949994213152058230180389861041710292629149710619147862892002348516646799741638112788797137088861515758502358433996433048197947948299023163647130087192744488136777142471870157119737794017056770980818016432225211160809380228202904398425961211113634757082826188846633309405014114394422206801316249126216425255561149464543141246885273257157820360659635135366333980426667753124874989908738639767288495414580114267942956751994524484895287400197895993843465626431082235767361265030555305739168737688046070356481164701449908107368426722568350826113575035262784753579350572144725193602235245091616844264172565702509644022448025060280390315531424509507625336685977107582791439074155025091679519127730130694488238865296025946882483616537245334479747862354354158269476093937392301092828859766877077284158096348821542867547943203618526474018660063195862013052820988142362295750940168912846393711623214104622627851442598463996605732867557304640650043632399581420890788180532082936939821426393816559178959016331049245050204893319453791511623267434724446786485667900224621062467003445244159802141274016668427201120228201717942930740231774312840102699571952995946642545149160334776547353861849308937295299000628963763908643501199311738263939139330718185369007686693964634116263236022726340928708497942053257859264821473476038670649238963106518018198096691686407900540306309438344135765833483462963584703392660538351697173921289794513381425530017276)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1947336782830116525233870119618484515523,14357990185109697273,6302361061844298752026911709801981685741782368947191296771,1020183498236283919125117547271,282919191219496472386089849,1000364367759225882464124875645,247030459936599766846223974773657367408317409559811962792959600104755573893]
def s24 := Replay.carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 12934 (Replay.Compact.unpack 512 12934 8396152115678587174275836610328325609801731832878882837992390546872156787364501675336393952354959574987268515534447353143747599496899656759959831658065875327726260048520075651024018767695933642701055784928610891351842423941949687483077593455789973865587362745606217870245173512734522494832883389054719883862685732680870072193470019269328578299547514070161083932421482599616243895315721722942393101909755687176482750146085301545745457711992835289568232358644835028714344850595012962209809950216455887902302220774399538331089340094069387100691818644812661927016832011133847083207997899609305948201583940392227644075651508971304547750707670155038317836004927395320906325692780143017504544200031053592137015100234573225914331389100903176713722930459195898161779267043193547954148083849262912056557713137455940313236165843894238153272705471177704849849078514413204939697725211628978284527867964032889024626537732396877321827781122047506262230755393134131431414367608237094946272252452383206281060141197333808556957157461425066818322582844034159642499183149874297929109716641919560558783459095450730507270169436202102091754897319250973746284100239344942809828221346805787159568456737982848353120476482647928142118370661753152181260486795645618413940065979115034670268842034674203520463860112322718443419490330313455832155743338180795593385330849927907555472488990577876239896731237818645104845390606819766645064197753632144258888512530809034687548569566254575179800065374578156409220180488186953434206380865527184048164356874390522585946409816648615981490876608660447685747970651309819375699257313750406635722005950200233372737219500960978413600843424590098437785091511818276516818163478171061309453114327371629750585541737721497504794719757058798259011761612253666928838212476158371760603510766298268403571017174418773789979599542231261356417707031830406098386825832781346700117772769406889505213143085031116064125483001899151270625291174044313326741718943556188465232604016102896548321302831805543396022973645736972513437150641322437181203825705518298499382016881565252957496480880358015676682961634513451520995386601552601018191948057974554350047006244530977469881605042796117259224834271377583641946188591585061335084671144616701366525865614782983279650966637148129362411563451304298132290975415245943531783999000366792914437616142167256465712961650480900241126318919878543508768910751265874800033448579728841473536512493105273144207828629447047306796088212547790783749962666415340268308841860115252587677327257354498069809180414028658476920408760325572006301652912195035969707000296474686373965390756683182358446199771918088758733471376829244631229343192604110145997)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1342889216357556471114084944770119127051014731135962669862149567635,34536034084389447152943,20852634764703012583173056612152773,1949332491508777302561719017619476067853,14906680777336938509840,10437500164176585665551704033641028039963981335,292594584795459337299899929,9249828675742930463435460777817628,1399396623651306172067836363999699139704431,350539432175934741401662396415265816927326673947229586199108336059287877253]
def s25 := Replay.carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 13446 (Replay.Compact.unpack 512 13446 846321751221998770192571421361311838995532422176572178631079889483946900684976585297530654819339214256553169880536247305192692024114817795903557910868638836767599465666450087977035486792105460755607186030797482913647079214765288573770459320016207109910891089804814401176147823224163233237445876509049899398109332142259037128228130085225456717855402207556189418289942608709402520067955756174428432509505183213548836616139307977187711168690248182749885971221070905582066345966509644998772312187425873935647418456883426002287091510324105168789010755203797766035946581540637753533594763142335111842632145797317420707057149932250126312000488198286159923245948102702725688056076208102768753215188841957116888862671412819509469080528374930565077542340610989781611500574814250040378936827255582442521065339093223748525172534092704423227296723749330817091122196233375163797315075473620274208646152109337413469475096429973362873766687990237285401042226317319455042301711560980724994828444647165357198274458395738343738062356838251918668558950568307054678500987307239505613948753860658106355519838369564158134543417732490892819668400377010987764143646904175136919956387480984363383049750740510071012655249319518113329675281241628129243784147148200886402706271499608268743546242796893761081142449158367190292812877192431932280976874160536615200893019034492455057796377433368071026329803686452125331871167081714982405107995975706971070672685506584995998917925011718746660545366696289280025333482814775162000779328084907390456646516106488077267605005377183294075478579815321533182219347428809964388676281585503823813336452260422853413798524104678275372352409719113404584202841233494009200295663307823142258183777884700761704148574427930088972307643920152667887338601927505741211579130208661973534021471091050761318202988326777644770354409423053279752448415734852863755279091717986351798773067081354808787323593390667258002591069006064344285279753260480932709277841814480490677540896826383696492207012024290315643326512290618371056455244710055414426422891681047146933337514071970607314350781537308941766304173967099997011645991554080005457648732506595370896746246368384839985850676682713503244555346621501520768103199242685977243815422275429441714458443590067251787246815793913412052069715109565203349180237432843094130509999837700409881627173596631411892277192867154371839920925432543550409041025274265339942987119416329434146946617584449247373351432347716743941616148291114846637847764986082663247047353770620737045593294247980689159658976515583821375628140826308102944009980419127018011136653536887885567591713627756348781642529692969701013148754822492687433573123119587697534304410395353219248336457188)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2361693485992194116906412001201699414047282012853778083,2545487642175660709099748865854,6448301520697151,34011281055638950153517518151800095368073680248057958898109198165555029,11846294056344845962155835808429910,437051109358681656414162846530597898092449379454695473,1539931485751589757858159247787122899077]
def s26 := Replay.carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 13958 (Replay.Compact.unpack 512 13958 284183877363252113555639218009070001301723931113128682654901676581540231276243045528610846931637028723596279070469308694821150914073184055507608864910012829104750772345134398964606849318349865146321355017688060380898234677224861371389145185305683735983434040898055348602026818746059247251725427905024667643763909260023667324759147895968657108608533596343683994279551192875494478921957609544560894994505370082445287605748397872480658200342930443272011015306293676196068067054256586320145744990727942684302811634854793114745371614314841314698927510111644887737065367950352684194986336417254145620884073965423946435259262439773328570178356110839031335988775061256572734493905698430482306964990685251336096059637956699065425552303507763849497765265980404648250830279783611403944208107599151302206302461931998878554687828756990179460659592320942442375443193132822478579103744422567400291166151573822093396775599425277222890756333144936403272088227385464282456644231680818403057755642740195777901004171601824499548856934837095595202217106973144598712493226326640196514428441249349142142749809496066172461151511086418923065453180482711605750702082466976593921991519110617393849631333295358507054430476145074231075167819256701742686916157737976953409889203660413406325970678488566375786621442604541418826776080182601854303360586941298318871666900253491608574698796933746051178067526260306805217865258813169580481483312661559180045732508892676528985469486561354738586351366166707806870385373492353878118626807933792790036107538028706515469984344405907960146769848051955207411678322662135979449393692188723250314377926869215388919134011283918110246944115753164392531132098882247639654954780235537773034864905970138003187835667274095253937819421563880632703520295977113178625476563289375705002114562249830674650398927815838968058283270158806373695698494032142965165228032830738524926779500799456064411793059500294969236949696535921565129373710549498730499622648256299022347622844321650298342684690041063287596193670109033890814992621427668222751484184359975855463185000743900573890073656778303685447775884605455446091045991125406485390028319897939638229317419668314881200083921285198980716734455665827236589635399282121215112717193819459985630880557763166903051697371152796621858021576717049767041127642257303351975586096329240198866846542793475281191841872245605085179623418292514308916855814314975558648731443858671253565371936356968310159129928393162803537101504838937178850769495136795501023623631366276752737049737844667270537545535815413149183754273444196821887954601776261491043321474541958770229873558155452333181176583031120899798122205830818826069770470557764904571506849)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [159708816715675583196303034682893328258658001120911969772255400,282920226308923782804420807,37930721382711760664788,19635690178818851426724154555120220,97866848524473268967082471841778529771410472615066605745507012132173559154983483392437275253291653]
def s27 := Replay.carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 14470 (Replay.Compact.unpack 512 14470 52741329958607937583928448192583114837139289956585195412631437115537569635045302650575700119609857128138520168649563073317340821327650320253725254115116955590909359686081587530319103662631137176221989863720137749751501560817633297060550137412090750463674297017839778633531278988337878503147962017813808011847380259519308330465613653628103972602306347130195553879546319271431134808987730947975283406724496202848134488518875296389972506593137353817963076134741524795445188381442987606751199730186466161369909387566410945968168107710744321565951958012126841198179428147945393216725387308187167088037396700833733711344801291277830292300620116490727272038440368587182592500162226758896809033255870536958568212121953554281298280871562818684952440132475544991911649492994987206806586108110982831037274608006282339893992899402342380265241473552406379255685434922937879889503091367081202921713197216719527518528829521018217169403424995992054471939237711217560194029361216609797446968573869587331827755584914044667911577431574100936941946747167867109565930676328614334880929490341346101784638520628880144644537443659226527107138499641885584635587948334279863054268573222756554228033299171823924759132959894378945727835089600525598510858819937867434484790379679174875238309526180515577579971142514591715764049051829208380955332557056089278301560721867479872431263508306208240587102812017905182071546398226481372068404467225449463481761869351798589861427424856176831302861361413722612349648030129636224440198305599880935793435853425393827319816015702479966692096570447716312565067485898040807968366585546902116060174230045800587430147600590083662059766718642640642642001467460543562060152780981412098184866424766131823384925263288529804347870462127988329139284009140015815827621043255975186455152698691177534977972764432681057058486546098128257956584244745955945618734947878707544175932307088779369435442847137820442384254797133935248383668485619980023345164159017395123720825096755184950691186121716399019074547589796788775126767202544784828689939732974908059951046185250816633527319137826344813119438155612721277769927348756536600768186709292629432074996443891936992933791529977357920904619122409412446615337203550306729654081943803274457301651920973183933044951567601396784620569472981365894454970160207139840097733063657051096640276743996153881719619721314851034948804204408289476335171203979788114093826298762334298111362036300958283482456645944787188838819566382960150904757537575428324353700725006008787755727736185305567431938047696832264111617328421079224693479586109922101285705168559816923866814319220326286309649613217658999205803688568227752956961871935860310782537690490901985)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1610759155]
def s28 := Replay.carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 366 s27 14982 (Replay.Compact.unpack 366 14982 408732587253156851696511892696473593281004866348371049535112522202650835257270682514895321462662767782704820482709781107036620575285643591668817974587878578546932288177075837163368684119666487104012411224548929535597228842230454477826794176549260882995745607747934609048546865550904083125719028253817903771015644354783041689274433701164171214263586609292187341816623227887003265707608959483880121740236597334582312161372071673919396638537095872720267511631160501769005604061996270224251176558249129106422695673516134435053397722961300344127667070029839343928427890853630865567231482507075001388087841400219775661691598536271058498482203348291713367705772575886577247730179052819285728120188241949625186603179715413597220851723660721651375263960472891577599069746395568389019826856814662911942909424268659179949569137643757116445284614465249678209830472508998971843278299492438886556362501463216839135431885249822822021345443112801161604979040078897356290380993630314295914770244870048498184367456866678809326433787691434480435207282206877532464373913443427631197020624953932421090361396309219201682503448850383128454140842643054984591899194089905701412365695592221389539966416681549891760342140075338016321347372747627984672365355968777681373086622681311391171274121075360078397144365888046535210281883579951395729863541985897492440497316859616945745525581990452223716900519983883700673042132522715373961945484057987588791705858934063152837730495783117360938451457893038639956025245044919851081047776843239815293966868962862518588629801333272932394853159960159708626606778350957131672849900142760585594503252676625136812700154512378986868789297916461882677990942840376471748810233331980068401438233357884482628147856274207160588477164271559023382188480391316401993925116433116804929438701695925095919614692870467179835164045393342093282328437628511056340336613040839953815255028001518505224244116335917026334170059944797053581632754217155432633)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 80 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 15347
  rw [show get s28 15347 = 80 by decide +kernel] at h
  exact h
end VSplit

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 80)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplit.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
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
  exact block27 (total l z d) result b2 b3
