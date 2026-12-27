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
def a0 : List Nat := [2952955015,5100438665,9395405963,39460635789,43756127375,2416084113,3489825939,5637309589,9932276887,27114374300,19595953310,20669695136,22817178786,27112146084,53957919910,55031792808,61475030186,3228670945582637653257380627627,178140481815724,24430150830,28725118128,24430216370,28725183668,28725576886,28722955448,398961164933269543421543610,55568729276,58790347966,63085839552,178142092428481,208928418006210,244112790095043,173741896598724,23356671174,24430413000,30872863946,24430478540,30872929486,30873060560,408633752081824888564286674,57716475092,65233585366,23893542104,195736425956569,208930565489882,261707123623131,191334082905308,24967480542,25504351456,33020544226,24428512484,27652162790,28725904616,30873388266,28725970156,30873453806,30873584880,427976565483924520178877682,62011966708,28189033718,29262775544,31410259194,230925093012731,244119232546044,261711418590461,226518455518462,29262972160,29799843074,33021068548,28724004102,31410717960,31947588874,33021330700,30871749902,323293735519503,37316953361,39464437011,43759404309,39464568087,43759535385,43759797531,3822993396831870252159535809820,437642407937309,437644018550046,437646166033695,437650461000992,37853955362,38390826276,41612051750,45907019048,40001701162,40538572076,41612313902,48054764848,44297192754,44834063668,45907805494,48055289144,6391099,55035856189,57183339839,61478307137,57183470915,61478438213,61478700359,546468121146503971635070281,4496476307207549783285581415754,459649822459211,477242008503628,512426380592461,442057097512270,55572858192,58794083666,63089050964,55033824598,58794149208,63089116506,55570695516,63089509726,58791920992,63086888290,553722561615998074919126372,56109729126,59330954600,63625921898,55033890156,459651433071981,490437758649710,525622130738543,57720604017,58794345843,65236796789,57181570423,58794411385,65236862331,57718441341,65236993407,58792183169,65234634115,563395148764553420061869445,58257474951,59331216777,65773667723,57181635981,477245766600078,490439906133391,543216464266640,59331413394,59868284308,67384477078,62016095640,63089837466,65237321116,61477062046,63089903008,65237386658,62013932964,65237517734,63087674792,65235158442,582737962166653051676460460,62552966574,63626708400,65774192050,61477127604,512434433656245,525628573189558,543220759233975,552018464048568,63626905018,64163775932,67385001406,65774650816,66311521730,67385263556,2098629,6292934,2295240,6489545,578816148940,579353085389,110659022,108037584,105416146,104105427,102794708,19635690198174948502420228158162420,2624559368085010804307642567061520408348153,2396934838644402893361844258311,287800680329158290048533,1479881782108676173833864732,400171271632788049160635935,57184502513531422245,4971874301383395579727426815527,2507594167127280133691147820,4561287216399939,270386989952405704541765,19353593214428036443789411747421,37401737595740784255,144701556352,19635630762543886825346844531951236,141476595333]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 1158 (Replay.Compact.unpack 512 1158 174604611517860408093789938566087133634519024309537648033236250693974981676289463971716355391342345862359198960739794375264983884125582628374271901061727285017672677781231250537270145964456855107443795927460778763800555846080789239199760227992853828272931546736184146046436018386733416832953311374393129030470621334315930436467330569410695990586076499579282282554779196916657637539444853956686432166688348732752615069358535364645611427705783357090314711200332037831696422982716718258556763553986186527137806474333197850122707697568417917914228019193105113200252298353253704566967310927763614764754640210058779154756690919821184721529867981276642129260822852314542325926587697977506601879060548329111396266335893387996760597323547989401724062519903165849025573861659582201272979763130369679122438558723212308666010964847378903318180427890212557216904556125832356494574519312721520774460784065066644414386657674915439703728575507821174023641401645740831553547249111690132996263376037614379444755770039395361968433503798407579776672037553160085198846586276677470304493917981675063420354210485228637391360048361720447479522625388222578703148477892574837166311282211396001358153180050384609598453171839620923828022767303512422639292229913118258090290243928646029316413663115257999323194266737972648388927877382579017938317779731401463165723139910366345245150776602555860589147607864219286659575500717428054151498928805773051475264919216888686990696222780607400247178511369619719006361302016301211041214856995010430885475879889402799004940539786771024298406155065823144148216262146458944344425870038197351883575309859040088517905329292487104090014806715429068553336019271619967439831186773933283198411146430775325654996335035106586239145119296964510749260069939935554879985318755839915425608467570317483607691127898516647127821169091674930492165307341225864444268404973428941385294161043621152301908815637432265424409694497807195215960517255317487958925791578111601579062439074432365802973526808125969920735174369516981062075383127840749320245537299998645527792877545568245229987088042855276115262532339197819846540325916526395445169237554837068639286148490491224778090847590156805674674618198426233513967845498152262711490593349216547400672933061867502427321954347248023134134838989813748696187102412520362766676139815139367366670394918316260320936860260130870118828353225570550663913412507061196160603980320089958348247555275091820700721647424862705191512241100385464010077440772806375084481766345255338700298455962660477627340782013302527360081698922259657694917428879924020982143537611133544955088058662001702329217291103245015940129176142154151243003659550544485657278377138480872536923258653673899422521731576555254801628109535952855125676448111071848288055116341478832899682909948347626942940508249764464359018388687443070082967693949373887692133421743171391731574749452000122416814244754189423271388840383238161005906554940644044294670684738861829973939529933071085321389077571580043681817415567463734334983207926985965376017903301509312074414686085649728511362281959516978832602977657979188669332735457003645671420556901320028871387281599221389581176730011731700311702192783894579701878637000344708623228098822137599551790253516673564528118470655542618867398656345329460868985721684040781392262873437069317665013756511075336090608006663922653757616473786401733751354643509072809991863371069916515270252908561338426921690421609563499828721519207784295526670376802323113516635889767475541352297664478831627603376896081926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [75774596511692130985813679375454373512,9493217590986012566728673652704906,8600751939836381660587501243500177,5454189463242413,1909724177452140351,525629378955078,37365708798715365213,2804966023050441868177311623,6263550281156515,6263539543738276,12855041772228688338049006287825389813696444,6083219099715517,50554306654643357631,3885197977667965554912495154884649874383629248404241940377711871958,401547307883122718872407483397830719105054126675277471851145627616,52067608641179125796,1174286346082006894612073641598510446631691841788830371507492019531782531206430385185654879,3289495294643636233864849637046863672530777772296634902054390561015912,4206604459188644696932542417317929506099171080327311839965588407445423655083647895609961368710269904159438549909801093]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 1670 (Replay.Compact.unpack 512 1670 916351351610073023441759167545079191357754168250288046332114024648665650644818021241481551515931634933732287097082217161531488882106142336501746686218276132557786181712191772432188105282206196026470675005755271284665118082809605737394377116594264427397127627046411757544041309170366408905745905866678830362330385067683885592751998480511844851232322105751634090205461274038693984419603177666383278749670416042042622779647867460836376626120606725763116417946867531751226535806681671725193906362574465140902276822771990697272798446432163904526718140063896312037405553121252956234896447888333359844263405278441106971956225357890874029485957555282841520531604813390281774627489330920945434416333235201956213818768601481328485283367088879515348739841290648713805117471552714768831967961383412149648550776483278263466052127846547129381164475039657800934750502544644820366497888910384267082967715670299457940033869578723935487797294725910994046434689048360132013836725897945819220658712455494180661264131538977771155734231284219560435363412886566511575501744505597873528567315528134907009118039864616632752479157831896899248965472959441620911896951643196342279609264111230504161674537130722396292026112621468338848703428969651904944762527178526977714077690939351805253749981153474795303837616458249177736219391391019950075240940204070375813991782595619681909261639382738064753771572106356131835735329705044165971679838201583792501172040582598669383892189482894581103020694634871437339176237441029443898018361207214132869249623810658350242866042754841951450483823245263688160374499796081209949316648088442581019239345784047103429073275912535014996012386498880163169128566478227152362701209406221228261561029177771377635651355440576983016868280014064677215670450526044750493900359836786919640173163758116419018421065289232775824862928454513638168117371979608444943777017205808892512159280415358963276077766138427937334909732032855948097874740755438823924818192075400746922082196989330887782151242190902651708189011159798006406372481332435075383082141750125865318781440925027049152079251371537496330588536958378011885462412271089051011346153796334328953067930912675813912665057643072989546484876741563926307757260343999059510397812825845524025597596225174107384457006435439943898239366087894751205032716963591530176772401253497110770764564382377251904672162728496135327776735727022530455877149961624763831600064980909110258263783219508960230130252866872891853074731672430516588342330472061944402527229308980175689234935978841125574677554642534098265999709591675552157590534928313021442978797355410360856402854825723685710787979592602930736198874308742336067805027287843448553703145717305665572526487210028041305)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [17267773937975604447463,16825052080226170996975,231140449542098103428061799409453334,46053010896437372841508648876810455366194951564052313119629212609710413,599032762988171866931115195097844370393175376401675755390846929265,4684911973908383321418667162731296015509145614186811115472674785700,64163056037,16382330222437545970090,13283205142868117326257,22156289463370659614588380809717,19635630762543886825351243653974538,15958412925344336452225261712630647237184022,841376827927,127163199452655417637113101357942638891169417768,360418849718445610797614,61915211670425103417594014057261209603640135790112478530103,7558009237109515651999229934550236498906964744272022145,390821314518001128376964,390821314518009986747013]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 2182 (Replay.Compact.unpack 512 2182 1395948062119293698860150741953054748483577087912006953298298320109767056471510383151435414035709896338578763163730608495338608138529747407136495764404377506585248121387555540119797741899327661935676271600545365670100427285699015545866098773363817778920226519892816734651359426412821271886076519713045093717842573585993912333732005727492431026572785792220795917859825115585277686241639020600573734143086169186681877667902464220751277200691769115944219518914099413142838739116317273325430118969786817094513948508251177539706335852044558980636771027203668462696666835996919775528497174644345823064732149456083748618118159107131959184858484309265113073491742535576567428311984933523268771233011586667162135807131929569722608603009702026875117099897484277382442023042244044708658926737755483589650694417494372580186760705358006860184291666352804484074625294693309367854225904514260629619441141778874902550897556511920226657926914616149930885802779142707756127778332865500569296279802850642866281205805821571430632393692982434397712915975299184015624028938257013236062040748863721274579150867908844014612775249226516372411101834291403638321172186228504484415714371436478116960807698229166933603867118411400107069866184865951606745507523133219356252722488785841096273088284784024717453802477264240927821226645367086324721271890274093377614519279415204475462838898352846542773461823063372966002899346625545262932281763426681750863855952226289072201295081946297246742403947826314006910732182791447800665823988504292822331877279187201756021217837889578581315561671896009163430362622208120500417649824806393363602935355313244752152011445039198475957857373436883889150470927521149752212879050382872415319710188499804215258983129759565711787924756122118411780638718413567184317244772923632426682732359219738945107411572018709655197541133196625453794361258485283291358827280496827557821112232062005688140804566510523208594774601333847888827882634438225474637150159442205886604653452502587801612904944891462611337748370998277343069835275930357208237389442815117180148503172754943583744003572418004182734338586106036973715523194359221723402316290978829428545154527175348199118180928112499978567584535818813641164211519737196587549910439376863718982690989589157557243259522274980278268689251518158439472939494085203597232016584438048745001793277345165552301016899828672504428937770623111035139409795714629703665074817706132873032440913692314443504095056482439932046297443423054124606810934997057667292282753684454605923024319658433236227953391541622024179545147458400488564615937097212899181532800756436788893552948207117539699781348407700531623793788761682980832346567683342454011777860262904731688304066780951520457818341600791629780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1710899956877969,46915041911812852413,49112798681635457739,438345207347410914904789,77834655626380116041858839133065748588336206296268617681655,6712216523868920,257533272475451247096033231863155454,31318328381835648597841855587257088,1595880112591184811087451657553561422736,11330063552816560420116059260238212561337748444,141622805460549694564158121171679007689301724283,86144255946751490308094388982747242788939038606384325475813299024449244293]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 2694 (Replay.Compact.unpack 512 2694 13178406217368598100254958077510376645866143811824969215392995118056930883808099477664515979489119480110973183505609298814469316260458404930920874869874243178835804253632613895045050591296862220649664756979637161722388868087120759909948173763579183412264323232084515768802513382037378497953720722802137300686388666877575040925307299478830329292098233695733697730194851601777265245290948515391058891180308350934938104135183871609862962933501612778984344928264151440641670018123263528841327750263881162951226969317633550975251862507736398663781487230452364593699849440739111756238883338475799985938655482310641937919910531291378545487302251118415186162220660260816614329486246744592938329615775618265227522552112108123712595727054021050532427103173685048001478689547676568189029826936029468509880652913793067407839265644994593229829843265384196016035427076801921969849123537664326671129433809264762587413189304330521325001637712222679320427629540393933892723180872288106475986391382123296524778320902491974610049113385165970447779489351748352571138275062936525409316229519791298825483510748175632445325268923804462456615928916483993711351240808882881119058982048002095170582313944377150239714103760774008215611417283571804910415484715427244301869586658173235235690526132781150674519093376130668444575405823946744037229541868860515412865390357730617744378947025230081781214612873655332258596421532370760971614385287491414213924594036214698039353663751203576806288839600529596869388989677886542242163132584867204218543095454945947151757049689949163928589200930143685564587335882196895377191762243332410682948119519724827808306003213641217977061938058122766225224908314519866613824570959917275560781045676606176627113630079657903203848363369809138457598530988100962614199256064952986129760236634489099790601431068913767036053146351573086572867200681276367248363631494257829081453668311536615549930370279800615600337057007631956431170583682525127082310147972022354577328628903344747650996418946040159867986113519123860318440242132592664839340357583514407565491002447465359958673291374517868548787046420511792798714796023994586011807814126024935784033633346547308727056877904487170483804919438012332815319725679768718012152746374937495327579643996177393823044850662171996158247012742374945273678362724264548232827677017577296567681150095658205210134408770050754037440869995880241131446741060654343472177732320810373587428717513273452079402304244993378936573713924532486202788032880196899679565896601863346440786999596156878918239724969254870775831159824774613931089185333667993020421610859772959993599997160294172314720778265796941671145404710229316121658953305884819860789029957144473)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1394977756804087913753209777484768580378983037629861114,49148831691748904334,134354973433370607487326109099975457427643600303,5726933845511600,49112798496683429305,1317728863055455667255627614407665375120971,194809583983927791787025351705792122,46053142536802056617706636869659734548173012996656717561384625462349445]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 3206 (Replay.Compact.unpack 512 3206 978796248366129689845815984546760393192651047173000656869425598936838642462538968522788462972530737495251843358628747167714418976700739696186859502188956982187839574954295941938728113003291795928242161295341027769978688072521119020573940201087537578968586431903297412435174625803699365210833918854864017344238557624193191415773531272925578524452852186496297819711250511270956464643457409760153905396336446048530213518496719865522066923108322793770409518509043163035110035263958601033097174901858742046512419493862577857605369443546614016156217673973851924136512830363992336961939917963432109761400208887964204237222436072952903369350897923886233905279311179512796812283611142296864364327499066622671088785520780928371771945834178965539736829260922739918279946649958097545874677005442951767760411422078230994133541977274222773010472166983763880060644682449102238420777883363650625035294276750524109576831443522580487581356099469151170112124557589093639291276277371594235582115552753731943284779352384868198431213405900556499326740154388625650902000743463000255321066585915325730740438254785463418700513774733644719119646542014941711643363391852865797592365984780724359423525926673885130520283991136383916399502023798635719754945432910996101779122778747405210289061565552301724795149077205804450283933744701847215414913556014246976121583701278900101409006293245420405828024869402623566722464536060861857402486590162033821174490623636739220411774993663982658562954529785001217521414571772975205048712155398794179481422367933132758924030369281597573018341504833067536471625101816570179914925202489043138090792391763159861477795207079543839282580792606464651404290003489628162990025401732432005372286008455993199628451494973818704127907249976122272522778639876007808869740426521111535936360886313537745452794914887445285196794789621689060795775861598098678754965758705605622595398580347957581903477671512248721530918014855386836432485455642801515556112780308479548582341658411347979161273466393791929691259652939817803542213402435816959594928436541670877778550869615172802520354030339829104025913215477842191109735943703627153418458650268600740623347287150431928717682302489268513574200894561874779317228829979762507965738336779383673148785447450093041875515610187049877536056934315920188080550390122897959215778892811948093713269374824821613678526534409555343888787327899241306755100692940286408261631661439198153169455955667627813610568380826775787512721887767328010693973981313054405760333396218243555587613648900483433301514265373626848814972226369274244170916752248963728563569860641881739008086269115101621717489345862574697118071272292145310922490052361980645547486057318419848135756480932721199400)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8776928339639533349647169721174687400996499497081278242,5185897326874412,3543479493238532533258620732,181504323283931262971247827127275502,32368294121495256705078062858891000103988254655833732762626153645248584,247161311002117096700188746720931474734416387899714422813679489838324158553,2312628976787320813552324917266271620942826106600362993634636615372285383087538609183561574399196427532527030352039192903467176069]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 3718 (Replay.Compact.unpack 512 3718 867917903052620760363155296716705381933666234845589620273424275698168668900426949780085226912585154016379999289762252034760589357203381615303594345949051833450571537907092419505640477963013075292851706084837230244959175082477640137680834740767855892315365285043150924351652881420788051016434153216736100273909208427025199131183080218106466792867567598226844271341491162849122323413884680562659587500630351767727600328094899643901210346378312335943297367956676984665402883655157798465794703840705029623422064490081085688763523914842255043255171180604183144268867544386497483293197102720534821670014701379781453723453224751822090401689879622885365996040062334802463028094185447913533862461108671926659031591643151635848900317041056397270783290537917564664718973167489263855632542236546693814644479705564344953674925486093458160344899287901861609228275474790692632507336967914869089862361746283035543635637956785391763589673470972191481653957790495108489368841898293927808898786669936736371778368254297843319731181100974263314069432323839554640775868345041796137345185910763605917266729284681339925156099123016092846447841718991219897234164293750537248900748870625275485758359690235739183176676032498201198813150419439656706124091388050990005094450160889262477340294851976138701270206149658203035960651340194224465379861269657447291041165304550294053597293371105855045428721129656043220483479524867857515574392599992641642224271620619744268571601190988309015166868143412317418116611966362416494926419425116390755391009697578062315478258413320674214188751233179743668969685993109858304882790421690293165912783997132602022444035825086586788448436473835620676517164526939439257662711839928079187817959062286076569158563712208285693196852654094934365072634744742539659355660650476280038442422327637797134792790324262761902146270946369069355627217440552338744699897668469275169742859447346707637698320018251619616226402333768424073594690587144506490226643275324709064429701842685261430956424974289282062977592696794618002123480633419762428590814888481582914850548081991099042800802722842799277219238846316627807367572084705720293196428582048845032431591399528425075943571904888187719731627056933724354235004020842966944375113890677576601701737605551074169777524074385765431875403110861048316008757151852616626701122926762950867312109648504871035316185950015074819190502329967888968924379586563248064726659427318201242286658615690850784845366399861856987073782287408176019052124049469425106844911556427351359562024697712359937977841759893365399333707568416399695635882595622321475188303298797922114812786106918277821665080116283079180384235168615627285510306796025)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [22156289463370515499400304955578,2396934838349074835400766656714,35864578228400033239254,3494173864941847968695947555,1486806338124780628618582850824982139239,582736781502970339764801896,18986613474356920134015621745873268,247161311002117096994463808431956463031639774901847687931661854815069180372,181504323283934657172155190661517882,22330889973112393160468227769689169734815506227889692981580827352870760313918755461]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 4230 (Replay.Compact.unpack 512 4230 31142519209264523510280411818962401386427032262932603097967191686365855617351279556499967235157948055501154222526146530324964426563763141279102108177273253325276071380851441119157674709214050674393003877998080306747545040935098694783568150116588958108861290533375913750175444627869300576999640107409038696061960518671708447710779500625292343877303784561795938239798174412301108893297036512843999555933058373306094980195712618443614514567293637862364016813455417593951455863327934506144252781449443676082159662708315790956990827114514146934983093451210794745172810976589521085300739853584942042233437413431047632718179780037680594044564313064387902885949327339632519835386948492870841984264218194781852714505780343410794052869205990827287820407280729058721989655374490465762213811003754461461154192725484881600953850540210602951038690130736187166710824254905506186070833483794763015771237253621868786415110824577058405757790813432635875455749912138628880624142499013622540129675401706916890312363781889447329393565866227126486121200520031035113490793144417487478892506567796842841336607271192259679690321797207904887753918788228957919201877254311768489026427873986219738380990167057034823265312613884649245541002832374011000944822888121178410935315822814884115836296988460048619113478322064858824891157948110264561332041309447529856010339974217965963216080087990137229878644980017672575308187032454204160386633116797993817065211517765010194958674953651652242729253113259279099914754378416953417857059369713302094800658787716218144980518225083635873301535332174385744795377020728456739815575730992622439018838936956116501728693719972767953150856841888234520607681379032020642300590880204887201529768512063516790666673648376905559554484701374620469806543424762475616014587050979187992807917344749154298546164534256501803131996236845391844807312665392387406112273341080774085292808938703410388826206594596227068021888905826219676857500226370902632995823503498344148813657486592960945197326905558498303230671464802086914257883517491886529690539168397833402073175769144165482168997677377167484689098035512551152983300160283032064835604122420902216652234610925783350386736649669425698654725970604902722293543363350076837185334409333979511817714564845723311210361413494121651709072070025501638359565647905834799510073445868613060775817638916414686096831779799048067019064805684730757234442244492375951272635037391478854660046149908900399775614645576456658735340104328042819330052747318607790512348702457329159758984484487262363930351738512846084149668168415143052866399872199495194302820335353475430598486366666064309621041395731690130009176069880473232292211340050405201024728)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3985087758105525422934135478,2109064499179728106839551658023919751878,2738753344553816191041522139134494486303439,92816594912827236355456608752332151208353216271059,22156289463368443817183435461640,34460955577988784762465416299079091230962765282315464707557611792279165336218767889241903869025561940056112207861364462725]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 4742 (Replay.Compact.unpack 512 4742 654555954103531293683261963184574036757301913348602151776235339098057967044288203548714205239481540509211384407463343424511056178376720864355801894613644205967343790216214382262855925099196082337343883968068989337089886171328356072132933149479233193508019706296762820189633240887110574414434837922720885802217396662983142137568189739007055605739609987662270128422188560206697185262551940139493964460681898359627636623728631907884982901694237289654604832664357805803894514295777000159538584602449319087476362209348973602514357352026680806724951457761267213441438884945841849521702192066798275117798621433925913442738878318978924398182474820785798484569565914253360319082104978728369562019918495482594990276513871642681653741019310830632806222486119250923034089291465107952137219204423980164026508434801561977832643985102780516751783748237796547274046546100644926568071001426830754071143686847323732896575430369880331157053271572259008147613041016484997131979135884585482671020853477827032915440008686187238589351902152122122811808154378910798185558517035609085663108061182187510479745968614242753152385244383282764399418962171840388643653978961899501238579789240660045328174566528650452302142979607278263927895814019747805861482211813304146589588230549662062582784736841459301060844714158211171872972235577288194139494726812394087871197720475346744316800954759867515359648190022424173877438520120477112447411373244882762978442402712725551097255858119231821472604845535047252196269817929707043707850405302933201911040298198078573810061710081138357131609853205115113194156738084518876913167656028298827036673040100204152992636157147808679241800347218123358838319607965540368389519818476154465658842662663589008393753715003158048065890815932680053823283293951171754331350013105448513457198480919741463190566055119229639833237562269122737878495440010024025643815603629629098897755511904512246423724873709366910092416958731275882598514831083359705252203236311964709517376616629637318799423916468128157395656405110176275213881221699126849364222849827054524766980567873722394297187894261781784848354893133690215727794475689165374348696621372070345874254474978874723649752577067289033914565533411923580954958866091733111966904779237089655257121686375654186077645489374874148092595101617058793765753553554768608734778705866520349784585656434954552791848372062739059929496169753129254286152050448429744531528284701847652637229775688019049310998320962590405283135270616805145803501919074431436080748318280448358890645070031558513179548519972444627562386299156758963424357349977872016399124802343090286139711225986462299333917950529739567201616875848084059431204879896016953834101805126)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2704625178633843220074894498,75774596511692130395373727440393409703,160855087206757102136158405613622465714,2396934838644402893361844458676,4378000272021492917,402329128458789315253452,3590899736535325218234078417,29416650639915974859046326768855,54950356422566941919,1732892874118368,5289125547939551275564507112057718830215359471016394737054925460753,432147844362213740647703,237570944619421346189630359269217579,130608671437497098146340771073146685433487562051,229271984471235955461225601520091724679550801962345164542097620043015689552,229271984471235955657385030751282354028738677287972634849608352732943521184,27000194327766412643341055694301,7199396560004492729605847925913013558547684547080124109104047572839561135487640741495243522948974147442309]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 5254 (Replay.Compact.unpack 512 5254 142710822758793873566119140461948994400438328716783463532298462493300914714092772069869089819609493082525899326243343177643933072271845589114524035786179323595296094492436211298658946847847740964229153700541735637888657098045389022929009868591769320357756907373968492419665099545952901373415985874999813507787231015394807747752227907543632403623730984008452547299521988373212546489205608059879812404495150237891228506742015138047861023745496509352698179012218337527271441655675117726494323912874013925300042626579996860390975758948807241254604157033885375485153665752276474094276067473501554980234844838712157415628484601481976257944844561645667315156770037624056616285274170233701349626365242224996570758055185554640491392879156872581837687935514290286042882782298960964552851654674590892471935909379820064906334596121015430959447817140726432155127486725407720137032730325996706731944024145806334751684910170882148911210899968745550020023577441596801248489538062146423853841611259436080618160754874151868500712160814656913044796007978581920419972119957626866775895298990131961971382547437663896812291636519905112220454458274286110849136312958931911066961229268568534933378745076438183657707395949886981512925230829800233663576283332254781094022352577308101557401261654590719857308152442499256525223341469362625402348928709153396465597505044809996777121390972708726443146677250447392269917638176582219016951165180418666772008992006939561982495735162258643814231786072276831979375720921413570554786909490741038444678117462618316984926209002972831963456446836869393169484645621995785330428800087457620695932300395841402728593096985410889112803092209333454300324046727350484210495276403750988450453462360327768564635310119785658096544704038712202017216020042572906521249835786429786768543117003907520620127739568426870827422889441232080003996336605543552771543400322193569407850478051881651188015607407730311741663837713976928232298859280937961922058153486297140380078056052995873577714779438913634134807830673145586854447202335523688936083942018779124452117593989062859685357655258667453247461578064529054764422922710763414873117740006535333901484265401643710087761773542749567399184205968187950550685967381392877504721686069924582954703383315993011859980558914039715507603537595577269900302614894373304437547646277965438355186773124811119726412574232059063306071694631548119527663619378474445445195914090729001216049316429948444968869541558026534676507000093291477261020874165041196634286807824788912194278350282705521751949326732661842787534960286154641919847470856606818794500079513618114918474141262967818090181030964778589306241485584038857750516890895373074118933978565481499609694795427483416)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2901770134327650075881510572,2098924766897035246801719558989174182471471135538633159312868902500071156782803,233689102133181916481403140533207998769625751691819906138657988003363854169,31833212569896047087773896841164,165630317720124430514102095975095902617891383321255202754928658533644774379742273214474,217939198166999842576756610469075006,160855574103449178131790480274373220415,59014157021666003988365511961990271041750544534623078013857235954341618051883489884956241840466516615811471493]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 5766 (Replay.Compact.unpack 512 5766 812552120984163501975936595569958894574226969115836310921017597144014272007867800652669758358241682467976435891956920070191685434686154601609279064351554191581929324259632245842912408679270207792993997542444412092822366770356235235685253891635109901456434270102350157389204367271748071851571943170160034810484106378335829776204251803710387774191165026038329349979280468966249013637690409965358696825592115780101267637466880605907469177417222270788193077086813179976491558193035101562112629947538756419460767403975240620691756897582597270354838022671084493422414456071221063116046980609637142039813042860454389048127987752441911179719822517580757811893138616769066997431701427997898123278697665132463269691014711472880272623436726910483798016626586434581876211018645598490132076349597525543091504226282110991493822749272394490504364826110140212913897502381152477888568591141005886681156948085471909041688136373417915632600547195100565489913447356114978304771135106971335431391639396271041883373928193631646497666723185766981147047981728706899894768755571812507732207651567556806928544550992112722709749909340141026411783938706484298656219493156720531012346519480961214819651823718290101122935764430313090651774330490882696243731851451572552455237937648181581705629170628572582067410765210521922806420279832678680369333107089668741392567079852417245895035122991925281515786264375625721423161596851865617988398440457540111690778027719711952548422053254121586583391514985647644648302336895976664992875362962754436226653737877218961805655794340321564939436263658560389160630814673770347569821342716666592948241247603362701061503853574007667613125750308633489805141984380911065268286681661854113201036071666660841966555470982684918558806910885355385538442235632235628007916149393923561805191566799566330402501846970410440810811418636934945373011520646961904397997408054998335247617076258205680341378514705157843134608250378692926188458065021835247527139824931282907207097267534161664733705802825744233414817093109530946832330777629206553212110327501938037845582566996814704661734652019661689566811018041074975153692777102525719442277128259508295240947340287443297540043811025464885091169773526061521978388203697652370890211480255899055497643801352816424090593622230717348018722135229578438230521446099773392193566014270345934537366807732380504012514977997359219117509680502381755574847849288795031523359380496378232229299943562342161771229620887381779074791126050820577356017481815387138344678578050599530433638312690413528705002738875893304334765343874356180444386222850635926327572325836545330574207507143141518668959100097574604842425521855759251509961743253059916141019402573)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [127039434672418356163367477568984710743136802968,19635690198174948502415830111623324,52788364717027629468,432542984271551211575722,57160220865990433197,2002500637725077329954017227966458042816,125286838916004988851720152656595617450397145568,330154440751179016346150,52800560504834857535,54277741182612380248,4143777905682520671,2278085338660568443930601003651,20786788275070911389559138520242017343079946885]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 6278 (Replay.Compact.unpack 512 6278 38294821927276142452249706702191367494967269873352802120384779653099749445453998384471917416667635504799539186865652582533627453811557755687580196411170312500152681119041643960243832864815406286953425877792674331388809796207913847537514851803675788347137248588799879613746065501585147209314192904358698419640437827500500236958281688750448517670741621378597730358350126292511537913884791235860847025843695541585687188830003466061831080192135021208677375202422298684412523608562416573874932764555361639890222895462790040444804953506378828526114929501128044393043340885559297052053939691773591973473938974616754245027454589965926890232997138597754384423268664616637174884887224221586080812203968096783634677783167578547087319224555697261165754831388132424151086666948351202114239836717968815787876433933265368822984198542359641882704001663096446052346462719067196205638960213264308336702609722171568542682543320380827513120185027937205088863316636898848373133926393651942401106234614695508598635899255463455829803660291772214330823095810626433516614858781100446085453399898445938462821622441572737126171597057113294888264257679916835344841008245200976226177069887914603429149916453104333771488812354225431093931881390398716938401688864865767451723412342879783383311379293506039424595638171565921604363589430209636381996575165537859191735066448651823927548986489777598649045404476556545933577238181664461653988074597193275519431964233802524835408578608876980758030899790646140527105212891156002899800165426896614843802669684123635329643391558099289412610222542339933409150846128835832861409955797154398606463433871471460897410654256684223184988004996722650216157800837781092854109949215205017335460568161283594842479649729343114376968956174278676821254956424808091821234016423589035836850086136974292801501067725682628447060346131803411056203950888187468619305650458193427731184705303958477055018714376006960582774834252257738680279533917497097807239578565859169581314107013445913089994565687992924462929427688714206842226145551920182463611586301131362472149259365230113129137624588435825679038487977634415746078305018083015864831275516013959358627589759610167651747605364166220738469217708256545687614850432222868567534884083309585675164448517027400182035025037268658177466883727272461221930447846414628069956047956983696760669803912380926723022889525532138088258295801267541166422153558556475228367054940158123470128745336390593992337244609229425152742211013878023067520268725720462517634148794546391050721012280455700262006534909970047714766575732133528322861772838923794384973149696274480868655485449707408781053710018589762024668609268517318469916009413286650400313360478247140809057506805936561281045120)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33946134713978690149021,2396934838644402893359696714399,35864614112042992999074,34684022491325581695663,155538337482896685709545798202418207412,2396927583318345559734722239158,72575552887479,16913439417,16913308347,16913046205,16912521919,34630245057,16376437443,16376175301,16375651015,34630179529,15302433483,15301909197,34630048463,13154425553,34629786323,34629262037,21208799959,23356283609,27651250907,23356480221,27651447519,27651709665,21745670882,21745867491,25503963876,21206899429,23893613286,25504226023,31946676968,23354645225,28189104874,29799717611,31947201260,27650136813,283707558370032,283707558107889,283707557583602,283706484366067,283706483841780,283704336358133,36780088056,38390700793,40538184442,44833151739,3922040690708816496923211340540,494823455824637,494823455365886,51277372160,51277241090,51276978948,51276454662,50740370184,50740108042,50739583756,68994112270,49666366224,49665841938,47518358292,68993194776,66707534319641598106393,55572732699,57720216349,62015183647,53959957281,57720412963,62015380261,55570570023,62015642409,57718053675,62013020973,548886267969671604402854702,56109603631,58257087280,62552054577,53960022834,56109800243,59867896628,64162863925,58257546038,59868158775,66310609720,62553037625,64163650362,66311134011,565217435884348,565217435622205,565216899013438,565216898751295,565216898227008,565215825009473,565215824485186,565213677001539,64159718212,830834056005,841571539782,852309023559,873783991112,895258958665,905996442442,292593699135540229459909452,669898575014651862237827590323991937301816578752711985155283802,18986623377877824748910155231599458,163913958352547542052625351369795398394848295644377397376326510,163913958352555580668442594513065824050920081584020978829368186,516809661029248,4125618353115175809,2396934838644402884563603561348,2396910656585731177117772880791,4377819932247923616,34093438450590724332451,33798290545411639942052,31508808072880626633,278086588291208809384451019,2691900572277725,74488414613351526331251536218439292997609888770,5782702107976502726319835008732344793340946,2053830567287495699,31832618688894485113193539738659,260772812281298146522616152467872848,1196427446837293342471458071565769638384318839696257605563553324165]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 6790 (Replay.Compact.unpack 512 6790 41203780079835839987803851135498671987339957118251538881796058269227790491010696888411324892542142786405416754066766621324016475961161720677229635123816844269749912476956115978426589841497520302295587829462154364265300838616097662960379613269748856072869487133068549615043744568233687109463689658085630828240689572901226361567723002827059608428594867704867474789663365558265063672690045496234642801718031558123778162440537974481858856071476362686781409243538374397158962910948112696639112004651766530271403438572083109777665760464403027870962230112846347160955931926674220015379829350185492450330204031647704109744723316135876774214051720171257721778193067318959786680523987782105126391417610229049045862880994671042748353048653729437457678905149395405181981538277947795059185816296517670512794249100133858104367781983516525095048851251938067955279050686791549073556280319360420435276791679822731238708889620111171976944910996943042701489458299527171894246152755103284815478198446149953056504651379671177978786102271117984523546428028497056318179100278743912168990400280286978044110324609555082674395159741610248427555109364385411385590284805904431690201301868934808868572211256197078826881522553728471053572342539221028662211328411580474762523067238357258853714892322851064982669243793118510588884934141430639413639176621119118626234339204743852373465155125237032947753240967572635502820228875978822903355575748494169231790643556358281153876725976084766104468917797462345756898104574850896694617736524301639198263073529677828310638992593340571475341144356542908637563354886583434097757468160204377760075379041667527109735215664167102871743436080934006103609471046579748722622935423082161713489879978777499692755740978252721815754978855645786379129158090759189966307262587337763674070454164514049228948869704240978946470709087980401649176023546196787008192210717945487859183437989669890671938951886570637968337975254988458764478384187518178409896624079677364440338880087348706549756642550960587904013717957181698327534518834389869901212877054961861088239461813375442810596873216068987838385131342141455992745375973044919059980663312359382450570203909804854389712979320397749736777485987116295521577510865332657436280213487933733353939929377380373838825201615126804817494480132316823123101539507912427780444048173491547877705493069333654022516354977277071015769720603544541594113882792260359862588540682486506345119551584048456325868600480759107737087269291461648472983885995902156654667261082335272789027983659132760107374292961833330135510021661277266575943633191597506032959803200642093433684794171696574936805287481159017005914577014519233439486027333849908935477273463499323128802995370403129767310995258772021117595206902184081685543983617031792465844544743612540805359795671866453013110270360410981789454903535820456831757146238082330103795921198399027021568884946728416136231633503443082849879036184529355641204512990658086928205496311305545736098009745722997927584036992520214796979641616446770654148614556372582235632333011022170201213402470774987742686562281292173234530005150029321700393663770610651488132586658820129047247978624870925472897013195550724564324827439878962616562152483940981835595567152769643190053)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1089021224049811007399525309478796947266704,306104244692480648158357,306104244727665020247191,1479863787887504723206642859,137833188112585647984909488,19313881125174612673878261144793,33944927749278554856666,18986613474357510465854777470491869,18376214837878496481,135337151940141082394496374845644071,447997577872663363810573527280291249016360038210925,38942157850048667609111024690542339214184588303695450643850,140937764235,468742938085,158204547998419275958143895143095852,2396934838349074831001109536302,4633792182396739853939122894242355185212982359322959438,4633747606596801571776152890692118142300692761249226363,28004569354295283160567320564279583655426426776780921904773]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 7302 (Replay.Compact.unpack 512 7302 21980957310776154498372107298453512352604786227359180683198548162479180110722624396989872845764132444638735560477980587104136868423239306933746951941515882489818054707705032629460240545957018648962509939633664305830390938074372466000639144610337419938423886320196864183969050301617124157316487746168483214063808910190891008143585422127990453199180564524387168067659968040164757114782558142355134991602645879549708302133602697201525275233749249402554864610546939890544608880371970110929066344245885207718774130805072873664433000366670092547005382492718517893003434870273416173533382104818298403167696565081237494933972680697328582021109873583185242956480760744161322706381032986837161686439408154353128094782221849523575038561366776294911140543118525233316844508044877685769332436008523881807917341605820687899765998514315288197192688132998709140329501342043911065104527895492403402236340408075206517958884156142690819302056580266876836820295132568874436289962068366769891995332920051134016562880562790324408905923758172306872847343632789685328182260892832470174819843324898856987491386286133214970894621620248316011782460680396437231194492705824201404364681949450957166224114439169060601247613282990745923043741732577202751572418952976573703535206368236860529344221791160271616878444632191940727607353966300796696616557400721244236328487988055803626031804068829380230277116919817485204905087471743180987529447515344589803613188002865235547772640928080481843412753414114916444249623110926076885868107935654047674566853779015482315432547684682676109942053791064991819148242911471553065748696697945735199210834927286177677626180400652087185874089589404358217546847421742607882530759595215847995496999712387231420684937624749387352216502572893986009764513837324950046566477920058168081618376573015219566449749360387123992487655989511364265486901747479164958193186640243576415396938635605398342618266730106164775706796718803619265596070279631340630955896049122435110901931488111858506683613615651573242907761831305799762319535612835988194928128384623393999791969900051182240308762967604778996776782147322420315530046655480963603470663864188186275652816532630552284912770116560041186587316495273013612952280740799867426815843488752753620188573062561693283065350560589923282688220703454744640936153614451927481707721500025425193088362126226625682922623205289657024929781955805210129491022594749940818194147390243938689129745618255429503396580585117323772409701636194198918608490693178358918708918815242871008306050030940884453083164669306448132454449395203740302341771782774105427150305796740970618090001166242696285104766594356760185846680256839345955696586162396760705680714549427952543530740767999145363510380)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [19312078601577450145042103705282,99312383716865123628126805107580638,18374989946491674342,29330310692887633645,16539750584425807229884001591093,2019012522206541377471422301,1927729758125334367,15351328144202958824987288575967,1922414744912123884733603817,4143678933260640245,2547543797637430160809277418635489300215235957520109448468493639703,1056750618041088317634096157601069965370,69137869447435005602379894366839712558340022374,4161647150134141059,8439481903045905950285550390980386459132037]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 7814 (Replay.Compact.unpack 512 7814 7046519876506262454149750140795757436139437717707053669019595410298417379330052562700478812752412394008957726986725677923426215156299910786193219114133974827660199526802797414987910801918320803374639057044262279763588433991258094689742157005876123248921938629417538206804152065592707767141034654809993073556483465711953312974639670039719879688387370744750625114885806100823156609942791508770295331161272871310284798255755014644914493938282945256102598825799843277906399541653753631364848000654011430769276028766491366295327898770104016752920346675338901464512817968633140254336467112046585325663204053310768660932125668033476467017261865204564193565007811766919244766542477601819892260485412877787108995831667630326727691614201970337516253358908870895959382559768170080493969991470022909873388012777784711730208878648981902680249908412395296437792550740179143221629100867022855000416851628236369783915296047394057237364895106777432129183348770734783002077378888731540537091231189366635709035053262797592731723910468362580123442388414062073422529650326560323536359455823189756702098149724905805847962570945750755866821119467550879473499664083298121772016122996553316865400417673376867943633491508903334738872362217506562184284681448134048590342584162186415216290660207876764539622658021451877312198409033167158591273543566982205438738331052421853546933168344355750071782786116736347407856406376443367422343568325159552002627043216652579214594659756912133036888165960437820595551826915716787953085948375624195362353457380898598455282355862269071953504603505093110414371196091474685710675283975724037231810729861625427420185810833342886413835459863066890905202278424009433356045995788525968455970716096290490899137744240659078522871322386525841022315639033408018886141453446657373057560515733795345082583195563958463291149678696597513391158544271184018694893636475154595800242484141485782674060652894196370738946431934058699102412464758797233114608515598309289141097056241739519106658358335512992605565380013111947596702242620169640604843110168764816724167522476623829357376080816671471529166834866517206660740427946706261654355011193802253700768185683637884659419544714260690294728500894598045792199051346549110347669664155631601375253385061826366394101469582144251885530140775359681905695098897859851180360752953262906493138647638897686603537752139127426714316404431467033468542172356331128774868189381168852028092113355423796239078608054624167688114304303072388598453747034348825882966880134547156562576107560592628698509402237998746664961637310932529507399969460255846703174859442711105878634794407782697063106403662264139668831313514967612402819540648248804648227466154602851614211031282905044749400)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28646299961660743986,2918653652979884342,1030234537235423991999324098108078596424,2019012522206655726680711536,306071566325079785775561,3711414747389338065,306102803322896050299376,4561287235772917,556797829638,871665771250778197597528616,15644460441896977867336,246461489529342975451781]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 8326 (Replay.Compact.unpack 512 8326 1478975861313718862396630759113645234846085825486492867324191982724151756674681634072622675335109651248109857739159689299654714610442014030195563808220611943215728267649797199031796811844539734340655016314395282094559125084268807484788928665319480039625111528810874807832760062469037971100366911292098039045897479656263871781270813190458794174024152222424863649548744661749490294839597930714423956117432088127506849356144851481788707427129511271556607532814912369812760073187731929122540181811461663124759916205286627146927384464039883772574230284088660844839027128849464445092641735725834433550941219321401399975599471068286016177912205740744750708493336677300476176344739616737821350168952813986281798557954260286849077115959575135607633897284401838368617394451801076696798048679287425458895996337045813352982743280225755979721848244108210079006293181719355524490195123467368402884821325412355923208168991265158263657495845753022529567289306916614233440613767326263256261134199244732705742884921843138563178528104046727826162458080104813826041769007403634833442842504203627747441088716364429976401894233200414652010919050336257678837984207052441689819588085795784849049650833927712632352508796129273621581709181485704979748593388173670762127655763963987141040540821732179004399965248310260660102027699799275720475380533580796594733770744692783301742097704656143928308911554117432140033043889120175687089486925325700547717911621984863229938095621617571212006120024167225876203726761189342800443839921350011467978346443646586823916074125794436985230860765491382049056465420177269273572232003389400184659215695475039321434821530070379373386135144623803615629471149914941740387587643581762867197715540328781527211978934852544444587216421979614514850706961561697726909379682402569435002606150650530744310532564757595941075723960618834478184972036445474595073752497263454117936470905955240705344600027221622861690416855668955223803687747118352635473740391459534367850334822744444616393286996176230018918849436066737071568530633170622759701644134811961052839711122667114316985037545274366300120901463112477795605648555837917935007398093112276234637089299203719575292108738440005636010952131315910750007471973344760552529169368053471386856715130883415747650760589122942624774437293488382095270182300514152129267694477353585373223079043747512937213328312189925278255340272051381617327026550251978994922758770569760741815822012533803842295763904261048079673625242244631786448243510779506157114332105612033367620850504091334144326118954344144902238705825125498934011046183751093415066529678611588519154597704555629910027690851862767835180533457142933382750685616502529159957995495027485592100981510872664590016097852211874629117495874616)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [228463610223294186431164,356280963670782,2016710674088485287125754728,198342328948541150634903,152878907896049379574786436560822018976,198342022686174303396807,37361968063392687190,37366064843717780570,13044012225320264796,3404481794581602,306102767511787836449923,2019015041322144287294661765]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 8838 (Replay.Compact.unpack 512 8838 7837826862644025878450649195543792185307558806795121225685112115681911200786395976380604543912276966393193901569660511250318806651500686442117716014000403392423252316962551128663737008790284784911877367691645185923026291500417385807358101798477337408899000942855227837032401380799299614571851927196379856540473363650418093570987377598016577739368330361903322750155385101152337328685336519334909668559367595717507728020228446553935113131052086611684297395837608918794324819262058459260881581804309496211079746006886175324814145727630323066869385714709822204111984273502888636128456009597440277374776976436337725425269006237076223596588347509051984643689715164079471988627000296940019257035993698983030280564221969348041720598501061124611937362858500920179565702533032644906210343921340059561236399978282169827754137137503655508727744414060561283005000641297357958233735933635224780259545285446149920212305936522101240409856007120043781660241631356601117059100045567032859305037280806833442298106948202152347371220091969488558167861424319736336182470733246871944083512927772735533598700527293518775190812952487379505521144902605438549098557259921144978166911199530340942540710937649494548717398214184617315067694541299728650449486281301729731835995855506085552679067104158171781421927323319691332643958525089159856050573071049089838637463290050699776393276546891823322463440904423483834083817855862654819199619403218430987768676464872760998523241737828003026422856862904582300162651871646101119373726256051208019461206484737150611849733313049420780410199017160508686810950780957966838396024572103896474403934154842876207492709379636692665732150672666069038810940888028349428768344137262297394765689433710060873776862054844277194754782466462354279303811416369845063862403394472320334541387574061303945813259036814786794887066474574167744048583419798707925193484002501940284012612723095570956875258431340284702850915920309606443108087995480016590506259001638389508363014091511429485588291540327315435894954326077634103256383666391775902945186246759805606865935189725012298392168529411179530978616426334712852459354583961847414640581947534292837855202429421457144013055632431764245946557215980300010225210009336771273811065513971120179117009620684957364908163025347128071040920372220434281116721574584329565308547931803050524148507769660755043078189181295087930006498416486022354782083182359223969992530825404216170515729744180990163112912030062471387434606841116677396569259620824192903656564490188985173348036943514173625942758759271839084783783040761735082821180388360600016312843031362731625446219041455944249555118155588628469332038219567076878539942728653361435871492259781656488836212009673978771292685623520446785222)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4917017610200355,5092939470644517,5180900400866598,5983569052207637344229174707876786723662664342041813853489,333657079774879238238429255102415709490,163913835755906929055656185677836737571372736892836038897968445,503631628051904,317706343825467498514379961976730101185,22770522974014580165,247851488301775809188898415,5689282017875734559055357833228930848236519918741513053818,336315535766453906720749188441807070843,6302373034465488683097747259076269705431874471426842699397]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 9350 (Replay.Compact.unpack 512 9350 17674216622756453526352443978640154092721758899969925838843370487250069028550315138509460421571473021550757772252246031541995445712082782902602095519357442087404869682676411726550303713891998309585081736421949285030440031805661131027575035489880252773404835058676001007296015368265481531784961615717786124631203479039588043466821189717608493267030639752625429908920410704529085757929078976673752155775965374360308462244436880439527784883074031283963554972246668690476383457323103778862382411151275248229761657437222812250366751955037931749738109989461140404391345498708157847114261174224152313219652636638089459300901422176453551164618949886420472577243218852174200557188094375780514267209545770714572974418618268273548528918437077953966056467050371638716083515493343862796864879477955143976545457028080219332503501761680474958691747047442414733313786664873119649102025349612399534556724948972021476878903163649355144441579214008646962256659727078536984197765342795225806506808601702648025206208440907282565158168147848927746170580959033092128362149325259591708643742811880155828784060441442158109721626980668303061735916538087715321418336489302422607698707638655085499897536479451480913116748763573226935697931995371108576414353209017633840227591697104802326877611868410314692571014521035211810641771275162597114144088048489419572664426371185956879654929107472459742546269436867809192418158533233214544764225088084189379758566196475951113793056771349171578803155443580240061387539741708549546719459038299588211990093828891988624550219823671495912392339212776144905687254756154766568308200469054046780235483093379396521858648082709371806312407824032519286203993537253093878838735814402670751373171518774208293785173646766921400148699036493760426056568043437210322953165109289605751732417964260554272858300918182219651679114553400023670356577983755084830180574510576953790976039730356646824735343512669133144706193614913786084566968164070008319552136076174600825616682549175995777713534980711145909948881170192870859350297174530368898920784389887128684037205987364982486137689358130335448438139173065003026169380687661357484561333420372794246126803278445079423863385101964219434227752816421636499731390440636890383576737466515357266374207553851922464107816278470386579456155230363020217810726316430416175484621143384335025162108288640063345457312982839143364993691811872998381854668046048037887357119584309231741337269669991235424705172550329615480214377962105536459013303122002901271560963844411666220605600710303478937166201665185288118907270344647237183334008124120959125286018632892064168774939460151552778465901118613363764656344956682374027968409964599233974515657242734864776376406740994580)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3693274952473159403,1909717558639109870,401549718290189105896319159018042654294505134808374564034999232247,4153735803989035710572762072252871747380521894541092383203671680944,2648400256504604705,2317601480839633970805071849571,333657079774886492531432889603076073572,23820840306575494891693372925987808863422990376167510049539612299451591953786742917]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 9862 (Replay.Compact.unpack 512 9862 20408234436789866638643553162049622228651431804041655673549981329540605256613767610454838671394556562648568970553800463382820753547000223982777792083729603440815143056923598273791117701405781879088347720399031286239997924415637536652627959509781161822540463118231282273452148189720128607326380538757432536029358703297782040536030538022920282415405943547911018989071039846684209319511432628562401240478896300321668661263892469577037248271058877367741033924321936071066253321593628239564127843096869801340856476682486109694826249212289491034674580036297441859897343369080990654909141139235489858002524015352547006073220392847250666832489939308549529060440088547186960974249135374984230320905250763178311010669737421749799438267650831318519650618046552154921964218420956812927558723834373574034684560954119151057562844616268896172651183246475311364241479368995774399480316350399368393355874858596928302445945793591776350365064863611270937307630076157416044244477623837310972374001482157502541359204368702260246038220401397483579590744952829409008935443667068221764211615169775633683477209015755553001639171565478964464219276524699275322510739892131336516755371285108506185881121052495580892215346085019955092067546696938167373671456192742076062909814984021767361414013244680193830991828769965014080839779691185270653171244323607792398312869035132814036429291478597131005039656210604011220851138741391668314562889189812565511018271788957540517442119988290839803233495357018010771362778798523429421290811407834505650139114230924786018997912028484635546641552876568671041560905679647437309324726067244475279365576485806383474541468131874657675376408505104051046714476513755920211453861707779114307163366764090018918398296282024650296500447295063677731973312845200287931482636898077539438714652260795261361746360018910550796153459871286352455477965883318016804363342669518959254192665449733196558818162451870467572339568107595743432190931123445477770650187365727349897817247796143217745840056623779222158748766996383644721636371863592609620879481770977940213535395609487151621291174017733573696502884045325866699499244799978041234301551944146814811770531384126959898876971790835064139425461065474238766401435985792069234948512083659387741330610477152273664601785495193678423731603058765219483262109185909835668060954310924095911703613486945946669989724741982820383275579613806453406811625237972516002768597015044560535998468186200887137625969661827907295012395700671359394714080018567396016837674164050907503985588267710458723191990909698012956503170497183754584004124379288829996667735900314441578516905477362061060745948636336539637110186485998990792856073)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [336315535766453905687587385334787025217,323258029353376,317706343825462662811101503460031277473,2396931209505364451671614499234,292594584507178326966839721,43955583164514216383,396092380311570918582745,438050022188611879971308,55719075614513408498,328340167791741992155803466937620965931,11463949768880360006991431362546651042934860348,63610974782915039124828868490308159,963549595345206206529710685,963548414230943631971363451,49017005356826503768604429125711757703253677572665707013089925]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 10374 (Replay.Compact.unpack 512 10374 7241435575868233857211455502580393105198595486194179117163225179875023088369977704736505646302998462452874603033204409519528226004040037903891616751080434902784361180707714181607218810995040023915550167911132811194708437154289590056378751693286637979724755038283489300056964916523475721980341398138564688688536627665497145667567656124235920607914030128590782778677901598214786302164268457907143128905614848607215803774515136874685879916018887668736926956335700082704821206836189105931173575384895245655258933925142780071243792905771958695658525322422944310513969287362285493450251458356235821212815513391004649039082736629258218722660765585477814555478105325076631170891271876620764352279143265906350988247641069986066203533642615503047789524539582278125403059867245782050810839477168864456262494067337643002543828834401221366537024467419900145080080624319286511415335036815650357500511995504801421275756043333537369920714827984013236159510333702830004321296015260277985175252110781874957892488878806884474193503483561492335115804417573366182944932483641243457834746425038368196044478495112211459149852933865457068031242227367357880761456125954085687492303475715074293726446294171204718334332130664449231518553602106995507270611161832495256360363121253205565958112615164876588078796740325719647956336636897016510226452795735332387762737143478094262559655710116265910761633741049738273809853033801891078477842724284760513758525308025242886260713538107435357803406138542540641265012670535485544744203764062165956692977372633645762739999196940128058883576964632869208561816865468600753118847041754110274791833397851837155849700100438303778276227373568894875785298437093710765232342001255329435281507597082213901417389218309138010959664762397828575870496866664397801484118468182809644331952128580425462443195826979182663372504725112029581831640014618980735364014008938628009782455333863913014561279032687445424465449240735632996503617312146663032545854433400434490696523727297058942245798876981793706756010874583886595163704857138420710204572730464991726424870007911181871992587019308541702367930032333227113797694766673745420267450653707137863032654486567131794223753787355900450772220529054733874979712242143860190109813245457428079613133021752881808468737161289042964749449692076934586977566398336028083286833015636383290741272144450450546533658815223391513916238203735857901345380715950274372013167673640750951604673992709381060668906039488248593463462041719704902078884924883929851279826927085573762110190555074460088943309261578968078046453836487339526861683185699781731600946382007811773853103165721279506769872211885647834702946192335633709859754847580296163133288790854755315098186275840007403082096)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [5983521161721985285202350279236684691696665299461943339654,117620656034024698063597,19635690198174948394316244378200858,6302373034465711750447404835925731867089885714945915366181,292594584795426348998208295,5983557083970729241465177213343523871665485143745239460804,455241305238578,117620655818520419019842,33945828603309009841222,18986613462267366645699375832149074,233119819148371,16825340319378819951701,64662639518280181031995183470914676,1115256444276709020137758941916548907606371290197125]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 10886 (Replay.Compact.unpack 512 10886 29853603013822549465798809179699875545515189124573990275226802672710702786332880593434226421156732423106091049036962246078719763875513135089718622248988494561826094867811290735284917327527627691271257792359956402780675614757092514680997426267821977259161658884668797229342885355601178767235652606817158848078116436371139441640847880741733947646631264953291945545457359475247061803417532660713976355435218938073918173323174917028875883470707123564696405992618805792633120659568372254289658273825269441321849509051974508258077963214209491175755941721951572803166096581074107803246798318998428783350941139165742330302454910802172783335523401635227401608500525989053125998559839509625121015911929731689736732546613328911271756657832981107920083501754401975058592834537073301679346441665465613245181023674868894219582465278199459145031653923364312874353235860312103527417017054581773851811284880588597102624052532075707567799900695404220526935604975384020513883993559033481616439331749457823386432749454132148764734398633370643348024001962226761820937044549542362764461269100497931694780199749007280323234802545377261432923546570771223857387309353683922938658274997437904099420201091618548205720885833612591236839067589471653890172997819568623619103150694253662942009256021995413979239615476986500269271164930052309399677367246867263476946754565217487124565451991403063171456108899523973281005168546127571465242195277201575603194908875679574068345309070315611600443769776243821728494784823671511312734759608453309088789444333641770990318004077721127561233428050251109490631377027972849947329651102478429513451117315823539960653082194321540783390515089471499137137223967212598174798540308413408456356263020971237929911976949319461579106304969119360176628410399165125684249617302816374107621333367085318354854033580991604361781685413075286035361592119388714559745628841529313461733544836521752589018440878611758198224273305374227802408983728477076441522471160370302429082410772141872467967772036279967627846533467585646122319650750456775556756251171418347944910401981526722234507329305477644834561426412179500311511781898870701631105480495468088112945645152873342509176181494311165759112467424835364459947581410679287289622368845251808772170701291392618687833454372810001509748486321083830149748388318321217679073297399610719345817359226188898634792995511091512419979161292453242135563612573142794540406427560977591703485723489790328500369211320722502939018616422077365871768515404337911434509258771574247573072546501728024704082095108991949626914650627122217413951377550444923116305109762276605596193405895019234069583775792928424353411356295867969838188117068313354697894140673938007586025041918081893270816108)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [221167049986071138707728074593709226,16825340345767099018492,14357990185109728625,766329989802773098120981398961240242633294507210649032,1317728861757163478444705686461696740339275,336315535766453905687713505915562700364,129389698395171052845672395835286007405174888544493777121307960046385665601613886520215203274103793457345790118303760593805873495738068613]
def s21 := Replay.carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 11398 (Replay.Compact.unpack 512 11398 649256121380159085911441876884728902016493786947387250474023748762732336464849789384291308285167652389475905101287853356129970263381486533147650116442690447857886483890298297003809070174323129385801563360880044326154634835757773784136489168965382087717582272864277843229561832051732339047364819133308009570795987605549072020984230532518845527618784099366311130627235140709126237117657000883881486019419557601471916806969615944918280417575895832291657419544881473483599902764171719611069322516577203610758595651442240166761361454635537448270736937926863129251829325826252998333031072750208316596840281341563180290623015767692213549956870162659636020974874949785651104625558150499564923210239389580938766653070912920835460023315520198189217754433452040607780084724110929143083583674076916924276395892582611119985746029209046416387982996864613369317257121323070611597595655291973685808293929581670913703814445272165627423707529249342819314754717292345273438933852712752326645479509518704260105692027004907490275222653501306375670159273745030623322798291558968338361180299662202117655814056867145229622408769069457565489407931664661333352395821127659000004244378898773999406047360674837258943381612243404413649595429160012156760781790259377622532942330317743891606218917218158034716173590632292048417109107379423256415474311413045237435965834408288012293929996401855757435914909094068351216277122155347930085906797901433858316362825948339329305316142832221623110382543422522469029176134138077288840579341875273108800823932445703376915591506668208600952853072051829283563596624562676697250376788491467098377480421698914148953418018857388350278968674613651640792428484079839891466417454085808556301887009333270273246984806737443864546434220280007071884672577963868374703200642101394556332719015436560688301280994052300638348154215631560781604254822512048358896326575160922005084768915036011897775440392571614643539403812282714542959575976585839278000703173490640512372018284165216965754094515563971853453934905653688754933984845340154061170564220171174118439515104889303946811668183517692636258428742870052468991979241306084937406219533331536461147796769123554197408519908691566433553065562125696389368962936344146016024239954192746693064661090310012493548021877393827227817446577247739265727055267914745313835601658747783264270461959252907427132098144717491972015681050844599728897140650183572019186198965395345220214223806277528639423428596915179067812342179540080724495404573067399507332002532462535834130530186702442570718829671310588401650675306137306986273980708421620803488093612323581412450832280052627833920306279658498694349051074963133546828531274561310026580174573301)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [317706343825452991404544586426633629540,6302373034465622547465281647696660055408893935275433996142,2396934835100357935466597756975,354614611211147109258448345448995067268681007818748694283772675406388160820966282284331378126664491525402932719749]
def s22 := Replay.carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 11910 (Replay.Compact.unpack 512 11910 665214862104619926842632989976413469988289892520069509568440276580357202051759129935401849138577569332501399926858287304570190514071504716727649922074462560580380661728716759977909455080796994266616135790979515647852633075750530728021874660193107881728738835763219473366894324670400703869029148493870963439139319276355508006767229681355487730073406882863197838251799653691996315183896177564206957270148620140243076826040685409824741732402797183490504349917095313207127365719773660772578128894769049285206294922273541673453743860995058336404081385520021882903898809627075985808534523322944366020717995060856667430789517144536017188677949884641028177685845448349397762324029414612391721646636530764012482637437838016702429284569865849737374606190821804913493031214049253016848478562179583736502266105336004976504623950876377064909705353822340661199024370389327930508297089927752642068869177328226455690967641872968480249837734247099504920999228986451334476236343549511488243626017648420738697263107020940191956849282388194372825014419346515731376023267909434948848378369887940011992798988269156566931879992985038289885406505365185373857987896620746830482491711943622459024949035673592228113903689594237008029006157146120380553979251430104381892971201702921181505807741205684127894959243954378756502565555698696200987036997255028075612884397483333223415384629422071249240941909610223409949308714403326585012788114767063341763832656382222619466028982302401954566829629810214029342999742658847024845863438446183036958732349750725767506194356121139282640294399470303153981180876001390671469613587696713484610912758043460785749883860832245488804245768201680930277074050370252802107355219767325644461047785384029652908511822245400410982365361295461262774426494347998504362642893422396820550971939080701230097643324260823186125044583525299531313454446506261142592720727237750028839449343367995790373727701680731073281182333901576041286124671020399064049953891876659031746726862521439851729139266859564760293871881224648556230803460176364283291569725710105070390780287099463939715386604045136898825397332886438044814922293537119687189058575815649347922681491499212360432492911523663792496654117957516028082355127244371953479470199474499346293337990489532259787882073346346641271736360622615199068373278334827253427628024714142037983909220395480606870815938824194191544015845952585273031322566812646979815201444513795022271218484103763039530425290733233223879162875640586606079691691763208216519192496305638256440495624548708148782072941443820656838295649970399791121679612134953055677451834503336698608411811172165921051617065105885667484517965014131937689)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1855680960180433054,333657079774879238238627424481136291999,4215567164922573072,19635690198173472546473005958738199,1837668760694206745,49016907277111888039490718553540562388733130711068209850888483,35864686297144942047800,201727267901531208092402094029250511611885804185658465528242946791587836461038749484562261654989258157684561237858093153563269]
def s23 := Replay.carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 12422 (Replay.Compact.unpack 512 12422 628873197324817473024628937287793033904691396593280740242003968370281043215063388601886579179051787830687821034075750622151647582715622301910323641258788243208466362807618254380122685193182772091399252323659557305296250987809846494360050602284628115782735743977041997119707080232196410779912488756421146706360900034374128340404962494426756862851908875437399364309738420535633557785610125271492296759762804189531078263356792833173627122108714650724281788762125791433922057915154820829981386096056121775509542050963864991412127687697466523471759087686485206670959844032117855572495866795729662835387897554304323628873666208496708695734295197606725540169739110601087584761416325718268961146493681773603532467799184516370898674045206589564337916849621147201693831191580834110223475956418850908574722455908585131523934245141967846683772058826648847702143720411320392116521959967701853395451106775424864663569005683410996546006038479496776423463270270054143731681868643398955497622900310914473558830297222376228533258238269351921152210646802598285671728168791268190435982818887997021542112356097680700535235494815795691854758891656362849339268738533496690645191329182667069173734105780305889976294180078368659959511031886596410229692835058446642848670179164326907919201566157069856066112781522672029960619885672928441636295328206553329661719931875383745440000611912529315489537708419722638197005482808967200736196705036115147194028217408240439575518964019281082914089993746595048230762493795238443241313471146903768108399420328108551571183667009094619909747634043461886410515848870125238409263845186668152370507997441083976130018187547765160933975320966657196892305233173281571797875812267062866978168142095385621658287391040979048235485180401296219522566367745811848747091580642473427625085798471950161927677278212457372846031233956993900159370509868497421768760010349756504100021928347890956608916055625088594482108875110775978464212020556690844673786690724900197417076342378296852475365084532894292722510890940135323670433515717277255412909548113504978896646984775570526813550092187884049934740111444681389595480679250663433170049229166790810086137489917374154973782998737624102684341976837715134361630937552324603568336518885626729123045531535068056221838340184196880104550671229826269976867810169264939494766856542274065066868094485743070347353250185681680052401343884940816472317733314603085601934065690549562064801335118450054755702056301488481577627182043593823325723638711755303691308515043508939442404946916951071398587266271850916294554186183714845819966477350749830107970116922343608705042391326655260456784975791475290434738776696536196656613225684807585937)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4378013410856710822,123325192635419746625598191,4215820052596962096,3729336734840959877,37783147452112316838891,1112560834588400575216259470171909469316017402765979460219567950629454954096299723054036101]
def s24 := Replay.carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 12934 (Replay.Compact.unpack 512 12934 755850703487355051878459819244831396955651959160176718089040003826335330055079245446237930460370546854786845482499031253478815251258706918043506422385542921962907000876499547705267776483925139817428502979075676614366083858250502760191733882259408880431159225667738117926832002060805756781184177949783417475873242364112834553021710228460170777919855932864760141009024916102542704649295163469019627579048561656583126948607118698998998086008952752169966972002096679403785896369654096085975322305193867009281531239221172501868157028169248277891462505624190035889670246015154645887747152745798629575564757207706826439199795346247795179176117307880393591769100871234257384192480555330800321863799248198564340694874832195506373723184315727055540914389813865950546109232170079017032270952716679220089530949247084229575974868441075048895778005598562657682152548290892427885851439355332287628975461467440492107855536321445629158807472876097633952910461110396042841529832539646512919852032196131649990754308817013729003009187805908235693826069710909029741236896158115690568088380659644939950668167753023288307935738569708271033547319306860962716671083115531183548355819937649867266339070115964357202426426552297020230250528843271066893675527133655978974691080294191707458980702999469412068048167950644404053094105354507126900198750494099667496721324842309814113501248343123612534158507273049641629897678450570086836830378082012856541121157410660538535145528596479015178996586314332147667072311604147630399257502544500254630038251117019809396177598771477134662353211427039764861142028520915266827133452965941620171177161092442071816506740809069272119403925922087104581528721514305356654532323581779629887721039130217597456786769389546190803059090801753491529074944834206621964019408580601247485112465848933253371341242586412107213680023340968220281954216802713801145921477105176708294762271623815046448492316325533528165694628945403390127403079697985864255395143452134503411110028653787800945924695927598250052311696666904934939028101500584339884317416874353622409696195006833159621235623929608141492872493285600792763820872713566386541159593073668934151858312579491025366088596194462635238247892745457534636097166205689315773231025183402761282232492849906401382646474898876032670762934111782125514557505830691534003040543548062839177425780487728641634848311527184682563097149499578718172924420534376526998006201358588767790538705726197061729559445739239249744022583467922869482052910683565952224862470873810996738967258523598076813619729737831184846777395344663317748001072784833762098064828825911248126960805233745161599488496888854465407188786663648050464428790025)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [235297099134415,455199424689617,481587703756242,503577936311764,507975982822869,534364261889494,521170122356184,442005285156319,472791610734048,477189657245161,538762308400619,1732831936165361,252889285178960,230899052623441,244093192156754,261685378201171,191316634023509,1763618261743192,1754822168720986,208908820067936,1715239750121061,1781210447787623,7069861377390198,6001136075191927,6981900447168121,5638297238025852,6713619609990787,5732855238014596,5814219098470021]
def s25 := Replay.carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 13446 (Replay.Compact.unpack 512 13446 125894795194660702804169456147173392888060526706962021310907511801481740166912743883978017423930166738968393668838444060180185103514067782952961737427036483697037288884729384344124262460244057908036075207239168150600934595681861592546226384722090781465005831033754980180713314388719279700564867050416312175131986552117595779546559691916623993338501931912032132292984096067314021934502346432134866078609112113470119678114040776702816878773050079319165450095735111498546160961028897627287001170023635965077155279917929538874146971159513789248961942815444849233639078973934079567489432533151163910195312122507921136117053912804630770930906726145891995508960486049303136124253241176248321822610953181140968557403808339797775204387359120430912179498115538872152953682157827495657214071055399678227793347933720538529450399993715543786558291112501614454854609684068399552553194483670160308622811979659910426342086594141483143632214006491478959101135542091529952869460449557156013455019220111527486563234599649031673128114010828613548591444090167607754662547037867659742263041516454961632074471121917982150759079617265275750156549592481204137830763235465445805509862931012300436848350231071848040602113878764101061055912003475475512141956379207908752160538730964804033337058486483059013288239982209307276339349735533073022445141393965473619301721945003756596468514438913141938271422385294023630645799253789971331147045119752255105648038480983531836930773688031754620071220292619297110195596164238044290297505126883002903990969469448912692310925707337055235506560411546103581284836781375170354052324150111075437853336656028850650081878415673825590957717096080987060272904996205223618640415399451329670280747951792594108963523110599118168788920464408549868214277686475212337664383890407858123494494545310138037950541294209060172356172764489692646289166965394526280270103084891376929438185184900744614226676653444718708876767612855487064626746225127852657736824562868105591508864204490214619050838707541002322070066581376144629632021178141193585491281265876865588978163000856969136979625457052325766427302564785027601312570642785033718585524796395313247786967441418310134815165855238755595342390594449923004093312583012398548710142494779674003357434810249984994915768495544464288491123982721611878107896894303988281714379144684907704158059026886010090312578540160702001441784119006688131601934131924498292010514125089261931499849077255975327337721359688165642734440021336520469695295171422998572476376700741032648785257259206802585047774727051797701234377125243419746424930222613365885163444384196815222114830983006951343678231279907823488838216182850513831315492603934557369538441201847924341047240492821115191608840398068488360623255286595691891521172013170481583436565338605825696961529878371034817583434203580615042588653161380773083386220996151169179216206349061005738176384971527127220949941734085592)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1610790646]
def s26 := Replay.carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 113 s25 13958 (Replay.Compact.unpack 113 13958 338193683361517658260972946935280109842285145659151460086609355286392624064002861907651827338104321546146269337672017474499744419946884528928587819781508269597094701365116096585281625942139080999468050346531643599079278114403263873392115615401192902819926920531719680919641630198133329284623632707801998582604047910349332455658874467564273136002051055081312334100068203624168103039895636063052193741644006371390236020588677949399373564025862118841322840594972748131811451293534132600650449565365071438362851324411281548437076078938078671194884791908811552322602569234531725389220621674449127279239895026405895394418511305433180437091855704068892339170789509866489496946468920697804953501281998949598134566868958011117918377949946036003504227344281916858620266)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 96 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 14070
  rw [show get s26 14070 = 96 by decide +kernel] at h
  exact h
end VSplit

open Q7.VReach Q7.Orbit001247
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 96)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl _s _n orient j0 j1
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  have result := VSplit.last (total l z d) (PackedPin.assemble hp orient (by decide) fit)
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
  exact block27 (total l z d) result b2 b3
