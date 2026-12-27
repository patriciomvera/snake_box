import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

namespace VSplit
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
