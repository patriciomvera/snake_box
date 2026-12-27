import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1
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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x0 : List Nat := [1879213191,2952955017,5100438667,9395405965,2953020559,5100504209,9395471507,5100635285,9395602583,9395864729,36239017115,37312890013,39460635807,43756127393,2416084131,3489825957,5637309607,9932276905,156133067293866,156134677906603,156136825390252,156141120357549,3490022575,4026893489,7248118963,11543086261,5637768375,6174639289,7248381115,13690832061,20671923394,22819407044,27114374342,19595953352,22819538122,27114505420,20669695182,27114767568,22817178834,27112146132,391706724463775440137487574,53957919960,55031792858,57179538652,61475030238,3228670945582637653257380627679,178140481815776,195732667860193,230917039949026,160547756868835,21208925413,24430150887,28725118185,20669891819,24430216429,28725183727,21206762737,28725576947,24427988213,28722955511,398961164933269543421543673,55568729339,58790348029,63085839615,21745796353,24967021827,29261989125,20669957383,178142092428552,208928418006281,244112790095114,173741896598795,23356671245,24430413071,30872864017,22817637651,24430478613,30872929559,23354508569,30873060635,24428250397,30870701343,408633752081824888564286753,57716475171,65233585445,23893542183,24967284009,31409734955,22817703213,195736425956654,208930565489967,261707123623216,191334082905393,24967480627,25504351541,33020544311,24428512569,27652162875,28725904701,30873388351,27113129281,28725970243,30873453893,27650000199,30873584969,28723742027,30871225677,427976565483924520178877775,62011966801,28189033811,29262775637,31410259287,27113194841,230925093012826,244119232546139,261711418590556,226518455518557,29262972255,29799843169,33021068643,28724004197,31410718055,31947588969,33021330795,30871749997,323293735519598,37316953456,39464437106,43759404404,39464568182,43759535480,43759797626,3822993396831870252159535809915,437642407937404,437644018550141,437646166033790,437650461001087,37853955457,38390826371,41612051845,45907019143,40001701257,40538572171,41612313997,48054764943,44297192849,44834063763,45907805589,48055289239,6391194,55035856284,57183339934,61478307232,57183471010,61478438308,61478700454,546468121146503971635070376,4496476307207549783285581415849,459649822459306,477242008503723,512426380592556,442057097512365,55572858287,58794083761,63089051059,55033824693,58794149303,63089116601,55570695611,63089509821,58791921087,63086888385,553722561615998074919126467,56109729221,59330954695,63625921993,55033890251,459651433072076,490437758649805,525622130738638,455251237242319,57720604113,58794345939,65236796885,57181570519,58794411481,65236862427,57718441437,65236993503,58792183265,65234634211,563395148764553420061869541,58257475047,59331216873,65773667819,57181636077,477245766600174,490439906133487,543216464266736,472843423548913,59331413491,59868284405,67384477175,58792445433,62016095739,63089837565,65237321215,61477062145,63089903107,65237386757,62013933063,65237517833,63087674891,65235158541,582737962166653051676460559,62552966673,63626708499,65774192149,61477127703,512434433656344,525628573189657,543220759234074,508027796162075,552018464048668,63626905118,64163776032,67385001506,63087937060,65774650918,66311521832,67385263658,2098731,6293036,2295342,6489647,882108939899982128676850989852383313528369,185757468210,578279212597,578816149046,579353085495,110659128,109348409,108037690,106726971,105416252,104105533,102794814,19635690198174948502402635433346628,19635690198174948502420228158162526,19635690198174948430345040321414753,2624559368085010804307642567061520408348259,2396934838644402893361844258417,287800680329158290048639,144638668781246044407429]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a1 := carry a0 x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x1 : List Nat := [17656087497710700166,37330211983593440910,1479881782108676207120287390,16520893759490737630712489707194,57184502513531422400,4971874301383395579727426815682,1129129475248206984700501231313,2507594167127280133691147990,4561287216400109,270386989952405704541935,9141794716706493587585687549339422443100073162920920872,19353593214428036443789411747630,37401737595740784464,144701556561,19635630762543886825346844531951445,70457603398901963038988756714990471007,75774596511692130985813679375454373731,9493217590986012566728673652705125,620745494623682896996644296664006447925102,162630225092760492443530,622611556010169612506367884,887526870127439373103979506397791496832914,1049896477030808308177185179546,8600751939836381660587508760151968,75774109615002473727228507526933907364,9249769240112606656155823672493990,5454189463242690,14625245141351908178121909428005618532911055,247793318693088229998408527254063178,75774596511692130985669546595192211531,1909724177452140628,525629378955355,37365708798715365490,5420929428475436088497427516828976605829592640472800058421680212091,119902761974151354956528180712021705995002218629]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a2 := carry a1 x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x2 : List Nat := [2804966023050441868177311900,753319250103,6263550281156792,6263539543738553,12855041772228688338049006287825389813696721,6083219099715794,50554306654643357908,3885197977667965554912495154884649874383629248404241940377711872235,401547307883122718872407483397830719105054126675277471851145627893,52067608641179126073,52788096620628183355,30228642593993356330122728474945,3289495294643636233864849637046863672530777772296634902054390561016189,23384325982341756847310055311846,50029191412903095470579,2107882560788007421,16825052080226170997253,231140449542098103428061799409453612,71821280644360446267042070815212510482693326690947801713236,46053010896437372841508648876810455366194951564052313119629212609710691,579923358911290822989338213870694505777583858476020981626473093]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a3 := carry a2 x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x3 : List Nat := [599032762988171866931115195097844370393175376401675755390846929543,571888668689988198415364643888097658143206251731788466244192954,64163056315,1999796169731115712,1621485002791488199,2704625178634113722483903243,19635630762543886825351243653974816,15958412925344336452225261712630647237184300,841376828205,127163199452655417637113101357942638891169418046,360418849718445610797892,6175557138352968,61915211670425103417594014057261209603640135790112478530381,390821314518001128377242,31446878606045426825552382856102,1710899956878247,7558009212712304346335481395815950239075027024586935249,46915041911812852691,49112798681635458017,438345207347410914905067,292594141857393599637294065,77834655626380116041858839133065748588336206296268617681933,6712216523869198,257533272475451247096033231863155732,31318328381835648597841855587257366,31074988893511861766152820783189058,34461054217845886937932915927872299786991248191585316936314749769993852612061963569873597983003329699345258873041667001477]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a4 := carry a3 x3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x4 : List Nat := [194809584056541114634698688666176678,11330063552816560420116059260238212561337748722,17287940119696007637226333150839722618293649,139866836370,402334968967615696309692,29614496945721551495446431961320915,1394977756804087913753209777484768580378983037629861392,29289938773146164285969572338863708,207404332834666472806500580480572720145223644822268018215394450362141120543456718130821]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a5 := carry a4 x4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x5 : List Nat := [47671651013971611287,49148831691748904612,16400753592940747984292737927243097830493893,5726933845511878,49112798496683429583,830101163728,468452527469953220677384,1317728863055455667255627614407665375121249,23780466794913060520877118099344,1071402385209903973345601772604331958129455504986168,5185897326874690,3543479493238532533258621010,1813248490573972124852946401691248529529,1342783146578918072826275573645442150736883605930006343823256490117]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a6 := carry a5 x5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x6 : List Nat := [474650669507517181792485,247161311002117096700188746720931474734416387899714422813679489838324158831,2704625178634096130297860560,2396934838349074835400766656992,35864578228400033239532,3494173864941847968695947833,181494914321872635329416851907318397,582736781502970339764802174,357581317479616726731150024046981386885]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a7 := carry a6 x6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x7 : List Nat := [18986613474356920134015621745873546,22156289463370929830585350394704,3985087758105525422934135756,2109064499179728106839551658023919752156,2738753344553816191041522139134494486303717,92816594912827236355456608752332151208353216271337,645570745919725226244932374585516031946788138161646886378197221846424255289858011622923495820696392796,513506053576049350275072015892819442158402714798167746489183495822573667857971987235197858860119419939460682388613]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a8 := carry a7 x7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x8 : List Nat := [330154440751201564923320,75774596511692130395373727440393409981,160855087206757102136158405613622465992,2396934838644402893361844458954,4378000272021493195,402329128458789315253730,3590899736535325218234078695,29416650639915974859046326769133,54950356422566942197,1732892874118646,5289125547939551275564507112057718830215359471016394737054925461031,432147844362213740647981,237570944619421346189630359269217857,47635437682899981893,130608671437497098146340771073146685433487562329,229271984471235955461225601520091724679550801962345164542097620043015689830,7651835659470075316221308058388604558045377940430928086279096303013967025695118842598876604461505742673541]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a9 := carry a8 x8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x9 : List Nat := [229271984471235955657385030751282354028738677287972634849608352732943521462,27000194327766412643341055694579,2901770134327650075881510852,254288898317888127763887009832376280,2098924766897035246801719558989174182471471135538633159312868902500071156783083,31833212569896047087829194545252,233689102133181916481403140533207998769625751691819906138657988003363854450,934063303324736025707210538839670969800307997411897737441584509996278138398019564312439889227115698309]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a10 := carry a9 x9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x10 : List Nat := [3885890206286138560519248102,217939198166999842576756610469075288,127039434672418356163367477568984710743136803251,19635690198174948502415830111623607,9683434883765240646741815714343379398286546569664505624499383193441930921016059010422856911323323744402504024977470960703481141148703016110692997]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a11 := carry a10 x10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x11 : List Nat := [52788364717027629753,432542984271551211576007,57160220865990433482,2002500637725077329954017227966458043101,125286838916004988851720152656595617450397145853,40302055755759131460,11846294056337024254438206806825798,226523823086415,52800560504834857832,54277741182612380545,15953924120536371203735111051493345845451687,1342783146578888136888238124757644946664480219424041959088944356275,181504323283931411860346092034300950,4143777905682521117,138792639518,5621689611759347651499564343821458249186107741553244768963624541317]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a12 := carry a11 x11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x12 : List Nat := [2278085338660568443930601004323,2704625178633966391415643467,33946134713978690149726,138254916959,400169205201077844360437089,70457197631860391498530334487257161058,15201630493339918933353,2704625178634126931659038178,2396934838644402893359696715236,181504323283951778489187251778723405,35864614112042993000016,34684022491325581696605,4206641585683800114995890284436596366478725238471194779378382535230706819809318313606097846959606488062371677136264837]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a13 := carry a12 x12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x13 : List Nat := [1829496254745508048805706462891994427465428,145775370035,155538337482896685709545798202418208567,40302055755762343851,1049896478506529819664165576622,70457359990165170004586413944800944055,2704625178634148922156851248,7651836457892371657420792479326884109743133010184697770314144504682422366165517426049224641584664315830405]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a14 := carry a13 x13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x14 : List Nat := [330154440751238882107805,15644676630091581858211,177727740159980580263567783,323277625106859,330154440751216868368928,2648351898930913835,41701763274584853882398880139977263,2648193548318548528,11927185971588203093523439426871866,237955626397624715759293470558462529,2396927583318345559734722241091,62683933998574981985612399403263197824733428218849538848809664680664022454194575277064028646052771744419553925]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a15 := carry a14 x14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x15 : List Nat := [75774596511692130100189793464021558055,2704625178633968589635724083,2416157492,4026770229,6174253878,10469221175,72576089891640,72576089498425,72575552889658,72575552627515,72574478885692,125358553998141,134154646627134,134152499143487,138553230074688,16913441602,16913310532,16913048390,16912524104,34630247242,16376439628,16376177486,16375653200,34630181714,15302435668,15301911382,34630050648,13154427738,34629788508,34629264222,3169281252226150223904815194975,68992148321,21208802147,23356285797,27651253095,19596026729,23356482411,27651449709,21206639471,27651711857,23354123123,27649090421,394124871286943072905274230,21745673079,23893156728,28188124025,19596092282,21745869691,25503966076,29798933373,21206901630,23893615487,25504228224,31946679169,23354647426,28189107075,29799719812,31947203461,27650139014,283708095374215,283708095243144,283708094981001,283708094456714,283707558372235,283707558110092,283707557585805,283706484368270,283706483843983,283704336360336,56966464353268075275154,36780090259,38390702996,40538186645,44833153942,3882421773157893877671754212247,3882421770796710636236931605400,3922040690708816496923211342745,3922040690708600324141097558938,3922040688347417082706274952091,354085430535068,494823455826845,354084893533086,494823455761311,494823455630240,494823455368097,389274098115490,389274097197987,389273561113508,415665598407589,415665597883302,420063644459943,51277374377,51277243307,51276981165,51276456879,50740372401,50740110259,50739585973,68994114487,49666368441,49665844155,47518360509,68993721279,68993196993,66707534319641598108610,55572734916,57720218566,62015185864,53959959498,57720415180,62015382478,55570572240,62015644626,57718055892,62013023190,548886267969671604402856919,56109605848,58257089497,62552056794,53960025051,56109802460,59867898845,64162866142,55570834399,58257548256,59868160993,66310611938,57718580195,62553039844,64163652581,66311136230,62014071783,565217436017640,565217435886569,565217435624426,565217435100139,565216899015660,565216898753517,565216898229230,565215825011695,565215824487408,565213677003761,41071453170,42682262515,44293071860,45366944757,46977754102,48588563447,56105673720,59327292409,59864228858,64159720443,830834058236,841571542013,852309025790,863046509567,873783993344,884521477121,895258960898,905996444675,701345639401698001234653446279933111079346584928840099095705127409551457710626489126282885514756957255,4442965864330499048893428819746542923818058,6749052253821125784410808244799002543091597229752976928610070574774781926428404364815585969751572531979397]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a16 := carry a15 x15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x16 : List Nat := [330154440751216868861118,292593699135540229459912086,231303521064734243645613989275957077399,73525949172471708793841449667047050807289703857070071022495128,330154440751216868533878,228644740554610753473007525609244730999,5836389617177446907370819065870531154556144544906595280513,669898575014651862237827590323991937301816578752711985155286660,661863884793356910860117779862286124289205563783798020978779781]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a17 := carry a16 x16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x17 : List Nat := [49419181226607020490457339985486990179241977068014191899846384,40302055755763787604,18986623377877824748910155231602524,15054344804110937761634,223327179534363773127794598273672816483,404837513528743000000167216433119925197398705134936300821646944107,163913958352547542052625351369795398394848295644377397376329582,181504323283935545102156845491791826,163913958352555580668442594513065824050920081584020978829371358,181504323283935545102156825896003648,2317703047581359776890353821766,163021057518496303499344525810206824340176108646082908302755296438113989276631398754437]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a18 := carry a17 x17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x18 : List Nat := [19635690198174947493464359789865192,516809661032718,20514617098539741882639,33797065469543082764563,40302055755761953150,1010281186847856520341917772163,13225180958059395736300859257137543,163913958352549734305081347724172763348055254193523772484757907,2704625178634118133415389707,22156289463370695748963749177984,105467962174078230855594955468737120325523777504169975829899909]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a19 := carry a18 x18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x19 : List Nat := [75774596511680041137285680745117985665,330154440751235123719063,163913958352553388683595540540569178775113763085476573992987555,76438723612892512926597466258518715404,330154440751235121687584,5689288007109444341095516631949182360930860401287066037291,163913958310645559716265391204206157886845675929966959189568556,54856315722275651871373577385011017273301131903739438967941]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a20 := carry a19 x19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x20 : List Nat := [40302055755766017194,9249828675743668333229208907164874,4125618353115180235,2396934838644402884563603565774,2396910656585731177117772885217,12180548946674812706291988153773610812976465,3681345031053169187465519198163161671847497128922423816359550135723,247050883026012854869567208587661972411166247590206538681228839708990385673,247050882993108397544598131046542170463311871048866238143741471447587237469,292593846637285671918841445,73525851092755631875360740637904675331857739466868955912875623,11938467741269630441105262085064544924549991973257002051954689517175554155779082317731721391749]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a21 := carry a20 x20
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x21 : List Nat := [4377819932247928877,620745494623781937035490405544525276786734,2704625178633878429682511944,34093438450590724337737,78832336961265421611986827821343812084871633707746111795291,93726377204845670394199495323068037590103830469561520743044544201373165516681310589311532981825669]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a22 := carry a21 x21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x22 : List Nat := [163913958328603760728189607400986606136387587779002060543111363,31583456143311320002980,40302055755762446771,46606647330295325216224958837159708758747131275779065793229245,163913958310645559359453468027716187622273740755650218840830399,330154440751214452453929,223327179534363775488977839708495426090,6032596936893932783828971305071310097187243363595440108084,163913958352553388059174674981711730812112323123601965429568053,1274785232372907085210030399732782798273634649124675968011992973310456201715689835387433605]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a23 := carry a22 x22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x23 : List Nat := [33798290545411639947934,1129122221693397383298792174251,67798741600676478495590551568850760367,469517841240,278086588291208809384457050,2691900572283758,9092824049481387491607853542289952758510484,5782702107976502726319835008732344793346980,2053830567287501733,3885817711046690077294113717,31832618686681902651686542029794,132937161138892945239199866879735968803,306104244692480648164392,306104244727665020253226,1479863787887504723206648894,137833188112585647984915523,158219314177430427024437104859100267,1624970884484379335558050942,485182011629146998439211290829787378817,74314713044852707459607592462105286054940652677]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a24 := carry a23 x23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x24 : List Nat := [1622926947890354,49156401431163087958133038891411355404173718731,1528185393122146801030411543,287799255925038645785922,2053874550705468747,33944927749278554862924,2511569390908749,102720630760238140156055520163378541,102720630760240510058415373599094154,2357651525110359683995252165,18986613474357510465854777470498247,246176124709227368527382,198362162988252500571714,1296126142275023961725836401583535142516,152878583298225240473625635941993690747,54508798496214388809908953180550531382843291269]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a25 := carry a24 x24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x25 : List Nat := [287772396221563370976940,2243190287840949,32560405716058335556422058439332883823401973433,135336755799399495639218944410334950,1455857384146233735360398112498,1108681948693635751403365536087956207543,323265814017976,447997577872663363810573527280291249016360038217729,38942157850048667609111024690542339214184588303695450650654,140937771039,19312142691913519380459983222906,468742944891,1296116157971030764175632223176384231557]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a26 := carry a25 x25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x26 : List Nat := [2396934838349074831001109543164,565648459765227032951553087676068748194944135641372,4633747606596801571776152890692118142300692761249233225,287772396230361612827026,12123093715437637161636572871087,2243040764934584,29330310692887640511,2019012522512915921616681481,437063694858,246461489527165695474225,235318573972019,15351328144202958833804856441459,171182520376741760760828606376014219568045938317044224504035013782214556293]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a27 := carry a26 x26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x27 : List Nat := [1873941423852900247190813365,1922414744912123884733610687,4143678933260647115,2547543797637430160809277418635489300215235957520109448468493646574,8439681329032593457321764449077113349389119,4161647150134147933,566377426524285945093590047580378839039121217993660,51737088233442817706663431073754797359814661429480856142642145581580482150057319618415573713730545,30084434753252146187,138733434811567508486702219995069560,4050753809517451602848601455749]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a28 := carry a27 x27
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x28 : List Nat := [18580846423113973118676360612756615,2019134735056695782583450934,40952800874262589768236592944533735414725316923768797543792,2260717405917213467017231751,16520600000405035028808219213204,16520895050765056698922519641512,122352398865658877322083806698782191,28646299961660751344,16540702091393622783320905629181,2019012532438849473497677434,14519841139595613423150670757509]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a29 := carry a28 x28
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x29 : List Nat := [246461489527144220606159,174452968546977848835810,6000537284077525383094958604183304602271537,246461489564564928479123,2918653652979892116,306071566355880608284583,15351690906814098238934935617457,30085631045798313948,30085631054120042497,228752615284590352973844,40951337127750804827112335291363858702291628749743007842374,4999164692857306747275247362783631283310522208710967397,232698739273149662384563128876809995219844328690928585307018323462916040643574032185229715930461710551232177913989]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a30 := carry a29 x29
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x30 : List Nat := [4560821746680036,30085631046062326132,3711414747389346171,478579196441944019445423408751590097282,110398755623628789596548,15370447356789748710446551139772352491253128748373501728757003953034843809298662021]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a31 := carry a30 x30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x31 : List Nat := [1378467847008919190822376795959170581362,6972407150330287317717619065743,1378467850079010488250119877708998657025,171398845307062970021378538002615893640617923277301734824879924024407507157965144361821302772968515772403696164133625141544069]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a32 := carry a31 x31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x32 : List Nat := [620745493650087619521369865079784915223818,13512434972058469701,306102803322896050308433,4561287235781974,609491724781609900857359840831953455810106372801889,246156001223079738099115,651394655876473510299694749636622501325,1055479971359267608617803969139344623094,3711414733161940471,306081348361185011058308,1649318446286469]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a33 := carry a32 x32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x33 : List Nat := [556797838997,106404513092136010434232,3672562383570711,27888624294835701583,4560813693618064,356280963680146,292591337736018242664875928,246180502208067051636742,306094049778771591088170,2280931473203677835877946276672897601623629629136123418342353684534,306094049778802194139251,92513232407428259155089718661489967190763522181]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a34 := carry a33 x33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x34 : List Nat := [2955531015244001,152878907896049379574786436560822028522,24211672691183372561,6446987749477737213939645321097089116162418,638017950529614716467228099709990397949489214278016,32916869107669550480780630722436435263732468111,556736727614,556797774402,3404481794591306,4561286680595052,4561243725810303,30087269472469699204,222272765285971570805381]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a35 := carry a34 x34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x35 : List Nat := [556735318794,198658051669602274003732,39461178133,234363633229007256013616,556783160331,360782613516,556735384654,255769343730638873414445412580581484595306832219220,11293040078326019548038654962407064733895813]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a36 := carry a35 x35
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x36 : List Nat := [73288860,75910302,77221023,24214131201599032562,5983569052207637344229174707876786723662664342041813863677,333657079774879238238429255102415719678,163913835755906929055656185677836737571372736892836038897978633,22770522975088364939,186537205377118194847148,503631628062126,316377115839584893734791672908531781039,112441620572017131615430353732615901042876730878,317706343825467498514379961976730111487,4754023982051913549682667032965046967978611027062471635362009533979,1528112343727617646014975601,253921246564502958920846740702654042656349538363905002528984709]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a37 := carry a36 x36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x37 : List Nat := [186537169348321175883412,60834691366020512179890518719131789206408124133364216319696,645794357225205847746084312552787003273854388748509395030396636,22770522994147282743,6972727515672485194448916205426,22770648356189589593,58094377245746123873706816037605478,262304361132550892191375171503709213081038345471024333087174417746011868894057867353172306111995191465936869843698929656778885]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a38 := carry a37 x37
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x38 : List Nat := [2779604855247108,1010279975855749275512989765930,5689282017875734559055357833228930848236519918741513064928,336315535766453906720749188441807081953,3693274977706136147,332327851788999052048566142018178929236,2148800465971583877678361987266817560497403618436979236986809032516122572378648732206074740682471022027422439695617241282855064197]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a39 := carry a38 x38
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x39 : List Nat := [450839227617995,2648400282006016782,70457359990165169413606005865200112399,21695280776850117448470,401549718290189105896319159018042654294505134808374564034999243551,2648400278247920496,4153735803989035710572762072252871747380521894541092383203671692249,2648400256504616010,5787367718801857975149374944211063976208864212592424670293,160591519403422484376142099965041160502419815419824439745265179277161457076744451544197]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a40 := carry a39 x39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x40 : List Nat := [323291046958337,21695172659650991642009,333657079774886492531432889603076085213,21695226733654320567861,59917805687052629019475789941726004239876726557252626793618612400957610439005460669592656438925988454056305187249518181779351932241731345039730333317]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a41 := carry a40 x40
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x41 : List Nat := [336315535766453905687587385334787036860,39460231011,332327851789003887751844600534877755236,4233706940510328774,3675260586716387369,1486804390874800922766491587417808820357]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a42 := carry a41 x41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x42 : List Nat := [317706343825462662811101503460031289484,39464229390,473471169953208162403481133522344380834521052286730949282126469]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a43 := carry a42 x42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x43 : List Nat := [39463344961,39463508946,841549995045,6172872226233427,63624043610,23227580370210679222797398249722346262041205839406254694077903337862067435509898373]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a44 := carry a43 x43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x44 : List Nat := [4840650,2396931209505364451671614512331,4359999068188368082,654989253864,46909968762745969905,47630544703125642491,5902236406701323,438050022188611879984414,55719075614513421604,620742836005432050335685125658318077058341,396387600298586986437928,65868448537954406212602102945019895411627829265654152846635,29413738253794518164020980243785,519746158260759626007963574286442126668,52788360503418871189,240957343775084692799668666593926611,117620800221841751203434,259949305787176725449989753,887526870289797692391071353617448712691323,55742906578538192511,3345216849412642843180850821]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a45 := carry a44 x44
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x45 : List Nat := [328340167791741992155803466937620979422,170826163424258828267327418365279624943,19225779230022060013438940835097044081047672272025897754392,157497583452340715630091803321114985111942531847049861468610330,63610974782915039124828868490321701,963549595345206232302641062,6351511211466821,426239027145876460527686,240980012956055154634794328063696973,963549595345206239282028659,165631517959469750476993612594824301051927180851342063722418375312823384867288815984773]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a46 := carry a45 x45
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x46 : List Nat := [75774596491873000508719596346733256968,5983521161721985285202350279236684691696665299461943353685,1752684355314113,753317962178,432438610335508306715078,14358010037525668369,1675556556843326837816411690251569553978,19635690198174948394316244378214972,328340167791729902159665489108337648189,6302373034465711750447404835925731867089885714945915380295,184855876046058168645716234443528301225715728441590746595397338839010833300768501914327814178235524456484981537162201504440965]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a47 := carry a46 x46
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x47 : List Nat := [235319381942989,292594584795426348998222543,6892547705267083,5983557083970729241465177213343523871665485143745239475135,455241305252909,1752684352103485,505832263902273,282922587726523975218848845,305692689556560,2504252109926261844,255872285415298441581848415475093575678000589269723362457924885615964185733]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a48 := carry a47 x47
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x48 : List Nat := [503600753304729,26997930906502824549283212223697,75774596511680041137285680744044258666,2936507490575410655,14357990245246264873,16825340345767099033158,19544762978804477718927800163720587642204429246183827695184,22620162186184413507828179312658984130123700758067435361246959832879545133859956357]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a49 := carry a48 x48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x49 : List Nat := [13225180958057919924719567209916119,1165235165019701721468466612772330883147485,29017579299660273272303791662893,213950752673,766329989802773098120981398961240242633294507210663929,160855573944966244927332237116906334333,336315535766453905687713505915562715262,11745815158938508670907587518069910632477129009078517393541]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a50 := carry a49 x49
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x50 : List Nat := [317706343825452991404544586426633644440,6302373034465622547465281647696660055408893935275434011042,6302361061844298752026911709801981685741782368947191310855,292594584362836662044256867,93912141228885471603723584245435736067844502153840,3906170471814163602619415373468455419658338170716811280077105384539840828685600077632333532047755189906272917320395397]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a51 := carry a50 x50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x51 : List Nat := [124534118437046376846355157,226523554704089,333657079774879238238627424481136306906,514595601181515,769331184307138149755150915800902909106293736708795224,4215824473194752959,122114790986233628230511555,36815640852832391237800556501843246934459962302746227145033406214692890629768558198740875105954871,624877568599592313850251866459186436797201453321450956134620391913119248971326899283641549191377773685006021848959470939987605692319932373505649139805317]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a52 := carry a51 x51
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x52 : List Nat := [20010608678423709736974313032181846008464913534163872476505,514627010915831,34534016478376004021779,20514490982356744302142,13225072004826467352009310942162535,214201560687918290599662033205860866590495945144664276673428869975856101349542640848141043168385779671589516897925]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a53 := carry a52 x52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x53 : List Nat := [310728471945271083461865119,29047317676376958229567393951466,1819663180827291373,155530872407206679367299438024178593525,292594584795459337299914487,1129129477019400691337336549115,35191975325229676319754302519585183472145854339,328340167791746827859081925454319808388,128858034319642607997608498920794197548730675150,327010939805864223079493636386121478095,51629064433239733889461359828779870175816555750381842991575000,310728470432061608396943390,18807554603939544287405814810057228745549566252790703550584,8600732132794572466708453160808571,156682761655360212475870191496063429705484294381714345275846789]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a54 := carry a53 x53
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x54 : List Nat := [37930721673006723985623,6448301520711896,16825052075808797126933,1262153624088352741805493684448149517907402844767321300996894912794,115555035092742325498153,4151767706987176532411806415014660079110556670905512560804345508159,1446080817424907954364726014273,3580322687866543147696477884081279893715875032291545870884,37930721673035983450749,529053595036403909977313894737044501125]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a55 := carry a54 x54
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x55 : List Nat := [19495705165487742089392460288439126984699463027455074398880,4215839897229161152,565211793552151,644466308858251929276651692320541807465462675179454987823545495263263168539175676655010429123099260037]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a56 := carry a55 x55
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x56 : List Nat := [292594584795437344111130129,532226444719747,669898575038602951070449988807635305281290990790958859445106309]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a57 := carry a56 x56
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x57 : List Nat := [62816876258,2504225720036620006,49016907277111888039490718553540562388733130711068209850906352,65237514359,79814756595656176279545230729004963326826330827581627332741]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a58 := carry a57 x57
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x58 : List Nat := [15054344804128387070148,62820645127,55571478877,68727175810,78832339951498529957984188635545717515402324642080045890181]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a59 := carry a58 x58
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x59 : List Nat := [3537866,6814668,7207885,7535567,7601104,7994321,7797715,6618075,7076828,2423784,2554857,2817002,3341291,7142380,8059886,25852916,3800149,3472470,3669079,3931224,2882650,26311774,26180704,3144806,25590891,26573933,105380988,89455741,104070271,88145024,84049026,101383301]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a60 := carry a59 x59
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def x60 : List Nat := [31996]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
def a61 := carry a60 x60

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok0 : fits (run 512 a0 1158 (Replay.Compact.unpack 512 1158 75022444863420054414299365889911440077392276506546034729658474584234907080018614535783628626473516532259768986306556874164280080518018906177419705979921989302049807707971062898211761955421508968607937099275610065153918200476101716693523294987073397036032884173239828507660977143045693668133825309996796724866870224384491881649751006290551702629468550273200428993585316554287394302242462957708968538604735041678490820403390660988625861449513668511953580540520804448594927002017674738639669501877090626873396566350574762222571678545692303661646641089591564837889596560497655019552659479702014739301267597367941769263737488651275301702976648963031711412362119621554545655934488224202381564069713156598458617284032727160857572126673399452793737007408401821162370828111994750404193356197437614246233406217937814475086138242951147215247843984114059490458780798746605936131471081444247223960643695431991272337421134706077066225845564291671729440151185451771048523745683286472289751403820716583058360096843684806004085396930997699490044729418759052464056851251418889381830602476902536015525787483378430198313867523461122872079478389945582313410818903833638376439173333393493406931299542002051052557781786526395136269927730220379316227357614604908915214029014737210999713777664068841438093485188875265412786011083900322011564693000141500660259738241978478285391847165023304454402669322985144678865799849558381290067046964742948656478332637637837610378152310138714237132808712168752275235366538844820807719743301474601487205246575377808904950128902738567419954259998597220060348456395401787971671778465940628810200718846987309172975970848707493474316909627473993101614335105162305170947827709153080143911025671413661034011254718087856370679723053530002242000886095007281099079619717808941557274797684744831551211478848180143805775129106849944497001690033071465553073763816548506007209156538681757011923845420263685293195483342578624973151848926972339592416832014706111741185746117355238743160204909520188399188470969611120785172593142748606506739316701715682189916048292339721042515909938664157320946264180605185051665161157562227024755161550532093324004959308732586578438509047894630798185235646459436910705188377587103964651649067174436755386007718687862835544203395784485603118497422611880141856945288572494436361043087093107395289344489485376883778742353299585437911280650764307714361241148323774570045826493093444843171060427123557333603605937701819119666381072496354259996342844760729388935039937434496568204542941804770355976270929137066334358168699108168322196761754217207272346626979699975137010050268462804384041644948905683761250788639593445179973682421396774226127303262398697310005822951813815782783235212167611601829373690169081111441156280410170706979577364521982302553431214636562882579123452929629020843528713397561079061847584291478169650265831834137564476470258662117407198949244801411523256407588673287360281448727190332841213181048532335558222262478310772318415813678520998220918682470875631647449218134494824667965784926547475460653460330014435258464718131259833816751150442529013042593591635396309307334210617980640082181325242802849401746679028233262086483804374757344780607818282540579148222192669382763465967950710608330722058860387009167713590228536923730741193274186473495855709377514711907591011168143896621377716469691764965182592112435237695057333538127167410531485335153797007489530238842957988583480287593326290295327319879673027634517860063345411556129236651538432051518583138506201191896057958386736452340399741175304108409248334638925884833212026275630207499087531362649736176863335671907922836350074969133517402845887354706244051373057808450082714693050469555092303310337572149041060024662259554737156357496283332614)) x0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok1 : fits (run 512 a1 1670 (Replay.Compact.unpack 512 1670 43280478124257651947528356804184764147701567917800199226329656835911759778305873323433049984404699206318454954900270836573366336574801134475271749944637291070416626170340863949382920875526413285269081489454651460437366138955631253290378238488244739127807260462366237252826626903968909445518504294498832736423245063905370472830382988635922751652283393423938467390255361906860174565059673595595613838129545819201248581790633893019597334544444733202646284849666615827619084454544827979151104579543773244392189610469346166070406265691564556153104050207016613359491948808118426706128051402943490731460525849006842496434023759365794630956069503518013527494464024440670714858607986344875727461503172335950800686929862597120589049702170647080158997071857121298773392746461616842146399715383166271859902779530706630387490426791556335569809833298593697589998330656584981786305922049151809834308626365293721724554408645471465882276316981705153762271368126294580638427314755346836441665691284384505164924720957866476362781020083427289072207697080272822132701067925163635860450509903573173869281484429725977051086757569396056097425480514130477111403504359997708673337006209337655377665017875818408660620836973807217184739704873126287900706070719922665370552522193387567539296095542771634935307500155202821812976539615445916346161818515899366852230067403239659973189518553827942599482013518745915394015052297328978215031645345984590256147468478971443377525359300250677224124073830415969180142371636599906903930156664325440673332705544172490192348401540476818153627000694191421420841828611221144801172195323893709039916713065858343802018185887239218722053870905236594085715373729958631888912463337738127854812272485896502576368133211927157235801371375343736579998058950057934887774289457887653838230257266297484803562944803648805059029931775917301181117604172549023783282009644654116744258389896096098434809832232242031167013857487653958020791760039932725838367016241221315657628534761083390034698990942632767642863826974088643480082817741604933520413954625064621697669295110004870219816505464727159625653032808638487838258684991876640116839868741624948096918462945187681400844943976486018128734899030528422797546950237566829469409294559248067129174261046102875993332913616532051276768667731329077016168147646935368615899520427491476969735141423506245384137422104904569473808530263889906203521117312317773514749401068414362329820121354331342767179027239312182369788283467169297783634272912507754600163778700484597381648575198852994742249643377714572795392357763983253257665768568379102947509343795920341078835448930555119957892269227512794144213686653787933250550546260644341764397176338046350272504266697272312917085100282418312112536356654117054058131374566080170104298477879826617)) x1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok2 : fits (run 512 a2 2182 (Replay.Compact.unpack 512 2182 35484067513402438725696430658528463381019627463065526811849016347052200147653065583522189732960461405800971702174835072958637943363604914559293080541421263734912133771699676476628368998953870143646647995107279372259095354729608322291652710880955334540804369839071068743730101559916726660582974797549742721833771540139523904487646243139670533485414716034604947466546175111715742054597944204330686471908917770727427267589919484641445821319121791733695901191767757687898684817961242271720305083214407211997871167673691375918067341063283704716318318319219259667147782822461964941401986314842666105329732410419720954677280864744668799201949387374469554497825013555439876756194435486071377838307292506256590187291320712689930109658898225448463498942703547035905836730559803151191489133730726739444187187054342909413755832994754601958999647280557743145199305897808305342173830530358578739496271304252471979463293728418474411915913898189581226144127265830810262150230336416855412690979923417556323070167178942686932216753947967595791620571874485040747809544398081050230624139424716906059459484486192636900338541849185376178889713526751619905430328388384758023607617500211790808584291234564895183938849983125427870455323735117228097060242057258477751875438929664732581240774916224800517559981422109276265405143976802821199849929375545810079245429688619640396011667792199873025041035876171303025626027493008364388080994408878276096018157426150630863815407531469110387332431203316625887025911743027302204896510709038593259356983544835792210310031082659542848832763233175007474340365872277764653986752922545208662331117275900663715367866303841435375202059372447306587872733009925496410369865283967854045746946302963451736244493436145523228656155956399069696931974989610770285538325997502884992812506552171455079447780339758331410124538567662819319778788547521310391413739144080795799839859492652705674927373114159907349373953726777338532957615396414066617903769708581783169155081144796386366158349566282687624601359872403553806196590335803083874962849691925936720961959188573322363680296072537261783521547947052694116376494420797109777124550512426499045589647608550349567728499836753510631418480408902438426462736123744855733585458038732023199237122721896045832556078904196667992834325043064207423004291391560593798241353396998356404736059266384426075718495170552355792258217980473890225827691156321962854996379581902300355648717583698229631963590129176364528124197901263085155865906394475584103009902152455691436599977092439098196821575338052653262275833423725721403431766624201275501657170095872290174942283742286903863062290826578395398267515181720873032068662424232469832224221275623329)) x2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok3 : fits (run 512 a3 2694 (Replay.Compact.unpack 512 2694 31292041385259968003073523168350810083392141349460155192350217385203255400938887771295604622025539755526907607732438394177678413477298697573121741719101606380635816562019903423930151365706970360750120006837500329632147415677546994516597744421128586268052928197128998668624738263942419187759997858767063679622449442167721518788408736885535156178601039992004004835217932402104328931977124158042411512966275986421199679228770651986486038264287463057024233911903342427084462330268121944820614477886981641657704671139815553241055471851008053334705818242887837859116730944679914707709933799234505381027425545399994067897627515764844693554415529834791107613391628457885794058840449370569436285721676766407551932489498522209390305667857151594105408317593900772866277962733023788516309510234046850838252796984491019888499351944278886988590544952166238974126799724273024917164789540042172772822136896514251619993293607703719143948878458680717745783243439295486212375216627349917392377673936794509259595947809653423994204981659651363724058007662610481965683000715434265129282671211802559037199428893963219014343118644784353527706397880344330639327063219335586551711001587572537260111379818226311673818661458686377089178648696753300973273525673872615213393376678760087460638306675835055091919477234304100584919138683182753639436699566122752220740372211852020464355774923652998435050977829112008106611301655867996504597117221412654469684132315309768597261877464474864228185741010055328609830823187764171720070852859514788870716138091784818000662964815186266828225669831050712502331044321709975265962420501406862118019291134443872819590815585541747887502157012333148996600765079792889169397042044587113398190869722893376001449174980391431580458697838153422852265825293556868309987249387764337148820523741843379379407943916132052329361169867197524466972884264040143535720298282516200069872611144386890332026942200334867853154026254594225838418685454428354889088832376964946368271976399519793770606543494814428602074320142394808147410282846745021455876847393960968095153270315280673002953118569460616292552170408995213021449428771122214475974374528144331116981905173471367969406615801693721872839081137843598334433305290154767216971365717240675430149938358735424919671968956124991706913483211159147257985507417000672848425437780768417587144431330999821299982398594965161529692135392991770911048301359752657920832474178493969855300655971204771623402695676490681888960224663497655778782843025355725294387615226753461912274444964414212858607056654931306306770315143656542078459627836385335629370872839086898000214282769612332187966621411507275699136315861442414664523193797661734686936439303993339690180772257240298252961346516059431123944614)) x3 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok4 : fits (run 512 a4 3206 (Replay.Compact.unpack 512 3206 670458238812148013398226692747026160350205038106912390715261992786682955552442149301432954849829774746831386172280648576178551427032099565305983018652316013066486433741871586530256237786306490037191199527624814583508286262063763917509073637444625844824597113496623577165739685010286666346855557261548601055219589426137964003654592260388657677217259475130158284872758358389690169724617048908353125668253873778601340504724307957835550415476158016368980522841849241945234740722327304665751217129783035660392391636189171538476408161833636731782419595453681534582437759591401238986551063474309950683373688172161787402753733332245367865962101731759776470086785175975331893079565591443594035532884288759884553035435082262970068160794693226894346179274270608054267515883751061861606133990740556475706265019280256524368431116899466051515171999778467857296593725522244376909043751042352473578093340194621951770195061442304084036250210804446944768296103545541071114254200629457226298260438090593040066735064951617570250042243248392926690015147908840200286462261706176176445227717155873953710725960015216782724080841034348666618474374513958689542529251373058287572050904224376998486463487587594195138617859645137301143036735815783882172816895347142137232840789728570241830616499970882458546339474397259109045192871989120506978488978661243453538557185359889145216444994807113733988205681921599972380674484068246118746190761057925101817013634354728325970610569365551166608682581954346136738321751869870509806726149579973131398942120556799829021542316343100092432626072553375881114154694415855269210529173271725302339084248722702185909268833556085733101287075970742153024980443498913329387436143420788820685949502994540858026939452250933520925225831746204935162289200453408706113097310470490236369340487285001242073005721507176396806137057522406170430991217291943768885838629066302133707656427567638171470036104741249235453628167966603024334578002875199410944151233586811440667423313728643798096546467571186255834576096629800636759266712637435440957472100777797074130562378632387242952481541773977290494215995296497051227536638260541492940519080365589977848108252942068910703841995510735643563469407838918626952324055728559854342163383040114330862655128893457257594081140278730062983553229615886501657473197071848668877525476939022167272785987036701163300388421085330545765990056564725545264670152710706353296149239837281638907547819122194839277359555433164927016158811682937385377035842627863195633285911902006378887349173133552650086277917678432068002472814951106125790012444638189551808105468539300979993503688285626750880225550829957913719439398074701515822843827831628953682460552464)) x4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok5 : fits (run 512 a5 3718 (Replay.Compact.unpack 512 3718 910190222497322440717181585256554252047526652599052821078755610454771640708104904097137187414380364705256154978527852596067359162064281561992660395020910813464841433452164336252974080172115215491658056356245933457668088656898656058268431514113112112648334534224663988435045109429530044061586150802175885154944172752305834264088721396321714782756289015317096940246883653208563148024308135521227827700322805933552494969617300187184437461311090642334084401702427700553052005684753555881678407271003636674697558560110869410534844610746085257777730605672663694539986423120716751226219578261321113549404268376374393025566796644605813780023094951358476215816743393907580273259197734102379926086643558350756692578768901596520993895518338627339218594692364493769724531237145617472722244862896492165628842596862667936020886700561356812056834570640094079971112089517929536789228406868280213788899794074268745371202400389213005166150095727444378788811209241488987625474759726788685119577881260318500705392266583184122644039339344146989623607759005195739063869111595538867946971417876212949110969157118947364751384817252239680891958829432917144968258439921208378479563344339681128665840208845527411505420283471873456496108473766094885683721138116669842127397462495594962279805372704643469988801619564196929330722108843563542857676839702164177039386725487090883911240119524304126218914088239323350839320325835507520650435938639444837224683068918098458086219241778806829605466729247648375716083066521638303830205523308776078954245719491768803658732943300433890681378894591167075848527304282166723993097524823753518481520172267776649526166990681200251210204693241674002521394338894722192260052818070187685084986618497998536915046357787068100591839490638787555593271517323311692597566117873505281757672016152044715994196100530357938097809520167236015984092307354984390571371898646662409963073300802662892499312094010367586730356137742626634327403410333058218181979787642841675235084821883147879925821811312784152838665017813465782072406836321613334916831528964838243110012280097930110188912800194555086460506471525928927929489877434171839655903476316811642417656794081283634017637299959405281055896772912614485306832214646900045466813850105963027076969870495173688122949023972825623891368104316370816461042049485557547041377045725086985398014115032403789092366741368784756711852385373344704649553415547720065977485772829300598362247432653921894128275136694836118463897543064105720958423844145349478006417712654175500343708557698288385170692992806482372554408927829199056206202497390811989758686103506489816086727293618181518053346286433659923094151317786770259821820138304802342681734883047403284334868696953)) x5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok6 : fits (run 512 a6 4230 (Replay.Compact.unpack 512 4230 325503760804723944579198752442830939125230192136326793267310081983115585588587479457326992457154812303580218162316774366845989507779504339588891061847710836103539161699654812032979498361231837758794934475729380518459608699204576270526966294816255678828369965580070243642178413306365455491483863809029420089172493808036901331859983374441530696032300300126845726260853957669698199750600816763592338183439176748607520374500007101939383541896198150635755900163732461825427324347735114695695703220939188772718825699156964671478535424182892761766547359215250111360557930382914372672736730550531183914984216065661120808550957661127618612171847212190908143500668133388291941567158541499821968932867631938614898488308292113294985659132109803126802101526559039215003499792711294006036941710821350181182646752600701863904140578720944479346462642504435612575291764532418976231462924864362138511735440226911896453009889226689269370109514438537299472731354784019369290971010909737344894710098845880422060384369332597762964340005730371370488192539799572818748494913056613654537800221862306229593831278795520623858212840087983053017294850162265785830945857309624772841037440034147863200021579265159696569163575069672073502121247320452849745105478835608878256946840961144551951726560974070435410434698405660306680770127791644459360890031447550335408845695629531482523987208058252456243786249946729445243345719945881615491517355164460717194746992396156287922673442948428065744995964793228233917466621157035307326127198755063626616380419884494248933107734225682450692757458514992714679486366512660286581896985754914663305316365203890112557860683467691428369513173982315424610099851492138690672827131188986757971971230140340576307242518297836798463925879285434042835787559094793777936109905275391912794551544990532230130311656027880332354518521226931364462655065646386686160633435024901198571007621871215798245682120632174273865484540215387268185930712648339662838491046855854449299398757225287098346758008127217331171462173857572939216453875368880085970277915304946018027352983498686611661469366674613958225920774283860903176285950976382759432351418609766846335635778979897371971349508346831348415683145930440302227193059556250018664327582377723536421330992533480779573083630698340935666643269438858842733011802417237322282987832074698185583467478441160521460745950654534530617848975691261732577199879742376247843651697213876995412188529155372755448928663373050635650785219790475849789105412369658453242885148978811211503850357711417820298317977009901684554813572220116902207176101624978104083654504265510592196164470120226001881478903813263160194936848946480440051662922498287211024)) x6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok7 : fits (run 512 a7 4742 (Replay.Compact.unpack 512 4742 24563780166948858524628064357862851880339339645701982347763985211653734311555496322683134997755738428366055164705675670321487165519563263240029762764955651306019243527067230575368902934362836902185924016735690095858028684021644606025197966339671407143466250442448763523417725458168386341650903565196368276280509625622825197358609735012591385652002038685056948680757317835355601025901245476619182373348521120248908297932775547929138757647612474760435460158157694125286628753071779273986831974988814704801144020736140477373942118731114260113815596185720063740153479409765014458914064631809437808338769340553975980681902799320961478689073888647827456178280128330274455777909144196359122794188989265428047856124630461213900939341912337819115448387283781101611939507899143144715088997710198298256173081430180697150163058025611265758669282215289593886893959051870073315597165354245175244661911503850815825450758898187784970610403364337133977112337040528857913582460132095528198351823360728858535274319234355459639551076622543337446744310155247689573293420516480318893135090170718595511213915671855626885296117100197520307417184913935530978031183771428789238442900780547905291686770447228762026749871059092999958037198821625131055094426434518754350897758723308843896831248908101872730553595576515790947286883205303525851981453356656776834287055106969045802059355042787241102426438066848951104474283038894848479844935510927934301935511864654858736764920673774479799672819911782399796712358214983463462268790475651973215691470903734112603607065852995247811410494759972814859428073189582141847308233804924924585640279103405419684702308085320595969708956898835827886066131069299982924901324852757306741455277621008437400031212364720850336204305357364600452713265657715224311084306772828580476205305963347424386290591453818455309798528930956390191520463347226319146379074655219013163761381443715780281220052076669023443293597463337654392030654856204876514982170742738818919954738641369858442628588185950603860215104119750351867588100170293171859855373538888434881341239441228860268480223847435921078798948405425224395235142738524471216692638575766133086336765182068379388970132029988236419661537316445875388070007139898713253104986855668747958857393331509994719694681392198667305154911968509121187747739760959119828213762724650216172331670780191374234335139071311083496340879601931642203031815811767575437879551020733958747622302923819600516004522399086864058057026560950592449796572892140276090123019387456957671609023285560423508107404958624935055260603027967899650455570625394961057597606006324933905750358837037657298890460963598653253314400562330698387174486646880624499628205017269764)) x7 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok8 : fits (run 512 a8 5254 (Replay.Compact.unpack 512 5254 25099736439313096132838954292943155303586849912404652971658032365394237189014210475667017714108863550608472566593425633888832670894100664255337080725720430924221583551675646342207944362170881035352701722183970518417975735575620531573095092303699271682364550506299857127412328570579817248266766302690876289138154132048434709893881181957700924844587650591080404127973584208196625268491418600886242763603795101193610953598700321968595234042374847237857149945161219050539526110795648975011545651027492616108249266707605915968492304087090608270701652113172678394894302126966214718388866552524500569451327810973660728994246254854320609362294648944634061200039588835737655686703605403609784136123150345582954111570158361805705485395663982228701965601428270849023057428705706402911113001120181534386962441953934061247035847768523023861149974041001391374589800156360501167268469323608333017106077303271205917200763292292715626694339302484563523820192830547163930244040623998837555461162945797896268732133905238462328002294421508015970122940952629823345088234971371893355126695043662370387601051469323154715595431949503166690631712509033874093166372423237024157342984933738180112028293698978742272687538688830715678287556845269455598004645734077806782448014373510098487772489682764924648659176388283984893007267318969455531391195470159109249832283670417230315843847173978535838394712316541116570331588220847609238667117771094030002865845876337934244047207212568332144897812433413407470124993790139119147127171180700080361678607465582778305251945205119900204049069501506210136404985720862982207468503391959943199856643660319655417810374211399448941903646009202295550734235359359388247218586311687525135243323856597886395912400155831806038367977117779254411345427420969263563372947166234586071731891348156790696356593404624860549727073470369618623114717618798768181070850970386417881885598587885804690659193141279662370121291222562114039884059833693854969852683248639106486272608191543952484444110886447046284622225950730184547076263739750090137930153841209065017912485193632726491472439449756931919120558022608701060252150816339944738196719416567092617475575645692597209263764264458498551487817685225151189320312446368259744128083293969580949011655070357846686006812931539367396973829084762752332816034124624345828856901106168542747328543739308336676553475885121609835919309387709827593314092652539231884387791441989431203372376234498648536789113673440496440439344352787388295098505560530556441297802223710099549391945064546193655888763755129782445927689235538191879062328188264490843144945650455948942817003019355030455037484254634180686740870020717136756586692068858555402006372303436473308811341)) x8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok9 : fits (run 512 a9 5766 (Replay.Compact.unpack 512 5766 20392923190823760745807035508914209277241103703792894347333443329753455164658905926332564449805657955173224089835043630292259312153396947189006282648752961433899924386675744526774753885211077155622776515213993272630736453503967267854124022722866976250944744895525876136308894089925856105271095762917153985913401553771450849052094202738026669084520853568217963793710355527193520701160856784818039446486624857250417892749022521303292147263502606258212266405860740427822059120860490279542586405182831417184405812514622395016582781557581530691205161178325757058839120151334464550257629299818330022659063759268816732826811148295421102861740646001143925174195043119771915881339491243371467144532261674952802992153638584026283017014844885464659417705850295871045524643238632931155573944649034166464537991192253628890891819693416378128358070607579490651695237691414995599979614185818545163850510517380667628493422598862422711399071421563601822312152265610283106616788743830278641210290186891393283232521969961741919149266720106922977632603691229276336747041747042160480922959840227878141946910328219331659013018856393629585747705201004462746186040444713718794874423403313308417502246139139406029325132322681519026370225837771928319004118534853092296123697960619462872130835003667868702206097614723450552911181563550827272375720984309259072848875306912308065185400769120242036690793643370186563354211145798219434161058534444123228590596061431549992270979688167972616662509717213076064135265460262968527028259428308051308627246583599680020140335044186460621295398972781771899487502719451667702613882828146876480976564113804441485516682924609661654503843843449230394945924830240131132770916158708794817286079835763194327705687435322382051345038662439754563927214954814360020240770984135500442363255915461087610482485882833101503540660367864974447060595256716104831438146211749520409905935372842709914797290356523087063843293862746449080402880839527635206770072259756533319813832361789068056003956354609731875285215034019764449252288934187540457043263653215985137170235301823673227126217850790634214904660334578393081275152979831682586244388457425525540345591929264354204321355511712692312545188154998367854431616749624678483713652326235460053088856894880714119111662187640860805935778678216600021193391312069546049923818620007727495183650955392258270482420001794570775642703483570094106841489901672108249626444783162426515364908991373533178361111752987189940149081634114064836415950817189629408763975497813406014846629717896222740237751675862526804161338769308285604921896101502498134906732867708542784920706302756963631587414519453106428301924223207925094341428129422000110309229)) x9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok10 : fits (run 512 a10 6278 (Replay.Compact.unpack 512 6278 134337775997570750549880129721472632529360717107407721503330340808337713909268379351540820737329159026733544911490687816119095372436575130025532919676972553328682437214421347865949917113584609069417855422224642707649072050031346541949104581254798688577256626234038951873725711399097106634581399108663508277326111516258947654358640431341698985306557316008406142712306106398711238641501158048315420872221451625598680283693263887399979056097679205858108915174046475893971257598599007358098618214453767468169098266794550569989718537741100732702573367935300062595864582379574888313968279383261186452848395645266796059171765426400552968085681912604804319760370776077362225982798202245422515932687744846121396580011913528872945165499218808105538813196621572226278439159062919967392554305031421556308972493168805357401596798464462618374359782076539622651175805425431081298864086784255878434169297876140581620466695443501099981238390515397019096246898644431459610089214910158933173672833732408188019124154679928925065271363124561054165030040349661633345047870736057573590157989040315459348326812844181190884708023522780232325899884998265386176104972625983913074126700547795973758184182309096594240403631146089075626432601221434642532560928100536250531644430416330142626751955295093857122621125049434946857954425271032658361878515479660620556736158010147922792432605334066497692152284632954581099714949336439058491195639347588315955450730796870005422093230568840829745837126992052129544023227912389917342454190966842695482234583756527440722855840342999715354261563284746206026899173731397938351140164068937030149366718522578034808710874117867279434816942364049625116568624737754968368973923937942960083633910145466958703287550386946893305121084839508673520957171311524361259777938039984601876189370886771690464441848606071962786265878854693373150463231119784715316380393272355949359070004262887020704354361042030140690259934857654244452460487196355415060949424150698820033411772535593320308836440655789810761594636019093162492640416394960884880330620832664659433034455241823815129270314761176078800816037974401597616146695454399357015056637201861159206280690832986755709829640520515479265525771769570542106482954076204514496468953464849660533037582049746178952435788363261363605759525266980973833066044787119898910012465997544813095208637706815677672615264961305277930251863544616621562327078310740687426047803116798751454621372643292348761393886445102114811928186843118801101369329566074707750483512278925243397233944065425081143728750696440698375959051945761362248076632657588203972420390441886506488821283985334876692006056330993212843213687065050151138572217587808801880936825)) x10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok11 : fits (run 512 a11 6790 (Replay.Compact.unpack 512 6790 30234063498101649302223240929640191527220237075062793817480786646129432927301983464743992542600831578229387382630235915279509404996986153422927405687146201980478949221216333191833088827868447682304349192547091050481930875765284571195968058008221870746718323556198573713780625896962919642405289101059917399410220641755795528347966974289942998213127141190063082161369655879190290304569040028612188242502705775909122021319644443960288082559624259828230933125197038849289839900410178372436379590987743637927138028284004014212123229820683565970170488304931674966321432555924010394746222316926593678659058657148461897696396146767562453949544942049975836308453394767348845280775139721836749136451862822325107134656724592199837542416452657760701785995191600390810237313443787328746210575218195771673483641276130629012354282986555727879658841519895743410061528258970883560467373299296893214555068638594660452569217375200859177423685305045306367694792435399776614208705702076703377087102972901259627656177720051566193069818885297848487775010258873203366945122493128396846104589618953228067681169713566809773962457880308797803140015657403318389888425387194108241891041668810085524452932604282855950557488432023639972055343985776125343820292618808800736843371392733665891783272113131224676128476683463216351319287734281375698981452652693345409996717012052566589810160863750352333991724892831028166600934957136700939316343924672229076673714539969244997540370418509481826367988676208354171699702007427900975368067675246825384089329948443173586197192845995604231856378139295551454813878163844759227037887813706452991989821173873151732898751213332722108545087000097365236285446036443241512898978062984104683114337212307546796863712563168290146115056160878370878383870463648046458509401686902495474794950111761319741152789302371352111502315840168332089613966326799456170719007522646468529202007290410680309449782461320446558943546805418699065724997527490631297595389565955452532092228927557291820691945463365290604170649730955625228860731439290119808583999398264030344559678959471784907842493754872646997836224045964909451422805364459714483635730697837779137671679101552370435884488533877470680580469525220334352669004804376441314154226455821472092047364760957455492501792058935456774826332429183858741821543783641772216579181676021947738687254671957441082127309924217854034077153746618138275404141268542968003756390480086938084318846426537805150836670330964548295751770888179847115181147450690713572974244038640524315456147227951091401206829958273394561528261676137411993761360772724719517162573215162550768321096278623966757888708966467936278044631524200468543710539896158163100787685492003156)) x11 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok12 : fits (run 512 a12 7302 (Replay.Compact.unpack 512 7302 24528181054304982427764384291733031004025989738671794635496125821011677784091639176202139422240435435753980308585769362405916730692063662075207131650661885140045186501970405887289497312177481741948585005492955429585833628783341632782310200150348556901535228793066080257807726625259491978192942257289085096113943914828932627093901924246490970495769769367884055747950843480959353860853081463886628639906211718733886024648254960947530021628770105593380558398002806220239514111080512065054973068721237314746120032650877431876150649378007112949914846266448043498459379109903003963056667419998869083035476218164499616616245078236658465158787100660162172181874638793431554896927124395983327990143190728013155199982124201189318185288613573865798489917090760895227237466652278315272446454590310233233126794404408107461573663279164611821474295066415673677440113350817559263094725076881403675339806268528564819729725596404012181210570835075020937079970570324868834541323411982899118620667237585972762731625420141193770006748021054490713703967738723508089601052259361804292717673633160653310471043772789277024925840957864059354050980643031964784445770722494630630538992200105782118527261561295096954220732651951670688347182262093508610817648887824831068949940497278312893786547277335500973648642362844966098881913109499376343356201335245311862424248333105376789919668641376073193432668744876927790246808571143346436665114818806002644641036573379324266424282273077346689770245119483494537357196164096901900977718730582191229097635828319002722779793124908087178278042457602686074885664384756463671118461848021403343032374069659513340262491789443842873805759296512804671258703257190510374544538842424805471410780571372614996547909059266186903250993829984011824303172747217264977284265883118626600391064150725468711427869045406120309478246097802078286369131478038412423852465309243642764868588019300476913344301719262330974622012277781939552595662590170466756727394378694298977065312401102811067494794679053060618260174961947077888617273833072577041410752197534369647248428527156014139312201810785932367724159436060719210997727712147644858807650684485250854607426879759709987584968723857192506905879097390847351067744958701646508102018331367791867545253699105383249864273142273654451876719149203661658961664482590373941698825434336710414441025803542567963167939398143232572220315617815979164942028397262229517249195955394680035692727915395952898026041416271405414808436554874601184077844311140954790609877796016351369529362002593362036219508825589113806634836518791052059828064366392161750901349911251335028643587340531215418266482257089385956052648292043999098486568342272553773865366470333043172704880)) x12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok13 : fits (run 512 a13 7814 (Replay.Compact.unpack 512 7814 146771750990502199031589407908298242342719627252914220156877215957296670944508478176997116499722067797111163541842057779998591253087564898885632783261640608670532156972980947225620103364140090439612712449965240729574456285216088315696259091202307318951878927819578412385858833897579858084758536398318947160397129246552504900161264119337857098915609815744428439617604051367372718221371304887968420641189383861170935463169895232313026340609071381041662721264217191839064180997470755915957530309343773142010956612531420572789918809701544183834943541095649690415692101060576876073886052960408690484912089208789202387300173245757680781509935734392294146534652964779324163446158466142557848809129069536402080634230548943842392343261130213808224215477681274570592261747160595860316864295787093190459868903016997228182392881036558140807117705081129063680642255848656598136238265184371208639293632678391985158657991577316047587365141377262094380783677480616597495765242124916448742606623579914173431164496966949494578119992851083653336056908271714311933064653339751631949620213288510015593372527124196353678104718067084993234617036018292096756736199332260612400554946179898349436226721772401063309771447216634751383350738788265532596185899209641607167497049994369371002506154596384040385376076731590233944047475582119910838458702439384202229801734445159221090940256640692238382608822620342661076263562834207391616820631172575402143119469573679415012628765693737530474777141672309903935529752164986481670641581453735518622958514735816395541156433627567234574376342207056273776012064250202713195031557563447113530383026462383721387336088377149763715489584379298397975316664799163019379824696883101324139158876966270689702015630644005024293789987363115637257660010738682528921525161781925627997237287336320956883786782831116119057557488886752157899561667301536781176212336109998368255137448999474980213595850708121007802788275287952650080810816096560619577535873251086773054468908759842020404226040102211416285041222994620329766147600791361190359112762911093454971327813067640453736191082448716993726546174087744388962012209980535284840016673823667994974272108126075391584690636504566937019739601697133900545035141001925648174425581344705851729583119853786568102381800507560739776185233196211385915403458344978731114330861569415850703612029448562740201812172066355148804863543712255674407595209934168256612554612543206182424316163938802271186712467467530929727250012839150409027542941401379525051707114560851223112685391058784588775529163366993863762306954190475375898532302775487012480394506086043661603224095796041733587936690832967373219455688167970214120001392)) x13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok14 : fits (run 512 a14 8326 (Replay.Compact.unpack 512 8326 23986743330207671066562054646866571666105620303292008960259464505475557427588055293865361524515378055938590205290935583231254356089046343933181709465847337052340767724872119154518042699442568088839914734060881837206878444448595675488525241031058509127073059912151874951226370007567330905622784323559241763958607991347957750082466359252124730621712549426972187442453506706248301447439216181302820121360137325856096639827200240252503740990040702276345566756462955110854262746758511515274524568459895068508235195280030683187685295463338121688802348095782026697249458750153524504017778879924447803721237165044612335902303182416613974066486116810742089753549916777621030073888076849503161988718573799568931826079368107697830949608202260581823458832512705603562539698480542179260601250307135872508127156104857758845098199716236903215020758798125597759765867919290467735242502600898809443421092379186940642592696589976806088938898923087034483505418784256348972442664194313913572812039018907025653175792837604961779024093645752948417752778990729120358955857506466135722349870122906697564512596129418147815425421872415978608304501832045515754037475580493238127545972927317598337826542860678138505535254010482110228375830761409260785451420949531880639965927062285332392453250591011061517472774572438248348804071276760066663509414683104044926375946004459901073064937452321917231268152399712702314122402194767234355440577822815128679964624006962496516583898420166366933793516316581559959982600850463394181125648570820311079711708676687297492760938171650433418885208649916803578607210970273326288460559837849951589606706638356504835939183204354593838317481937079695860377182079808344145119292687650934440524661372416473270137147208591485720708232330067194560284393760408208900000737204701010031205648522503846348321092384283608680715917307787872862694958028377653642281334831240871932204680137279186374093786097867540227924828174894272336104468015813471253308872430248252692175910720850108710478542565840228340978839940199265124430000113834316587671153536760094794890256444973877818940288450741866104245551394862593096517002099978477936454232164952085048505236943149970260160695286273649286877167298226460490973520402029957507270996498061310705394633628939630029624625962613711813942119820571349962829870631672923577401233278978526495257679698598478149920795781669658113173208284283844652110482299792094424682256252767734977668603735435714869678520074064711472991913336109765273904031695589981126125373842038108810156147025230299631370476413894104582731550841315370556638749022228116383808059038591906221893532778541981412219492402378570666897433091355489694037145427314314636705054270165996)) x14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok15 : fits (run 512 a15 8838 (Replay.Compact.unpack 512 8838 1345788129964007578868952874744496134381889115899963100655653183282942089264736849831730716392806444073234253731467586102180723899336053013548055913825390366993252586325873548079162287762758630327440458335171724160810469101409192555914121135749826706689491362539288601523174628035783024107284834972166113205005807653511878056308363361402682557946121116315914603427145472244882954625091189781740139398275784836334249013861868771554100055199254115560457327269619775851000639416128423280018301393391647032346743665005316752610695090301816586559366185060350085343416295498714812583733263311014392675074507483298546978129742977516387045245031993842857702813734771119467477411997514512270614116271205617427141714199108812391209966831132134822352177950239128984003746847635703569834422665602490768249497610243202042050044577696512116698202641838920614071879084129359068361065458704023487204152779666413673910675658109864771527535840711803428480083835055335665340765147363246278785627889894067129984608348573113965441443277213002324569900241830473188464584954410388504864843568325172663197109877465409642616665074166326680670966909765257380082789436287279584317498850778745735398306328905684109445823986956868024563646799606927853947987741968852031303281607379523369137159683985531990690921014936572849633739478021533266824413997062826420525946043337114526139899186984783067908424000020273898477310576776103791621559537972996975951694522223259762599805909877265247359961706658150173103175734872365675622307060102717084965784814578936863404979554839652643977767501918473801503392661967070860054497979135455365814545252970283027345032003457010361486743019428574444308914201992637218861841215842060066754562936052533993251178135552762354949195072612546865299556883494028332919092150913458052181553731304025572799541169218424281252677266528971974769806793355122893075116378112936940520274939712757968803844076210067849956019108949901917389318495595239798609979036261011097781985156534596010733241541936096765912252564527898289793556151432222484166606223389706351457050854281190114503238451508574281984283686002281569132166361222989944446110793707954468557376141509927314750918469328485053908397370449153945097380608394528602080584476417512798297968739961852549571371631946782248741515746794168447774342524408675552945860697018543872418183131223410476353467279987074425355317555538247142999153736257557802345393110736777999081097564805628113812920310936151024826464601650770257634566522583111300298878107903600562983797464767160090707751611572367683485860549373555134872554192035858845691736771115811393849884783097558282414932267358406572632794866416017618481864570217841798240744855353976481980223823242511440122476338095638026816167533926283492892267684758095906159961878373182522472809664929162874531718188337740545080171768969322515357546014919276908773132857479991982574662208577627900873488835952188205399109263884513575372030351588603147049754573074116654658484875723808641037885020030716173543617263291893157962021189134414912983363128363496071795053106112045384276526280386663705836087640960396096166911391175817225826730838185103269127645986306364226494574599804752898495732396198504947740686536233656489396958661104035695818077886229117494625946549054166921808579137456293117496653099088122561214526487437866787526422846575747224186543510118015362370902120)) x15 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok16 : fits (run 512 a16 9350 (Replay.Compact.unpack 512 9350 633307466019374169034463824052615021283373936605646381442810813906632161414067884846913358361690470441211106496617095672935336339279013932874645041291913020199053477334944920740457164178283394429474965455848007250091701003365218967860960852371297613144376426522584305885229803510995159287059469311925332668491683389767573103773274078635716607803983554566125593930990146680809826741162512285554224969459906769898738156039345432019811716772268782799942985354788126934159597019874171049263706475952939794676994313745856999210958803762011306354582973049609410418366318626253554331824943401844936298740617204188061835675596458997179869371544530021190662855970239798020026402140570737151402438914438822351800369109974501469681402174101676051127831425305565298044256055507969179999991985450669492539162889731475751751049029590999942139022021273096348374102869642588772801534788778920531997964994404771995549479709746270410436827110644929300331762480331386591099259226918831390585926763816887433102122911726731300551526474625181084566668648181583792948958801486889259670176769903525284923319725145282491742044900887845797046981566511035920412313078567868168416637122404227147620205680653636351248989117046467521770631423915565823643431618692428108384889993540551310688956168762858114490574017545532593918793596056147049623822990861003414539550518063121925204648095253857093953815817185073054592237298298999644567936213878241804681809175117623199137951682032713091284318757780976652110046752067745325896526642330109927847613466219303444051334326389144502031798892715638549021901770743545465773264363545030692420115310476261808788539713319844466155026928596194932289891402730743377940734744885370033244865720578568683812000402301439764358516789080498287699761815971666396972686324564640161219564296593420856965268590672374256192098507122577574392170057371963877960474699647513708490828153783034608442543284513400238255838889586384813082207445926385966807830327071916343486093826594160133827030827975169946412536918657937552423659459128030203798702496835720585805934644667249501140860069627020241916459279825864265490567826287715310262823286906217839303657592437718584076297553555530442158592959923682976184190444269901134100126924642043702216937331101494842861766205167609807508058589677553192712055917523789939361551748264296577461255108247086271838047778383475737987403060684950304145870394537525624842025514383957808529124899780792009661846890964932521872717551090992638501127193794724940629505688132449884030895617465811672038733094662675294029314261302597551931598004746372905991561887657593692880176097736241180887890733574860639023108600636531933280)) x16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok17 : fits (run 512 a17 9862 (Replay.Compact.unpack 512 9862 18760730655537791005966547607197122137048359327490108914387387359843284658592321462721487853934436320869673495558954845903076374970234773737649581045649990263912438669670772437790655921961271192883499300230065688702920152571641916416549091061088675750243434886757654382733034871245876351208411289335279337008652726401435026848649388788148917349214202487969865309836674093797523469404130555880367467098646557151051716998391900925251396766875955021491024215689559255984700813692572902837839060022434635331230448390871776163447625444795018427291564998434394556046752022105913010700354596343622203336285184063209133700575281937602703288003650723998318014601056794315068665915240503969553843936739486767565634795364263412467360802488370055514350348039031164430815342593009664694717222111903104528261881908799726099979295640911872829286297040781665759997029382396119168283443748619184662053871658395386564509543026082299691156778806728626422363521390855733026843115014447676672923367573377561563211320289002855874110626520653606379217708368044470312430936819218403905509833988556758512626722602678887132695808011464126151302578606006357552641914776418559645821735072598135200566593345634746807156914519984593438423283169389845451740864942469766053133929447345884891974187872972043366229618435894663140641381704855121721282580430018836203644216263701523031723366371119615552316177291206777611580129262063367794673594906560273576689822407374629824237230980932043957034282511580828841624452146823481252274043650288415553557683895433704816238378519736749484521568649461909328481991745718332997994328035462625283556144036631149770539516591497004199247410455300640687039379766717497905628431870213987785651073170918165390990982819297343521006616390670636542638353500764110369522715364647157205705502859404973857240855904923149872352946492598724566675987763715047931814668738900071369791346378035757575585955933791834693676962126659998896180953974009588652843813747981443598631204000432706265627342499136496353410999402109263254539010573118192559614975508042050960577186594936346771858268796376727483101302860681360766010273723838386476745090210375965936006729192363746200655288923477154930677934173367351080564811018481904112342724806436027541588131334552452404353730247369321973327592497063249005305900646214681020295464738671603232885914008144220951223949713126331344097040217658910383328875468832880831516961222988253660133273945273925198696281717743770453421336268824956694339916734359352662707830929129820829722041946764620851207426982861306066363041780659409626758477808598999465517697134167826091699531484169120984463974391629827476902505028336074359968213)) x17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok18 : fits (run 512 a18 10374 (Replay.Compact.unpack 512 10374 16562885085342631782988253322118019500758655476421422194698638388453892072861223338526264735568015461354563410016798287542723369164366372038621316494490052098283470437228608397044750765651797595282193307390806379898144317538908179442813661908161258688283523409181421582216749574986434566227596455787879125377071782845132590665950861918165484495149221231492611642771156771340896466213701172136291266684274806720646759202022573124886585200702582917215200192291529220901252397689890925548662423020953933350657186872159402253981852753438660648571700208733169293354496724231370627194861784792445190139703394542644880830023068335537278093978203571440901941445663114595452556634052524283685890329267845922543976693870875492803947200023615885863280764040539255042915339247702125024401978402214311007830341882520036307198006939607889969994172090544648419616899319411103314420084760409623524768301147676845913985572870903795303101756370090136004711377458840753610717943791710318035079318766415380057107134658009286235704434356036485065057897131027855673028029677923886282006542100608781025844927431867723657736362295485592628503185545970736324842559141318625988188955624354102163382683585184526115813311809692750188169147124117728661949050401886327344813556702627014081585905299340098083680752274244033202260896076613781361300099804971944448599861243867237594181692364531227400968307679934017666632155323627773700050945230866300327080894098428823651910197509656717786459093552513338718352499908005493919939741374740925684345465562448761369960755113063314066242057293920808778008958191262503744076437422757071808846775543779198350249446868195260068787902479264547016973390446377165828166058562289091300868990156474775846693494488415966406442767452234226280966038706820317899214342329100298678017420589942080764674151071514068618111283180896384731278701008310554933951619306413241219032038463932705766042769750972960587196398111120330793534142723995407409267710984553180190125456193666221127000289799677916885588505918120948783900026407755014345202944796980994789641140311408473286106700683080183999683381381848930019876691906384643576369771583276979418940177089731255990152765762457036346322395352159191323215324998387472696626116016816854937187527214535622650442274928255516451656207200420336557454435532406464727284092571910261713609848610863603466115516667459311828049019262206310451904590789881547890916726809911090113436703804951229978343264191400319243521888986088054815928405729711838539682345333858891850367815418685030925043503340153404067114323011600413261543631097457658561593275039736547999790690493139353759879496048856407667905384242205535867541547172445687821)) x18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok19 : fits (run 512 a19 10886 (Replay.Compact.unpack 512 10886 3637249271414371789159209761081733675029851226662188999470340127997472189956776899332750460807884382022454465601198940360984869663866469289058199161851302444736095580551921400247087628292359511890837372004073580254756429909612208784331932375906720935564796405794734306354981230473898548376947873117764935724168634490978441089963652231605315789422722394202467864000739252268965567343889562628972405137497123940008089619559818024121476392593304047593671757750169178286510635417515155832804307573690150551677592444001413102355085447939924181024508800972197964665906482262112091708087368935505230467720082668729348194301958664275050827383005837875869236386612802799374989523388714449216121305024515329100924567776516453639716363687621532697027793611533921227252302884064014362795604059339783907250179343779514170283758011699182154133946308051190853871766020219584482506520173989245543289984288378403013903731226348545095380598482893935888896772156074951269725544180319339265853663407997252578501643371988542579519273744900741887077178107609603470847101734783702247160667846366636472803129188522571140695329424669423906286220275368198780131945331502808645569891528209704983590088749481140158451120031579684074344351528951407840116447812274051132906908613620729526659805360742344910772726457382901220298465363822379938831894209202187816222184884436246372261986486857837160170498350946518984420792234473318113965075865153620658171119518283069588430184964368588569771695149854186004322590528482100465089113835834936919364770694584450047303642753240011679284506417573170477840909293810570763873554965257003169375821819228164483139575649854893474375052014277870926109541639410872268896451453761733116238783080963504400801462255713025371767231542199227243519849769896415562133694966698128152192596011200920584377017897998686561989223254142500668895666934365733641554294230921884073901386017453375697002400797047015939858126679096844800058854989994082729557041943618571013048947824826683135547909391018121502424813314200102567279722779134747023101872707989620562123485527652908921094313526538892834013372156178907347030155549827691625604120119629588583260580050523173529317257780376373192465892277173263846721052907193368156892496117666012814486850045365834297001278564166560719829066479574123563350252123946451734277652334146534785581987144609111833312376924301791560969166871281349294026689037824549618209299994722248798401197727573062712475043922532509274644201756765549174813261697386476022807870998202384251375233008789009548921649786870116440289181489396443413019300153425158958022754426533984350324256244817455686836305872463591989352541426251072143456)) x19 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok20 : fits (run 512 a20 11398 (Replay.Compact.unpack 512 11398 23896493492616383330609700775749040113139254515274406204928118090522288691123088350481618811120295080484067706714566953224540253212408043545539563198826665813932713416040367929284981960676643135731443599855458822647686894202059454564789090246892783508288499182382899303586158591943120909634938907503866062535772399854443819056676936893562287308389480367865611197100894208474010544206291227887599342219545467808944280227541034127216466486672383237566285025879503353419026011028830475620548280518590967292996380308903817519117412764054383444439541696892586819963233557066135164412195808856324995211712088765769465603729023886520133294630178406946143092111513342867737458888538322316016515740078303317458267856349165671808857804440938959747506933013812804930174251876965337523219895509587578018654337180679150989824330420635414466127294815984804776596001644611650710740782224064063796408109905495127667309667933819589769833023911763084083908029148919080532232462056022871832863439894376482705239573348678559886984573548770091119747298040820592561620503627400070081433642566751100079745293128641748042275875451156314966581707629418460984513611360256856175022872861639337833264727469703536440520936547534911516085864822847305900373710494134664698979411851071740446751317529602785328461696362429745684541569180417096087021609724835492575661412399502267751271402773277472299962773456145294894523878745098830937329900315101698178743010186455123079796121074231611000049823396039599993638449328629053383915172287031863668916240607027918944077147802832461480005317785989258917096971514337913454683910911547843472417062199125335519107620779209910069499089155896463418662395765313585112281956337785329863984646190721212608133058541834173600117461362661849451569635859665748084412201698085063723198638432454761419076264909687002290940961702510122546821645123322581379705841728843009121736723226293695100355536887959301411590483967348883951343524713729571073703339496214611679255742144001561116825439920734402068540307392037514673739564425397358005290427530566757983392637140565762342466304580417808605144007207141803781416646559866057516131882890343384687580225306150852007730112150893302404607611297214114913886932183975081011284635194521909408531679800647030150445572333144079746418166921061934837537979021193170295413550997890922135774327766166488545259283763502981963550003621490826879795352163183095684571577103970537842403997495908789199201681736914191653489289295136180143506489670893398373763506926556311315244983511224963000209840184762045377933647559705249337582908271880930522685219126875663147862827306574700708956877429427817283504641613863767327567526128877102455188677321975476191368916)) x20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok21 : fits (run 512 a21 11910 (Replay.Compact.unpack 512 11910 19191653856843733942919685144035175508947596311858552400045154369967633795715241501852166006383754499904588043161897663999625613452507424240173215673615163402672466465163588195800874146695582529991459719795314615136003617749291552163721914840292846179919183082821002773553793758109859634384288357027333417273062024233779547509479943633389715627406661671859463359425557237302376003921560584488018658975803734951674542937448799144314420601038433745502905445734555576828084212869865605744136694219090848369676298581284131389970022077801226420255046359141906326391165115882055006036460885096663402579982614837940901385063211008342929266577735479471381719439092991595622947967585645507345382894084230788634992068357042367227372724307936484152629975473644215890617424701627041139768766662768962934046417289644027244492082872328587028471133245768668205729752259603508758941363761691385849378111903226696757289535372663377270056223416115011231200287150372326198438426713963696423601514071379725732249940488445930546663000972308356035441961497839505611824852850472901071484040803482230022122947001284944619272895736577312679107069046919762585963776765906813462600137351782682482629983833027671386964764659228406894804345032424403740302296831826542099015832642706612880334882367610485556761818085690675097277453154254303793477313779095771198200220141434429281748603496837362654215300802806908511967082578293093969868092488490705666501701113847948009544609152451781447015276933968280014761128739845119433643084902826965618858911705641238974820960666301942249125761331767887717548293826499416887863789598369225752242633301336131622671980356164200906141840325657081623529632695086944013193781959487223106434882087731892267290321604385619640024971816598484339984452758690062999078055384041746518059023809193546086188114386282074194447347954148078764392599159828373600190652809619856124603759004314604060564023532933171151319707037203223924806040517543449911613459952524516023151277190959489362049115219956029227762063499313707608580370867385717447501321145699768338216847061342404508979940161832304368312911059050346154020036218668442630892975461648297445820021162274024244448134459527209075096103104609627247846782248638325689352777197557407866571357028191976332941230867804970893721293445615299909451379322596477683435819476114518797444571064412446665510268222831170062029999178083093838808836934035802408259730221597009644747761443060702757951768314658474436826240948473625928202807954882773354889100105365625796782068862495620058906653242821284445062721341680676745064118450422320001274358375271935667839009667708637385315329605231943607706151781685668430455139224135857)) x21 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok22 : fits (run 512 a22 12422 (Replay.Compact.unpack 512 12422 534963272811588419070180629182895565953505836939473064682079842905541998769362211782256760484227252102316216175286751635662642993640411709039382828912497690005917153009270052698801659266998735662324078710294897344350489726949651628635138618122009150824451803770548962466852271075270708261671821230343001076899750705615183415089213166384880843154084726267962629372883252227104614862639253242446579734978309689025965607396464114988851036998220554139354126457225580297855369158384416396423918705308882321585660282534722329748505313113123406671122129915176555319535151756376391795977711063692501301719424016455847943184710997397070566687330299570813563956124433721053503748571688902090248126593632150682763047596606667304269017153631066306464446689717841820330352707085339360226863204709063034445452102767872985832639290676016099395232569881526527676574542589331365644587607769110471144981644211480900994309577613991421324992635169843012439147587187048076673186233165087021938857251364046561033215166918480210771927991862378960457454903985170535821689720483148080840473852232234640595031808279290079926741817654847579426586172368838322724103991679996911519114938906562399512711697215254322349750152711443663517748571867761241090243457138651852765793626581330511516087408813456626614927393498484245058097667453641177752772676765232536804354924702675280236989647186996180260949353527982246483247110276376716771579661292812649003060764890596592568875314885455318892195249980996483403682224550233471866797416217588959869920094295079275631271335920525413776735023982057988812305254781423163294774946771793384245102721861138995947193391959209523746524442413424243002635186060554805445893525992256346303241348072987333453294952493150410081545862979384002450682386023823000390428544603367556287909307956053447541275156509071274523065397741721205009552166772870265960966538922709827804359362902285315520408878258284018290280280051240974113576287916676942139065780698226209489472951163160313235352940508680590458091578049534479816218504611061240757915821554270717986274836236724299537140999572006885060840563615561710071482327491321558579227569922612791965770123314036908322442484938730252085473162659796460438760458757117806164090122558859641562531849227975219171806390660437402006308753414704917576557553681138698324516047853961293759871884577727633247584122155323121545140444337613955642530001245340190728546306291944695682626282251185202228762594396359300478929674621480765686549486706282082025017830154924119397867859541296183860042211408303828476048324362204758015563246360858302368463302499331174397411911774560331168246374112878382840225950152718946428)) x22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok23 : fits (run 512 a23 12934 (Replay.Compact.unpack 512 12934 844648043420804683590018000323057509018386537548534100860128557587062020113173659876337217835472707238780106712876614739577795617836418769050020692041743467689908729815114443796504608248674717173498460050332701317167502992470300616522059591426502976455051498457636941949310401430647108895735404229735671686028498230023121933265722423890787160856543539095305209671596416627116002168081443817541104394613047716860655710673260889537605718727455490827492464796972958036714182294889907740001456020006776397068540151997930163492672877533839981820927943463598698584321971044902260630364966696556328772449295881625501666228772352175818227539473362253504215111214271595042790725258375641086099539872999820126871927577301836698547893693737332329584797205817957357760095606116625597451428136031668960830957709267566853555224498031823624882531685441991484799383550650562735038401486295001423109767199394717091907418899628611103074240685866703725823248596438421473692384776015579770524598656052239110461596503904814201060818762891712064623242904750526634908224838551587310884593445140195323978278329534874370295374971407744132134728796234594380045518581586282465976644692613400877279668657117457094976690888350209086863932192593587698234701667888884069597498727235891965657690663799955777726250128948910964089192514019094198049367209645113194409427355112810264889916903715230112304019082440728361436059525293106743666949502978211116769601573894740949503398508580589200968273867407868255185293167253077081049850970614967143672616971898530106525538278768941943089484881786258918316103140927389499176045354567340241068724749776625375837091055124431049998698910105333283896398512017283738834152142451052999009085182634412099697045561061995705010706400511746921404394516708006538624789678007925558583705265449146516381606175564453880388317118333121286247401337523781986574755327065395513365909902379823193894424146888372703273154934857251481098447425319668908969675219314153660958224257907116616281378148739976198922168542552599610943138098728815486228206916809954187608115988986966891175175834156707685543437844499315538414621235073874621542061066290126634131581317737755128636149806268066861147245965930584018380000089364100991234734258716588893120333161521714545833212767948195330857385990016473426501167105339270527822562370462304885516625480237240977705198338536798583829399459492137593827858289462018335051306862602364956582769159633699522568883060998004638778258357368556693843113976313385101087779773529766525621213826467493491516942398430556854156959782834602397129160524104591629509958340479901925244386052487444168691888453799462569777118770226666069410124903536935415058117730881941786775514025733592416522859206516184061676)) x23 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok24 : fits (run 512 a24 13446 (Replay.Compact.unpack 512 13446 583116325329070166948574114707108186533947081400223938477819484210094765283260256817526582734775359943757984460256103571554265757822385867150185492664288025516234058551998543731666680579924286386776325638254418768280949474886146841735535514154542708453230136217997770172919659977315850399724844899974253241994484520855501068827139757661607284892841671279651540142438979138055991888601236232662312856261056487030445174332634717373628883732797628657727107742534213288909083928971756772541885425791964102799236119919480946420771825992641180635388610436987678832840357535651349509895193121263284502209627847314459772730693832368609600017329608789053669223444070681978507884614564345587974312858019088435234716605156702879108106852817889352490915339414960929483338205113771545433491725885923701387900764120095702904637294893203881159809798881131324252957070778855212072713136402961490709648474232502090936079553675641928180096315313601468603116929907331741187329505300357821847867458061317697681975145398767653086914996927350926593060272604800129199753103112679733803975848277835179363131451132458960092194611133351547483720261449683606397553936546551960579415563309767423531007435736187274834313897641563029474242994648927148252822635239859568899796951364612916043366004975572376592430395167228047092055577921330890914265958274331857526345179670019215303546387100167940925769350234358378148016671001107757134840271384051695349705243447278371254050095882531574916310953254360919006162279902430441645138918877643351628209442300837149307305441845855470240835384899641243117426563282640063111012072645560105012625479031352609960017344752865009378356167309883524490890339587612750016258739431089493712126037781691972007107902018139705187724511888595831150166373261638549285829776733333997053968313207538274522599022877085995391701047511838797417638136157873960762611024660468178671370962937087928362040067559939716621862932670921621503626202911190646126630305225105740440390204078924387910746450968849674851237868981591782861926965900434194565019783428781446875845836618477222188725707520567092315559104464069781871039008431439243275912041261504218120981737960306419254054678438449840551852569910583743563001392822920862954111665590551125012385018001471731075879129351362183569015398565836300688324376498057892915538902290671649951737743130725214784115684730646716116409735471572262703174700010167656704611749263610090328958344132649992693462844178436325739136511560059601146869991019568806283289782074243907474495172504660266850330147926243998560566233053768157007790689872307305193007122754189469564822961344969265526971645440099451445334411256389646989612106283725132963604276999383158081)) x24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok25 : fits (run 512 a25 13958 (Replay.Compact.unpack 512 13958 61840578533545281999882670022072148700439127139796629444726580564153992541839405888987570908201798323782049687965943114732455730709811821258734820083743975121785514014622375755675653312266851015009859984939903203987770654529300768911165966700903621954898499668580765979557067989824238942896510629107520895349178309565192089635615329170165770993944135323047793730610485558231007151984986578871779505651135233828304960731550988771538442021637033418765887289064271429667090195620619092757566249537004153518929998859121466863511871426347419496782518057838026613153993224590936200293197543849056124905520156653901910691124890336524502982619468301568178775924573332255670957926765709364668158980011663014377304738560067193799417535797380884821583154963075763940817169897244641568311104196396614359103715321414090344902605390315833002279448724796968014372279998752758180248985872840107179738235075203280611624311703116837775919651462901391911216812379116405752313169719519945593039695659529206357283479385354607485991259238346618436624370519763118840796093935935318479283343194431601726035818452489054667368854780488410443631153490553353611253181737862999069680336458340327788876054157238146640238715663153198438522650253893594378670595596673725346819337954835921833489024550646747074780261400143581855144826254845397224610211130576969572817391523271481807800565746587871245959611011309409782184851727692766699098629621863586902173718450582441918156143324607190487724725178716748106880452389920481157200218462415978281094541229809257607303587762653647772596097852574100527976393830145155228736805672574019470412937079353842873231394975178509257921023195645475955631477071897192122944948912745575684028733222397683186464792520004058709078378888399054622653468734746294858152385521430630076691693799596833204607933214702989021202327002591853906437518915228404034256199630912326777489958831564775583476844326778572135940044071414565954902636105672580031429411484418504002471694437139375900860151298994944113881842033433914842765708968511229625192126070319222779336906622344130882046035201208004323299661088298493878464913576744136249536074737120397014683293291683217150575482857426358490376331012198257898640608861965912016920277195417108689740379954258806209984071222345020626457966042494175648643176988200796162270498761168505069101706826318892763024698681486911497860494116620606633909979653778285324686643423521755310907567820878833484791521640797523404986030679764839324111188236136545317265231175346947744185904044278677383209949587213803618456021278468873126398438343953877357337891011092410342030450006189416698249933675546942915345330260214392453588938343588415817788499119180948)) x25 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok26 : fits (run 512 a26 14470 (Replay.Compact.unpack 512 14470 585319806120020804035026044531215866033458876841005113288882774145753558162514535530456373851464407383972652640753603208344875138071551218679178703739033200298780552047118433991575593150529620324731149558197198839697250085364275519883570516463125514964215909507693185406442948248657180917358648405033031615641718424016163638093135845602884246938698950316423974955998066506846747566416062858945513729403877568449101869924147512350575966052154378251813800216194609272420339027621384244735483424520465565435540628428594291015225502205252525765963826288408316843405200377126382439217187569168125988724866185544098902575611231832104270897236063835103396135687256332208780199203810258186708316880229208725169804974253560117041793814601609437825584325659962325477841607961776115868664384237472019011438203863663664643112976540292457970717789185684355637229817145554987749464597559555504684310643342776731792885760317430275205504782836444493292916342607918179373376968984401415300030892295449812688016005090311574030462340680106485310183729730164703082184408177716378794728856288546547568152643849497795809166334653941644118178665567796101729846673465581153598759270652109333440876425816082974314866077947297520338448022075348006142248418639422357482841817659208484592227079140903016427381966328409194073251890962268736166274081276649909261255403901564948666268153983914335904068350244367232350733911573409829945619296089089935416008935580794258520507827769548945319783692361748111756474751820967204036409568487372588920211771315919045588241093204506989545433580328234618353556894771498717414063098284762211700311742896484684860558237856782863793407082093089136213958432841681890038455289139639850962289119485652313655939339457062779985238278256629537306562372821110340702264119729113885680264131080636259014711298886029415355087418159231870520807624955305421007992596260630434287246864816198631909710238154170156952374237023848926638472573073438869752565769476222088954035194657050549735221990489496126430258003469544195064966416226426762053754560574701194442521267316191332407562164248388725105849992210273734580035959863742555148577915021382412477080356860367241646503765728466290509167090983549271226100129002417278615701383479384986345303104014358660836409069736494951210044445087772691776023482105491895784156012649022083926869145290926338908974620926613601017466825264931009248645423012645448799781531607592016624727392020291390383547822849475329021940606978304710453891613850296448813491788565186096322656802927866107850524815882735490826830372235746643014974164920628647067373270554580845627820414181103630136206727049979854506886774493426742549784435877706947782639053942490139917)) x26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok27 : fits (run 512 a27 14982 (Replay.Compact.unpack 512 14982 1089114402237491309581849093474043997456027641154259030374211622070366947812054874589152558460710689635683804236874510926244095525298526769688861020875493126404383401619412103887184674339313887964408088574160726112636742381704490549881914287313245672146821396457113106185770237673402391153929246468885751777762303813096825833187445645379452161443691074806083740578799846581846548724287831298881842486600253794333240361967659569461230873785147417502316716679079639405000880643836621761641879123113395143924498095045326492976371941145260054146832019154483402973791392130960002339642361257497813996181736647593348407070323947483651045981456447032754939950150243891292910590336180494715585532624049580460148891540578120061226275460128171429046157537100218266392560014243876726096775907753564983766932106138185903528829060988087584574779421617754393136343912974279669778324411717843345577083204183140933852533977514323873460750559186033290822305586616148882314963482971544984923807101789954704506768163161578904215876156981349771650360104688894952028444775191889517630892983233178913730294678468814011221393847964509349360651308015253815239996863708547556062137354030693653415511792264857605265159876459567386343687216166976403663016357951243551269854114495952772128937168034068888289760588916829181719963680050427505906551290688453985968833111933733068537672149275710996555821761157118331264956986943753153369138416926545247227970934398534637704507414712977761248027640923557555681846993549951390263904242003376781359274583127136777949031792668466701447289694941575884555595300833416236305877016386693002065139076050595691328718829340503970363142114922944131594345325443675590204783466028548189484352271190991164046802258453864396991293279562745139669441117855929921677056711203951841765987779981333000012555166750262353684687735731518467102346832590370740325478826390495995522258768234019990178261720885613500418425020164089681365558938821149604602668096055310843187937489783869289968483331832246665431507418653083704845001062610162327312929382883397531723227966482972337886749875761980328873121963452081000532972995031403701865241731788698968478635994275257680782416922658088202043572623921016629719563598464328112666763540764153625502572610037069476866316454602419006623823372169207088468157800608124149102803012039541949621352751829115017858435104811068616254367018762072856759487251321654334309993638423504463585583783648684946843357879282016502444467092133981033457057801471366407709991185396419751205764137928357369662595915319153669524029379258098522752234975367298350368260002611550713043969678423941241576164020334337761300152290483643793482474860054654435521116453029889051760)) x27 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok28 : fits (run 512 a28 15494 (Replay.Compact.unpack 512 15494 18781534676362303667297602966436541227192017343210342248187664920132679060441905828778145692197750805835432779522020245949059593732958245181953495611411898886244905166353570605974562753181997109169896690910485172508905030987991088571420004758567810625035907234543238036742479066100395761391592538796100044921615721705317174677742660182229826655432712132583937803257410688069673894289398639639387784926307051735906849168576624966621787063765886140432261704630483417414452108862984818470542834784525849497418916564632889700384993340374348310451213012786830584795061316402383956424452306077586756330488618445566263690493905408409541125746812603958681302153121080591718237940880687559730663177472723493825583348505979946741275291752117336540112132467967433857986680101880991281798190610100680901836202235312951319768109552887462823894999343991577468795526623412759303632001294598625866031737691804640613268578663622439350325191534235759038243015264671464646868148612766780796797652279937452871493358552410394825117232025497999132505582905223898176588742845550266884835870105684837306281262886362721741242612160713092596755497647213122581996485368104877241636071909568819675221044313211685394537397131984784134677234276575419322512302077290938122795910003055111413144861313439967003994823410142075901714250723190695020782471485140643439182246696714877154394373008863556066766368806195415737036311649947614616432014523204309032026131087629957913111557125386176317124443306541152488060067319605645385393589180314861061415895883672850337799013741525113054061455816908272804096086303002886447668067422442554309510812797202880641335968177946854762371751903139815966278170813305731220014563516514203701950590081354083303037042731026636851400032799887332888479911694231807191747891523786640479097064878861866258959539700150357449789652900258586500681970359964798207312114063048047286104852254972949090871917293817582526530415074127336083598869412699697856832878596303586212335470657072388608880030456334293637123637488894787304972826688756674303481713826204209140559927811365109484411697375927015980369512871484154726324880794665255501324572623246594461234724832243275547751878146548518008196380655470973842897631104399751745813790056479772000746195261641879344731500940712103934163091504070911881578489991459187637450628914306069877689444756543776434245777411359372534570306356941171707563143634118631117349082228396891231158650015284212480120005795682837559384596421736978283295455419948070499691240144872342461730377578077605113664815868126558212984851603459429732378224472182974173553692543731126887547851686285261819201764310444604637623551421436850940270229346249725304829835571002590)) x28 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok29 : fits (run 512 a29 16006 (Replay.Compact.unpack 512 16006 23638720922195976199450373347054600135689488332937062350101800653602956419409073640765171792082688947064913600657542457059709845950427783458161920948673641919286481252790444596739059528706021331257261271366778131414516784703166399847284000913241376886266128916600855065937070457090523746062859538244748292641691812929162245085722718433332857590039915204479360562131145987579241568298846993599406156871726591084744512263427180357636249693684945325286338989021690191425665581456676729151706919901503026407339051846980315950006402426695818624388513057049606889854570037810152362266464271891242979580080297384750848193817894041323229969679463915593720774200381145346630352257384435153340030944635048083336035327882367400145920082773529176004722781784426765310209069841266708060208059877083078143588701920016977561395181176209646227661458008014332129297045342343012830839964022021121134801653029977905417521929600725285972881993877187042544762864545630740679156603455685986053466864575111773184759685874956035203937151289673999370087538413345019744349434532529126005720172018599877759332847493795756500290469518043621577879190269663697836412270304785303326057811318958329190780432940879879418229644070674700215070416902797936600033744716012922973859216981159569943585215034784069341192787664681128615549032854746203719106794830847306748996857154760167553440181260838989955057096885606205034490509681272966872316652209261595401605060489746468975226256130445114097956023872701559497996679815855797840922295512041254231643176890155109368959424000151840718011741691669748546083335906883310319544899660913333829279059996052640331884549492298443170800111501703655647973905722034958144308015663703331298572155175165597571165245132701886631628188335806199131807932617508253672665890207661303945487677413644837437931689417617676145069606224808623140270869499059199245385354033741336294639281581610720433112982475631109976890602577935112614785434738909052602324454318582487651893899405023827546111094774329541814746924046709193143110804872412604639135505637579280329459491805786588981148311764870167917794409293354497812045410705582722062998505374888280269564138129039658340188086251729339254847253552268323230331504366528882213624857724581292124369956643474200627224888780499827314468438296741695730242882951080310862707086924919764170049436481416834607415862449533133206409930945656759987964350719559745246919331445446171530279686163806169812958923703775999279666842103504566565438195467439029858473265925559382782552600539367811404808537351722650534851542315137023624788762997226170649390680522072079463797266645320774548433576564028811058597936729033095890434224428883979810169474273313472546666573776815611802861861)) x29 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok30 : fits (run 512 a30 16518 (Replay.Compact.unpack 512 16518 444549868984700296656079724721513870649816425626701352896176948423335437614450524516322043275205853171214943050361758176851543069227969047978276104476784482571726936089306887505257612386563575902796317308899976146490550840704959418660892870041286346643732660487808415238206428836881875498815273258157183156320578763729044344693550047057234635234721391650342451714408775496201386693095030429831685257825282813912054986042249593595211702143512086141896662243441110834098355951096685092977787554118737909033233225249736242485367075571518491563352586565156297975153014395484099536263884342765911564387025180343739548863669311529931484390152518446325513797446094497892302349769751208738152764219822070373077042281054931413879273994219881509290427590756270332598016239292939403631421230374473919191538761503575015088512518053272301457521142549799915093579502236190009253064585278572499840915945024074854782387520015988905083538119889221937057756601017893932347620095297425338792518603853630719798330789175964145285067167536116934861754379292356248277280962076633503881547410635603735823109643460550283138923695650674678222428750872793562556184713065080705029374929554531937335244234415415684024094958548127266522175939677192601579458993835436291509022756902347489153842122327946390700266985242559087897357387826068550703563153452643377920511175096444496155927283594066002747272909413248397580670761444709081244231821155078442625032632084422848156084187342544452160611869632678741407898919447675233391399356319521594259145471454570571671403335820252000666178303677633678819775128730340240844504203737180449776650874674615558570023947164621134788413489419111661862119212563807927853000366794090210712226145125347557841658976865490510183946764228700505405295746509391663770610033896170498484616625626012525558284712905545439407482578518221903939458733060625543084773280626785669637535093219161046158006430556152271005571132345948225919904774822367922364216971495149136122028310033836824324676252100893606678734120403260708051869737636520649872163171542488234418089871398250355731972856540440874120891469849986476064707936579785077187429965295008904090700665075236361677281792140880162618062505327533092472163523111664134409864592555910913462558227620719727257149545061734720000601504792288349933131688514687997485436456883835979228021916899898831291208903604534105078242983738832468955643665510014135964761645983866207914445634454693788915915126815178650797920992467774395956237904910451899952071553633145546876372627621214301503509975737889287488173800654774365072074240420372724096029829277919437633011663852699920107031201546468899424278004143680254006957444464)) x30 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok31 : fits (run 512 a31 17030 (Replay.Compact.unpack 512 17030 22793496167557731459369594234936240754860905882021252546321763482611740898585968183817790709153605326583952298685220086521407746108735410036093034165186399417199934922015055591915281480361684859953975969374744921935777520681054822858287335754369699159676302324457309686498959608886470326736695160383016312641541736355690412292120612589979305792898897439565695861918939056048826405951345280954224761085184964189827163075938213524963932108272642103039913238855162236968659287991441285834830356594850151379679050060580450028613517852754927331742145258644335829087795872440523560187410541433677102501015964784412813744998161982605320841150155504740905053022257712766361903900726078770043314672386996632239518507416343299118263029722859860822233540148229707701359951231614105593521669866964977644855626062472478963314469950252464857761840272356557551277340889465834330406005516401997959348149303695867947008948998422898664246343134437762943689807526648328471046614610235145908172166018003721023605616451743892868321438032224509172088270201675781364976611081489887238822980352788392415106030791452241781561073872061928007394923577000060553875635368374399618440768786360919538499436124591774928520201006231528583036509132825826163986666423859570300684821053469323527424560021060438962108793157493247128556686514948083981333557271087930287154917648894606209240419561296534183528235477199272370389383675373932173870219462035839283096937719235130279051869362133836251703758691394995513475432389094413302403782802562080359205678353862469628698062925779229748307776237469768813831518390002418841493962951740349355748147456774049589441328188877502997531777106112209446009684416603765092462963276302854880211328214883078237049483100981106597300834002933940954636852949074548099417184450395174352653286732708387070657720105124416209475611314716846903940303149487625134759233061211174907333327946655118821744822511491264812317229095759867433356512728154371952484570688081480255752579599837841668531438141501798848063217645424419157105118054977608557051845448976132438404709490376643852855535926146881598922149737901196249136848210425538544201752878961268251907384689260907194595437886420740391973155691093469138750118471522412526679041117829059615181098767689180828537151169940814677254790985511698625654288068410466640790312089351040129459605337684947299391448509951609074109671344583102143205067368647684886737143458184988646460816439582693786651597800650473201274440423736852436023217593372584772147084743364952321859589864527112458458172790162353501130557511125590169625005017031292950758921734101407584231333197093389836494509811111346137232847499845335176451528)) x31 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok32 : fits (run 512 a32 17542 (Replay.Compact.unpack 512 17542 217257242840385071258218201547244091581615840237278455456509087112386417240448414951655075806903286236055283912901335256647038037008347055111039634169988628232795324730441466694047714745677641291306229796392569138087661089121818656577010733017549049359555096694668294307244000970687789315851133632609229784875885865746581533269364555801743400167683837816628601191609282910992030967367765627784859860453129486814799684562177207562451105099281936610843730602403101148909475521905040528798622022212680026988759148902093634566311398456588696689957168295872645314117229967017145659993344890745260628800458318378730204373219223154167452246520171484599240778941211353032437796575642110464429010249291281140026264097205002542956553506335775905903611186974391598112511197736620016960475801382654490947850886103891144168211571428848188419667337342792419968178469718900893010770581686449151844431541652776159993331092558208042685614928971409663511276172209771836748969946100811668963875030917955778090236286430340475617158680879551441902564014136078651546014805585956852488827683222231252498972554182596485117867490513000042633539787362590892784961608111748608596170330108643438906522262238005061543070483686210378384846608237362287433897708361861028596838081740504085759159655075535965966292994082115763432000459707473203906295934686193381576683910297636964843267444251271188291459181276091944713293643768220812169570678839955117236260864205392292888463334346993503326118636244760614081100982430293860699350793667448651018426896993025924809455638931814833758317087986139811065072481874914216474260177627741217596718812532700899685249594256028169616818639492513399089696223200890874535757245703680597652576752221169177282966698783801332469206486376421672810584659250174301779942904345630202704941166792907246637043907977855254093199905206661510682942009254362894931893554194378063952765784700303910554528751189240258931195157209621815627827041130837966651846318840187563488453087060082118782876984778886685672011033940403640116854462642937924062587539199287337979813452950146471267322614200332775930589753004922484700584684412608321413609470793306744879134951772591154338925935265990383177536701173228536526386147465167683828953494034784176245289924800667957500889780637584125351458465895744140352418844959368371942694186878251559434047239980378979344707085869516054451700427487357412154390427506029960165217579161181168540563365816806607014157924984415613717298016879524191978584416624953459203063589268672056100481142899036218839302914318604822024257612618789564251648433462953099287355887053228448575719366197825991248120704713387061399373358750417250555447937486773442492263058358923597582438545)) x32 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok33 : fits (run 512 a33 18054 (Replay.Compact.unpack 512 18054 13996833954907213303899844656526655502896110724023591363698900176311766231794508315301193872023221726614206925815141448903700140171719865236885798995562158834513807184453241970927294989556596379645723934749838711951442275438756335297968886602426307461867733989316020214528381512112209495936535945168486264072554635039991198132678362573674597859214590929219992364113138689425088076078729664982708421174584733111577823167413240489937284138843387429378035834672619478505865717443701353129010770410811264905151649414884177594691736319321389322255885841431955079255530906243596708399398312192809965905959366978092269976905223293928673206368410192379769292677596095938037255636935019548123890633262365195754815601843981511697823258942293649494514659198228314473761903127477335207713115824296180736127885149690300168117864840881490161260182073999121442316769698091908771417396151796174363899911052224087023672261766674186192141589614224794621963411872819611447225325852334438531444150589766613853485228601537996156918387941427964202392585753758437907092975090217559505706796432744792992251946080032006984083477048938961989823407158040352262945842570700895367478262594801713351410591220423654650784862737644543428330577431054172747771506131543363081094679573553146352972964982984998505068551091666747130832785000945577050739906233321256799875779103131963133662156229175269943572682376941917471990267413452112618357852746518066451495274535175467169857198337948625647326277395637109323348674528303742071226453392327501787537611685746391556602954213325796164892816479726455675836692213598253376091894879209276373580358526943154019603583493610020919831779906886730302201298625253474306814454999090607416643443054306317066104720869687649236394490239826864117047484484154359195724069863554277353726147851282474546967635325758539268887865515130525576120744829009363953749026952759692460367437030005359798410086653015252638809889341595834811009947149970217664787388064414635684238662254862242104404434825191578224047626236725385204071245531277401927138482232028286284828764095239311678263383789464604569575668203020217000849531801969610545806906787420414526093111804130942048973051984766918967580026946411654043002269026431529730383711310894754407878187700673837249521800092953456733279399041800691676800347475570738342679060847816044368131016870861053204572010575743354535485121150889789547516277519298100724008827145268454986067944569254244097680178609284468878589003177398444633788824018493149921671112888771863708871961474524491140192040663320330259167916316380664660572833544196281591372043006871607774683812488479480337585869507508426757804456188086247541158937753884167054093139514632099048872254901817)) x33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok34 : fits (run 512 a34 18566 (Replay.Compact.unpack 512 18566 27016042716502095342138942394739570163482311889083089422795710154539323376695415355221149574520435330384044660692736638492735732723983227021742946740454767948030986630200732571727986845618384998364157020342653787148182531338111779062633543537939462737785726843641758773758026501203074722603220084757095276946283708464424669727231914586306541463309338886227582364711561713550031123342373216841401127456424977303209657919760155762409952982291980042647705707353736625433303504617064174858554505541389993149938406351720964637395814676507609942253528533752984720063685136742920574556413033714962921413188519986461180465532831895688790246076622391909182962628440038485587296334467344856461193231111437600542880344514218368597983419625192590464547848516767897423307163976989591382177187252049791897154160077068613754534988111304347455044184493193430596620939297618466908628889733840038769689855488641121214206975459489970085973407221424546939383794119038804321196425184324727508344922092419393000671538035968225891452315204549987577522295506375646516834406599634527484852632759713930579419932574899528868751555445455800823889541962202756400640291614359844447652268987847308133357448409104626860469677226344198799690719077443328349756365888932057420442389959614600425344118041375210808235633898206888487826310525831182573913675876893781948304002067238478539445710314924947753085478069112022067186771413077752801153004416109200380942038288944877045405572123499275609238030273366932339181960122233394141469712193148352535269923196838436809357520233335253753589807039803304265288191382901802505457522548675988001436290895976479436962987281147157171899814215791404458542921364902281614132355403213981713190294188316980430982076125044276091608219042944904850465651857924643332709242431607770896801747218569784901832610628756394542833987303800714276491814788707748673200776038926099072142625100512391179779760165837109165904917738533078325917313981414272431338486844649033359076748455702709821528528540333446094370014528877128212933370853201446491567540414681853103799441936935575568301308206500788247801758329936004010423922493862833806251672294828256469336737530649697254068809010875110848576390041377592342942462151971204621571536212275064643299973906040356400778875929846948926585260909725029253238624716711051441802041378290824927184227685687930457102143595731462464890002584179385297804718559222580870381649942061383341753989874933124442229560400943354725554211597987945969521850813157824201356453265543176724715547645335056919439075854137791786504261900461030730968406207319156451162918878101446921151984872514912927853700495237843266560215089608165149093662958265452564939999743645176049332772001647338949481797563769737499442764)) x34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok35 : fits (run 512 a35 19078 (Replay.Compact.unpack 512 19078 451583735318606354286356068796296333954676757805667794999887199801973568640640319896321941255033944568691090130821217031832724988145387666045498137024714432007177367339469405752982289174845916788519692104326958338531586690867854382540098364507788300772800844893398431313543995023779853588510942690582931345116692846981464953897288528309183231705944533592820946716867106809829271734798687795001137521648230892143609926827704599168488052149581791957532684146352504187977848522864492067316763294716151208204952175477404739022253302091160636455119123488864579893570488334761875655144239634797087752590329736704083800284066272311505047961968067374776198901818201136061687594018398339720857038117354148333812664358725760117549776110787396976897948528659594630373697119867566182643998299740637214932523631928106801616349629444540508081094486763466926524017654278336560226908534213665477384423810768196928238226574758313019731967115796149227442139832790855061188436108988150378039650421691843281654746153170294594673646736185077352036548512639806128283340678503734934743860221452269335656775043906269569583972299972422042901581713565008079233266550222556705035684313976443133001144087024272130421261214388950919568639393157156418424688654133414630800751111371445683099335452000868152868629764042615047022590359106224931470232889102973041414419647867753794638779126448244919123311344511475341007649356626985436358062371594618356443836371197124920902381969566310203671245639378241862033052628391532351710975746612809638685224953314812321526404391448496820351458646035519140405839352118962367584727214925976636464168090792905115048775610189020386998794859988618620592322901164459097256290301678600525535019320375254156619870852195455369666109793728456858388070791591357178421746051427130485312270199068501268122759236222080047546856264099799187882855026195263446946658641154030578652940478012760226157510033092132636786248493622664035834674952199116671460500577733368313497564412636770007166844907645730238546881187266355180474477340254793835436208421020293657637736125563976135313745284320405187995241470188224685977073992200804254631592378264339472863653555673426277500734968047367748824908093016979321889649867803997411003532178372806816156219733843821372966493789455990821312029599685692345246477247492862412462913542359424603977696950985226847183375367158632909470381814777578482497660966893780972876173867265964374415315542970093032812074010279426505840755823121835193682611719192966375054565296006357090367643226982925639130361940570161417062585578642684080318193678999604433278480047354747060115587822192951998897451272344453550918172725233742542711683958753105089386801518627372061224329288849194841462017356)) x35 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok36 : fits (run 512 a36 19590 (Replay.Compact.unpack 512 19590 29256444351279301126986841032000050524033429708082888420868236994023683887706773697233289950684959044034158003762635994177429182736627578299651634796640699138855608887900603791161116808109944442479297247629340816901211215830338335989903865792428202337037201429956517420482975275920676374672803263836199800510320543909535828130172844493302092251807099092183335332108976994379814047187511196013465256206932601386724278355795814391957965696349917932116649777987777430365542783491403892905311041566437909202934526171099990466828739939705316689168972533874734269051957755933595628505079872684550127674036721212717067406663079138775262851929700294299962217542123206625648877071765271480467460146673918714926746109210874109949934110924721555643204577306083032664355750543423327248414790953757396308700449883369165623604403135110448741438050779230480256130882960746760163127545757774519988306444124213854594880791560506411237572346302950350699495182562893799784586927475087537973370774258685073241518919654660126849703485688056874870240692092976942675079057658509974438896226056568887574176452635791411609752155187918141541844986845642028698286874920606703674905878325262732809338706624017846398410490295132802442097127959849268306649030720198674901059475200926938431233792568504122352492175506718367134003773064915757997837775491486364104779399772220144433168207821437976857781096799705977899619308874760674254687740895658908703067322107895378101760972520134611751780303992189817063091764393622369632837744102991828575720578471197446937715972649217338177691098751890630472823578153980818034564237513944205867753801250005148905669775352900273780705548088416573363320085254536552749575911016777393597363351649004421851446080294747474130630767679858434488901727953026872401491277050837919419364896328091697744937311140628237199272894172865953488132701195153388799373247558662281846040356834930030737742396033376448292784954551616036832397457205305580092472776382072870261682943856139957838002186855723639157795716920306905995831983471832391674039895883751811319089136197128320374440567511610540191727641026365766954839434697756426796829657960105913549406155188051630334503193322427843155751371952635895489977118096208471124584707066778696667939289660516741545046991984494007923475108366095035278152888533831779522994830206725768802761701572462696169019398049864247075133863193364815171689143261647467596688027209816982059781229420114110975771163054769349901928784135621649336483529526490905572394022476220243796799313010372550357312669814254287983508926758222754827710977359162259917402875630267224261854937007654181552731135121191223143270795911454501396747255166274485)) x36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok37 : fits (run 512 a37 20102 (Replay.Compact.unpack 512 20102 20921723081171288856941907693835925390349639223085768539556047812227501055245252611255686556713085404330493078740580349947255059628212035018311749464855294900951776738161665296700386156468923727738842501288809412166110644548733156309218741607039623499055681056017219874384258452710507150587871041324805117344912494057154270125347840167151965314755119832964690998376200152465366548035924523111686489347895627693391618921717095236578755520475546699719694216407522785685954263093960068811860750758270255311796977799893259993897114906416677058084540252936583780227457328469970850014071137134807913651638084898257214811934833878454577812838764665037771390908983276335671038297161184585046357952218082861652335536727404986058801130282416785689046569734406003449114320497984340587433460053067597552212655478713875209986598300349132386780292106764353522638970923348713962585750695472616278567969574469689159136722500701905426930099369319145984368233771484653944698838608306983651949636171404867233881354961017440681005363214474050828035038709887665914232941304328675571986011523221124719301451118032270008497383087447945978622259161340963019552569429081183053422889323771605396270320384738291071752171169432880226831600840373987735604713517221587266211608010715509183132565314522436361215833386058091235632714426043197310243825562969411332556068558239253860193837609187509890845710683272174119814102933289422418875999920743869440165555260820768522628622111998434228999919925591117699317273080192534900399652685290601726244116245188046114938318450264162647011869105250210955548914873614382293421444310827613510638580032154534017234696998969017368173994032139304337321525553111694044295491247961210469967016168742056543197595211729729604742345522364482040935243433274769758890560735722775567505529131355931810132449350224274587270922197875838954365759588631336488788168911514403017764881793563641960444320033958673286093393819181170763671776842567211417456863456730959859888250601536146079272462679953458748513013360089553650821645617496291589592188218718736726101047479306216171410679613862024857748620921385817625616502443090727805398004479995403773653324647574259654116934644673254272722606492088523503533708406321196972267816376094580693097606234409347254409374324732947629747776506055212805724853548675515904666252475249875803389190097722339513940388896938985724803751852796013334286202149879690764960392388321162151315560073241040924512149231781803177320786804068875769917692778483181201725923754320269913232531193509685482388335164441853458820331334675328477306537252809315677206502040417658165858784129651275849363470592698537356515732697724570210209995508160396)) x37 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok38 : fits (run 512 a38 20614 (Replay.Compact.unpack 512 20614 19213338258079928287797000530582241365828781176884495486414059434882936024103665233593468480767678656735362348509548377373794623431609516368733107610211429179383228677070358872772265985683808560279959808210809857038256752467874611746832907070655882828359980735407858376452845682756434476658949464144280794388794896406400260964702229742163598622261208468002570399283752361431328292788854059232646332143529932059251414460052988173172582960173311033002697939707645601438392762072810886612305265474617926930399695461644682590073721362987469626975945135942893841646647395894134974500221656792363459047955210395629058612985418182777422965951219041618601653678748298834508705114700685757451005981468900532341065903681614007460955118493468364067340707927216571888004773828337431392815057583507282896385461993383398193236189429685064904041661297162965986139813195622388595765546346980955971410860423412928114189231275757703471197241117306461186151928791479639521862298774442522459407509646406561399817688084387761202040539749454932534730932160030503585636150595250556043441685591665330644092032114857590047241806386108208591079485273612390662246477557747330910549378175719098975022342656203545743228514807400977856131731658980574730602004649518252678880698022160923602164209393933161225372370349892377465326855104704917046653532396194083787344806261700858333295190438371375589469900036391613947057787146292449682713245977526780198189325063133677685528397145178562981963267913655062153549420690062797931318758880341960635378777447155130214641595064742583113001173233938345661866466108713626516724887742588264732414546882970248058936217615586089797480076985309492734104894596158386939983251673778761637385284366878798058522488447599907321942521231313145093658510773536356436641853272387161513222791539696391885382624601304418488418997477532237418325836699584429510591518204990624039880111405918162706767718955104346101269247371629240564657449744452081935170849950832402417324500780926591134516626424974117849356459408087094342065111984656065003804237282637858183227312266216435264553638708642288233870343580400973479810980569020271149985695506551766056944158896450931347591374251411439612152445544484753633582578120387738681617733589939776911817526419546758684707022601812466742671747792724042876019757932103512728313923317957308831464638637829483173459979768836405258403437026181361913967685983210500553085640788670906093667929419428939470194602219520033026303764706401017767279391971326962311972322073823963410254396471811169666910103684330416875076985527350666103356777831660958816526235452919400958418422136375910851049872564540065080173130202096496908307708)) x38 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok39 : fits (run 512 a39 21126 (Replay.Compact.unpack 512 21126 18579686357588237653357966620938510984528614881434421508193035125170691423973614963358423450646270612402781823651268953354489973752396509231736478915258323206723329843699569426065878756506317862027927551709741094578046662135071606824830028903331639427919816559899132511438689703251378576801833402533283905182177110818714567601281476817134419208378295695067730519052484793839968587009965732938795541884307746441016155167940437867926916065518249285235490008197855910310697612951895625405442940748345233372898817245206785433430379671130767949626419621912466055806387278187157250440162874809107809186523589311161295680970215595632094700574568469401458532251216499075869473660625121459356172620439585977936746496486822498827403862328110880463277628078387820020217398352392910669646793949862305411009195090388396881311722583139825973453497773504248881015826136675912610154564943576644750198818944963722078708277962522439410069322212237610576896103131750322127325179873503796155777831846247895270807589731171216680879201330966020323673975989518725638853551792443401863508370885426354372230527748362593811527684062140578343119159815729354037174062311464209438356119706961686584142903719024725618616404191145625890224424120133806931945025616413683364746047314260097740220083315321058016683995874457762243440955562332087527987207306028558766986279824652971881063143079196092659477257412107351208901864138015388937120044982984852742257358319881796782475294530805465151766547853657607255389391566142781906792173146444145494521496026437558940306200451082235799349737652569347015631029813883908753203182099449667038430647307035797187029388729414222061597965208227881961170647655537004229233617448484174330694320508754473413226662053143914722392627885181327206108868993677330904078874885724751757941698239235118485604317816415706553085255755336588924714417554530339002836517400282642090134320150963611078619721627997992606698376804574354549493850595200201590535657853597464053821869616668764883633812293326378700164730538631132186039191510381586616551474111838416590199944496027366482326957864584349422811063754883005968046823266591866824989674167476430604779233294140773282123812943210157961706264253987070820787497703872343422887357691547914960029992409274369970968727197685824339639677481350494467371936516876693214217513500697847477997382680135241815089826044179489092058677149619472726109570041421774061010532824259648695543991527433824613976059790382347665660886402462488770656220716883730312860869752018074484769203925615119293324406115390997581047275308172409770533162451317006337511707720680378283672038943659380009031269348621114796651458825333097655046240)) x39 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok40 : fits (run 512 a40 21638 (Replay.Compact.unpack 512 21638 5069774618039075750924504496882055658717714680881961536155637209945202569608763624709189656630706273653645894066543769100342934985899681019338653549141898653011910323724675578182190564541554968409974492637787365367441176030783632080647271443139119180259553783981709518145837268580053976172757942002521817956366466563121494475690070819854051362958320051295037470810351160957716706328601558242204931775360549587264991924042931229026073069928021548581491879480242699003672780693132661098468894564677176041712152148472865131490880423608739902899814252099078642270793474857619332379138294327947098832943538221437437909518949513246639392755100981905632448125598131145914062204110291692995291879455075279349821601068288544070457746888372589016290938812496896021343668340708287543594867050039629905353817178407618056797030291721147698444550554470056944993213809933835132630673478120456807570873828072669238398504061004505840741549156903275977435734452092982904024857775969993139505035170718489372799659516131097333365505962831301911094817260096954993539865659072725642073177668875878972712294434971094181821628294468246089114475942767299311754572481459402767116305225991415242035648537365485049979136608849039959371302904004075376864689978790653509528949729417050222164800942590879880385912883407213892127608718796734629619443976325814635000859704491360334995028456633273124437699257217078608233728813401963748291563227395302194935786140067203086531071515474266242803542618311732034706384836313947548228511769397703970012648524999854746157215304763144632747085250246225001387736684223829005519035099280480118881139014914397184150272273289091286888977930578264932560533959494651197882102819608761186381921984633517382249543350484326566425086292760065412125335995773779842171894356442105457878769246076357207647269811928276818979719461374480098949076758954608805744094008192620421405323191200266076166023478992395564348944169701236936651409525370333727118848018752762350520656089087374512624728461021547479806778085568213743304710790323702535425644484312384178506830214126841131380460778688217618431234552285209319979195873153416113330561568320736952531318979741011047661481817557686047705849379781270893313599135147734227538142206006892455071303098980762532564803991778062170645332209169562284824208715302557184761311974437641845705687363841736648907910552947952321762804520074697064698997819010134910244623812452259526064228099240913724487867530041719347062637583018542893705154128364033504542572622536218942840858875312645293416465782228427241535405511400978545076673408213996226267941655563692948185975881662124286931593166258981050287464293294967754733)) x40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok41 : fits (run 512 a41 22150 (Replay.Compact.unpack 512 22150 20942464795867991631581664892688701291276136273960126854458231601105068429697597159010276331879413442717577223291624315011963471075633118716358265637031400115835525369942934803188121308438799333935294400566518329609595685353528210921115770215613105964578150248359950628965754042299902835799943080740152348473034957417824872554906525209944830612359505666330115213183205389177276136291153250538328695802343404900763860683404870004771981895684821321280119553949023121589622931641137326879750973037891024290025057242710497042252034692602352213776014860412063424399306298916575207366960502561890418289287565790079195534260595054638078620382442383532148227376753035617509595913635633597506517400236292511449377716419351376599001385876855899924374866318880736955810491397428371927690019005959091793310816309866957137897891214760887332950655694224698896943768455359328609177785584082568748759161376030248817163675298927547862123845279039396186992980481882283188578574258096323345346930637983604558306571778794705123203389013428590064935295644203119747437698642773669701830051850335250175279810364889452990841926322854630460784121358865087724700685078022359952687680936340277207075066416471674163003679322265238715264678778058512612810787013609676774353564146165777094186565545756641014552281065251223253443961030047464101113524820720368728777668335185550570043260218313196119757559834911851183239945156282623645642764458846880054209987270089812661291475895069225504740713474534651668697134981353996734627650426704055529998534759371635129814668259210875999826599358967662405196350321104418509525764883638755659693397494725838337114184357906564270560008102256491563889818033072002410943435621559854870620100794752419158122861189048753369975548630500132675080467956680667285202784602502387882927112893913972089345907014550988843608620624981811476233305771690800433838439095728823183379352671669703235259745640473147096324534194390047979033922289385282708090238583969947658274754701147780744267380281636848602856169732766239595479577597745463827594846436750143705975551640473217925941077701305266735123274890266484131404652197975022191054751734902837141763577931377577128104886691696799625728724191523459185724709116296037716602701831769747102452550240627440504865456318794621996785388193718912561276316476402837913599938337381323008257401378748160261626241159084084438073578799428456948537892162879054780246314543352426104740326271015027571206069637542384868273429888688365544083911805836121432164202528535969080778840676488117779821014375824829160817989949908284196569187310523126308612729475503278232956928811210533459348553522039964948770320652341024)) x41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok42 : fits (run 512 a42 22662 (Replay.Compact.unpack 512 22662 401999426384468855065394228152875877920806780945955464636648339468707799004457637453062914654502097321316101513555882833674059273683462508335566357012430822941205549161386743713485386229817220176750607981552961293590914280976103941564691111681070405367140651116962377469371533089467984244862319171892577809783956544249376873079384180035127545097764551083680714330856581521332933257809024832856631356287601142733497036591537660450052309614412982836721058696116149876016725475612765895376118509817337020395311344206130518393813844113853495779341697247462685486911348987511464223300594371744779768818914480709478974586350209892309065781741705352556602266276536759376832614963836209447269201690695879396737948889497128541328991629991511404397409664131821391453968582868989297781745614581304939528090093057833127755980148467674039557731825627000015915321827115400562093976366419833861063508559785171123977302132302657309588210994920764423012918964612350050819752458190949214537930755275909745700025108555496684594479319322175828964212691763129321065837721060338705926921673942967228050795913968346848727306113692653356377544283595790695667378474586679699299184716130233594732205068656423281671952175092011649059181257852090037258541880061206004162520489134229540809633027302655129008745464196580726167367713010456550574701653975875577508746751575300625334792914931915561291878583862346400526739715474038149652256857912259374223519911128924388367648796602994445044913354614255048631280675129866144441785645631805779456103593170776780629847781432766326757483610284209742358302319268872120494022381479358730271477813509628231084823506090107990644250370422063442948854985988304801144593745954334059612034262750067460824546400398173819092708475262397953443928822206730140030278790010451107869365815865370317935324290331488333481269975874105577835304245138470034804243274847267362097715421661613507964565964014265557790034623331330611392145996196540937896533687679266379269552356727661046727215890197514555052748254036836541678237202591320102744313756375577215732239048729234073024601261131092831153070906707860403538937302656745658277043965379996069658578577001955578035874498395864223652021401549049808427970152493128535489108294487849981708315887070250329307268713290592268878002971191013727400872143726364466912504772604745781230718889011561291522610756665132891578689696695477242735191392715506569580696538054840944901016275287807347853310037185204360816283218905133592234518576712107907103025978674222874163264348421387657040538578789588394548455923338591811012435033760866501581820573593275550965169893693787946793858269681833032985284403365)) x42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok43 : fits (run 512 a43 23174 (Replay.Compact.unpack 512 23174 662062955287483134479719556836547617414160946827368452843662151611057062623112837157020615650186248971866044656604794205570950107550769941835869376256720265081584306245054761244923804158044159187739830956058794782159556238485436122226549799168621506726290749939268425721044951312364320411939910136783999822869650701195315761570305604774226901061994595379463577075709999351183389026619664894522367545037329539991713781301009657194759736878418561432121252219487336347655752591926424019576912560187892355380638140983935002679008887324788158639565816183412938625463290727695634955733304126588948985699833246582957786847339441422619674901678913910698737488488361937342041362442611348128274991619689816286467453343051125580195534843427485937084445958390476734222076433136165607697313152783872519742281686895901862921362200432477501958499593858062958927104638324845004783339090449626828961834156505193035871990481937547509549513431840379628467152575043993392918392562104178964419356091275536065282523477993045220445679769328107388277977657770107575340969165212914908835090588170726110651159613875874294486292914570754498697493981213327366507358510832635861797830342464696024104010112009928632477706697185037137295144801798592636918826077144067334132246878553085364875432394752214021197936843999840127417754545815070439653963149031465331553056905501566559116284641734970675061047954328866113614736019479466714928149362597471897164606892504451235662474802693327902177338781593998035487308480651129305463261915595483933021275026025194240533478695129422915948523724699535482482158795507331729110711972306239929776265343204108634593603148968826607229053467664926978852271539700054784593445096006228959568404653392065178971815824611616885612371014283324542615613076355967464986385384635236120422271624874720733122417273623748267721448117696084604382033090208138323065311917410728321721177476829043440860457343740130886514431571549984132620168750971286430067313787364110605757064188807520528950220679743255555541495239841065690900108445522381184332548303905307078051668787733792756228015999287436902327941225706324077147242765485985648525975710492906408342615182582821979149232245192479359132265506334860263386004006921022190660037495124758897393304379615923888070143624626146430135565355738013726533882422888650638005354521992783997833185936480122249681444277431900770762010821549564486304014177016452136572321132437028825560363529384638507495548613869550525813041167253728665129186966953390942353145996484988498507608966560551423307593111253367360915561768708506974329295561568286558327419244313191491021438824406270622602684333006191844870805442427779466473830485021)) x43 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok44 : fits (run 512 a44 23686 (Replay.Compact.unpack 512 23686 1023351635591925767494919319039418828113283086296160220417834494735006670864365810121195312109413227234122081836715513087515098295543310179259931448641518171062728828462281051445200006637800769772165266484237969330704099823443468077896561899379511006757734906912519444066506862023417037311276706270919860845782306278821580561212604061885842864165499352599066626464081165687962531992441405474059737157217325481705762842251002480207175018346810281198893422905908268995217500058337723827968177986276042353973834551281306281597321170701635700044957409044486977994211277652647579073411189383628880635043004661628182050386797226292752627013089031762094945671307111294763898198959024846933173975621920603179064387675082997590642543347707869634570383020964007380544527674752070517186154997310046284436426528237182274540468772630507030523217098779157606551796645607185393135206035004007380465777191356762823063375491098873756701206425705617818420744928041032412196277249740884393299572729444145788205675882160619850531485383558022296580854425711596665335789010232648623560892428118699889370412675577190511598606812571960934068039055279471378998865327913378582314542442925834169675791192522355462534307831868115602599824157263364163461720711255116272552537775840577432323196512114904164876907795342438289544125085206247472298131809295126531246124243446520306903382384403835292929295412013334436376090735732332280562053815652959595012301759918925973109815018017318298150495074729942209327641899279845669813485699887044021093972340261197965214222939341500771550427105766508313768796727319513377133111409930675465441992173964611582531210194518667731827207629642755554084584664397134037245470332499592814215594028184658996867824164151807325231199570968585386940194097843564572873858298594160111575301508835769634372039961579871138542069914320586102706204963442677951633809438393013279185315960409151473808696326611773600534934121298985614697324598788584331390817433464049707904514077027392588010325356713493576533970226139207643734916614974155551267350105793761168365343543284323778074185813736682109503668871010687040173689398505756999032477640435726416443238907213796445641268385121376792874042262981653049264491657755880058250608256674128531352747994948891978042988306583260732376792578145908855411297669139835570153471057965287756651622353571647115542424009185244016718714301185188669610943808898080716482780965586996176837073880702257612886880947589617893106875028894629990982673449199763680798465873875883394102368734354713157634301093176076534563047403829242193416034814126839341687834817348193719666232312711853045635779555381034826050152196177477852539118301891188426759966266287864143973484674587190937384734322993586204820)) x44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok45 : fits (run 512 a45 24198 (Replay.Compact.unpack 512 24198 890830442885161605212220295832474649271428569245337041755798523519995423033171101762019044242382755408030411923477779382580060809528989375008098713951215208659121964703424655287566700958689251551230946256447667655826879908779118095721315655639694622186509291297948376901775711928367307615444679603987373730265422270143498560528880461393706654874164232911727303230666729973866285889776697605209076561344377009759060630004384659198390234662302678214274595098720556098343125170608665921421691873139231403451120821595848258247328821786332243766961137247333538153408436762907128510171513002813920962611525581971853242618952098220808419896943939482475934541438540360322572293708043273884317431662751695718709898895778603009047655895990391858337252744693536521676238614745370473094392401462517977527312170994659126610609548335406081763910664661273251003450281313928062975836039404034601715111465194405044729490375362464078804873557548550891530389803215975606130917411800372436621893228296457133503683037015202451541115026822129400764286565494335777520402164668680400425527829986704963364668776136361764064929827010812854584937048808353051279683943252813407345022361328457380799078454573236975065262865822808286928888183555744967595074916967703469067730838062704808470271672506711617016565497944286406455118669607722585458162759671794202733075144356213868844867364787345652121907456995085746760802327924532984512344118248059159997795326696002863062217629686249071787949904018981613379997732826871637110742132580816925150074179858142041743734211405907449135469153259827130323623914075104985013371458434926532231521255150081421629746306061731358982667884097166200864582563923842409067115852762020986478523977177846029448409591018741248389746118663321456694270714623981297182734120787344376670206510983161104878661919588376846531110336178927042934226030816554309390107152274146964388161796103971237282221205667138284420772282867970695329660434551820383991214731282315881899604522845348350433162006662042406289907505015529590704917166703771338184025946407471150840487794649554478800128815384558397335501029391295688371839125985597577202763735495548822978094573342403553962706835859778637315157184309385691543784899612969043549191626885995662795872106724579694825552374315180580365116783017256541671794218036470751987491230152907272195740339380808769776257372401407973421117474768670727241847937244918466710680641413957456393634036327256299989134022741848082168753355775141621852660671283802402751099338869286509994195452911689242418925381303860773947972323933900217747236491959685063562200112127276873822726083480123153934726061678479132574940905818874702824454627046016861042149482825233600921)) x45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok46 : fits (run 512 a46 24710 (Replay.Compact.unpack 512 24710 21364445234382813448192953608536209867508169386025725516698989854797051859360914465534102350714343360023192582973832326159567144272169554079869417236694221007940975817963932693950971712748300127445305733322873617233141798821556628304379395946659107910239604670535463466515566589779883723758456179370048058510195971010461427418550835441873022315894724877204157949058417052788466537993189694979102505579165834074672321610286134524192339062566632493997204610299766260714157690097116040569859971413222301808995566518179420520266230440316772168321569418252485993215629396648423277790136466681651492012502355921195317342081437142163518328398345826788186132305838454238870972838242451724904940962824178173322857660759555033058523848661750957715843030996971764777716745970854126106536180983328905031321974992797874723731277672492054991555882807515097252443332622953264174133291028826208264169601370796195419058058349552305199669189641854608469127860979052473409201771787186854232813421110920343148636596066785661996222369539945008581965941653708813876758836555796420879923255268487119429861887574733566368275672140779530912837351775519342628839083675339294306960907697923911280687835265220647959790120036895938616240167596637011796018294449936444515972945514063817073983667558661937794306366165322554049899878700590191679889151075447529003458268733422611140264784004801958086192313466099167094597789761174693245362203462882485403701269425269025180088195909680293517706050942660380234111714023947209101157013608637546630583565556880374762474496608678601424229418215886530747351324882614229279246194189397873442135704652870133493131159543726516323745254764900782024481526106182322012119912826584258599591961161618635763034386868076324749841503626840443686654406728563181577819309766714857219787602466736607124014839379561525953476241881575605658467001097680431052437342531252180462159591513132310937060552270252866107683128920646083885055632069445019825403555562096177825908670475356800259867289418183246662634152253656691125301191129773079389384475804373866996404606071385595926624552913363517226917712143969260833209162043309592773084434336603162278545293075006537815272461688367745315529654062582237495818326134860977389809277136599926772510898664967783375244779282282820635885765342314096440553723882527355996571100127642007855643000204183965852647469240575171696316973518285410866841250223096278466752207357369414997465686528122827061999218144142266481466421319837012341641267258135906366631714230762126726730607216077219796172286119896428275219111849226883756432435519538558353713626326538240416991252903740804911251582925413800469540600731521226503780803019139545450136457974387436)) x46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok47 : fits (run 512 a47 25222 (Replay.Compact.unpack 512 25222 34819950039254148661269379555744824229362193126046782581701503336795156394400829021612067469622528100543008303984424640111705503185862486107552373053191052279227698254988897274786073205459384430674828904594335068055530184105334949262598928820334004062983768181103824633532798995564024188392350763207845553723333143128023435672627747039494554560431978075016092337384605505222460396065513722535091081178195748397232657354668819002793599433731806138280429158332028710079299374592946514636590644700792915474965758795693288012229766283552552189971269639286961501876019823610097150989377136586265320721832762616790141849403193077723634894702112300275580973951217502308179623385038543123190878584765114848579328010236615518035370669610628632945454275294048762709633497723381672644348726199025471560528768026661725898323927119770617927291629770483114656392158539576183416992944973081262052032337154755325346459729489974279833128430608989395722874353491944650731218508173238563075289165423100018241489711261581636349051424645563643622229176163539013232795839838543938365670912416390898198658659808927668855057044957332489558533817728826616398609005687533052727144409471498736492196312576385796928820611440054325292972000630313000488954767941035055042464423270620819831030668797123969953686032315106957563361481573357224859176055807208551573906335685191181824655519685006860132997572203946107124767370811970462004699090918296420687542618055772332552331550653293570169353162082423447381861745764481250100399657967869318627060546480635074209775679691361003497777009761112044074365952254345564905221915674379442524853912206294392870969967902560121939068506800307793409466259445148992779178381683225720186198329483591591437669558517119065174223551215067862986664519989538543585750868799799409569262798811375037754846429301451673874177643741291384848119580754075698679659948270948662000973086248401100307899922920760868634919471436927286962282529349063128246596754375715873917118601089369293652005954826253874708103469966378127040622688319370510668028363523676565049411128176778883094236725921822122929342277157431739258079229286375811027672246427398698464126158702225619174289030188127432872445794788519652691718981799686342208706773599922298263792772902525854998827512552343673005202150168398261736153161329398099999808503774973335480468721060215929945091031184450952248650087481758417467949202116189918942340745359484483098013728350066557587679395132120338406542478267617134281406951627136935076106724956266359069201293264535477390163589580225081729061646001826581506957469280819780598142218584060642981535097371265653584856357141293301478619694106215892334431695577566562742187782408321290488712206333407832841916117)) x47 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok48 : fits (run 512 a48 25734 (Replay.Compact.unpack 512 25734 28320117633731243300386299844695153946858816365005921164589904258843415020673803292335132429367134943509626198128285795355467811015579571812146368039725640623753296173506234978953229939067814444566673792554169402164364987447339649167095107338376098001163362917485428286819264213749625361577969944185577989958310524243316876101973510658107289492582575061564837258273951584901107087705454374505531075475717349870972547624503490789536983830724530261397112357370886941820036220149998649487354331363750947358689304416968008843442709534730354425932576826052183075625826200881446208612791258013000586529105823387927410668368631852634428194814119409373010589892249499698095131212866083257855345444846447508685550497058081157605488717044379293224202392418592608581190202669667098384752857667345134524213118074493265249851262774411118056575578589465843199245128219549462363121272378282843780955817499686536505505097354371611998601209033193331543245419813957350218139671771444964122762483828447854957196516453041773318113527630114393673332780435013307363852518067747715598554054220153471023538325281631470418372792059832500107838345109925890949928236340271612087558011610032372468326184926718305844439394191165172374951278849723472315938499168770118913918875198394923710981372811789926800250237583172911984879949269306325702736425227327190462353122346864866538838457085089343942968325029064282064779106541264236133047663095365782958852680035693935690118773387079501131817745821138467482510323275613515691339632868907253283444414362572341622462720137592230517231155138508102153423014126211270353352077130315373240566599032086229921873929562466026602770914748292536386995840180051574309221487811449992772554882129078721714567167480067956949052744206937024104691615791087082155821398425932694046627294218693546138358750961141858738335680250239643634881580745109929313989796093865777571960053080764993685746829328014442342174765947428676760410479907951074451309509201822153870385742782601499764277292532506961048057660790618822406385283828364255156931733441762122491284369965987140837262379641149577119820273870673485934502331942126892721554095863166524445984325141082959091533875416890266535194771297098006157384912023463813628344128140085219337108250512557081593189542410860965348452571767143265071090520361014823282382883374574912593543697982958200653124266427176630390965960325305589663916305989415591570480742622263851625409004544546044869992717460026741811990280322006557522849178488145470547937478102069326655268448837169564466510634093511271542024797346677256545017077752065529952690818074202526514618570088379065166707177544401888118820228307356808414015430346435124795586385223601289850730817669796177)) x48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok49 : fits (run 512 a49 26246 (Replay.Compact.unpack 512 26246 426872029391972898953143307068185576613248051768442057659675808677570832056356268802776748927480879890718070675700061100264841114590024744502318491103162645559657155011427572724791181948711337739063924948711735883775559803214472443375865554001547997473341271961968642249841648595264028543764666775206674363851615740532847321265671230242837235009024724647948048852898802191819609829452538840945162218305695175843001918668697690446774273150517295483732580909962543638471893005469053150698700162605226128444688040972781160589191517079199859971939239419535120879751856540349605068818211786286728993033480289020690474553394228721358455116668276804858736778354120318513150455539002526134897255133124976450061061057758036852831808233586129361514318670023264164340327813486208570123781025776384093550364109117054245016075869357049302353919151642293479906689777803011863963148401451140052244452509011969748008045297412534137774108685920038238142499546527191188452165442635093789295186723312151737811000301768591931413356808181325372321565463910256513983068915338567118456932355381255860659770040836693220316802658552037001459631225606161110073238003308913387661245497715198735972964202170829457982764843387191889210670144366835804802163647361681749006168450425579671844770446463044967385706531806739919464326331383872683877993412278077000086584161460505784336005401572886675235982015149440890724999455664579479324508443941361932872876572225736027833782337282230065521880733924252667284352684892687879079895085769169232691333302638798084822762697571697267281579300469661845005976996258820968845494665171433507793813142138524242584300102002906274297100660793759481150431208301366165909800740890206145257746104022407999120910536535130891807980012725311893417948367163313750335538748180818601516702266336826579579272332179746415649021593933656374265020868709617302506829274867106303991970066787250919082088177224995190520886258663152885744427779371091801543265977881029813127465070530604960288991772113550888043823068028310236196114296349893662021352120826273507951766155365447782000773896734387507325416583008585309328072150890837436040610322647490969114244026630252968656441362929973197641079185522640022527488893504488394190284902662867523014827798745442976734791891379293572055224882402979942991578909496438853508477921022025520297671837245056783086808866259532136288092995063132837263638364696348237933763478971510797747506722676957995125155728759671516699875173302090865749308929072143685881728691443101606018521291245964057456255202143860536136557440093116911267265373215781165436633038593105308250006960221768163822855304654091079512578432330274675183564849976342174297822473823803412792)) x49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok50 : fits (run 512 a50 26758 (Replay.Compact.unpack 512 26758 550294167055400731843026532394960592377154955205053263617861517736707616442650083294391823323995706856623515641205343064050685188617616148841462983422360439143026847020343179306704883977858660441545302019852761024624352134329531855242592925277816790724244892340390871349797370444447333486767244342977024723743366476369227169548936731438905218815043437084056938073342066054861517926278524856249944244442011749713518914291147520942593622508691038923161240038754499957509222686991532185293820874278408350237297103762996175935245670217438465416176625669570571074854891614111036428310054491155101635092255496728039709019825787392231517807639431260873630893809976828947121216830925994880738886081027377887584762046284966897496859251641378739989451572599284576302406251146970052353692546254593196525418416254739011334092738614645610714041711630486686773150801126367838418439138426704471535043675790505985637426503341479495966589810864172077280538565297321543812674340696486986223037651255213706877936925263628497393616511790614814848783757521815614508558851372645865184503438847657077645613627329118632997615609198821676507219928006276812072229406449345386795320897429901773287404509056523699070549148950900926362378567787517326374155027957395945633226253788086662483471864914705608213754165247800245770583976624953521641073371376730929242590630411403091621788559546317029916856676046969859047024129421465565958259765648901371818966117490651415035008870825135930792705857634396769827461911471927713123800123679098264877629226417709416677130584881670029406411859682884467357666386055062406254696373569304639594288136777660533727991141144582572025894199314636681021091134199362065864327051203515469513771131065261796742594776043098216347494721013565666253196117263932726101687049797998161152099578295902089975918689366205982807913439265561472458267489020432767145120399068101356736140555058570333089721780822947645945128259343216755529410849221391548316812661261356124835775524118933287582416872550572475482894974270623320552107358245719850289185633508151200478356288066095787703403698546779823642235683269948345509872462894420675183484859778919296648873469763621912694891781867650561717614860552133579222483341876066037725283887249772881629112944461926074264694609653750597203734390118068154623781619609564712660066950395478167834813442893629762412309543400649465670467952069021350010985170618950328068147874328300793298153765055773220731321163674551865305622583046165420109398735241393703341748944720584654772834491480822320924676850918401964925574999271507531431556526836156746631842263494563045872231864981546016793327075291574343482940597855754127633)) x50 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok51 : fits (run 512 a51 27270 (Replay.Compact.unpack 512 27270 507967694111457509572283921747990538696465964894451004382430839404395844821345434809369180784646107722211826090586759397344223006303847015062138286206474906206271680057516623986657500015791264432270638852458710644724644538603782276973265207018810104066864027890428300713989042764521154994799651836810592161335161210903910741964238585273313649090235484611213357743980316362955911986772447304095136573304218051383704111752929688588218658738507529698315131593598366324519519132738233085916791765330562836331952497031585452427844557885850133268769051154445394566046443393333129361337912731860461727176967991461604010803401216459678300671870338398695391320935554531533619805250378628043400264654196238315981775883885063724239939391975698491039330188450892270102673862547810995886145410947563497349459747953696991084524646244429197311566735206834943593498507779766042387112413733846944814410807522718198890202850121428950722477481281842671385262648000763467093650627022345009845488489058785728862323758626428967723928811231377111044389460047515137531385850884587894060636896853185530420974051171636515600118621383169992992358332312526370712316057288349925034048355640445465499085900051085693145165021533358543029773583207300643052650576732823582164398310482920067523096398144691520001587910192622745356228974157586873039404026686595756290129046237694945215440920604593535741121113781063789336033557890652825284152676913177799123040129093279198927429332454162080953174694258711371406914783139772688514006057168983497511227582859451668811017386781048344384703669093049072551084606547054336155155878861600681622524163653984248664332070704074072981400155067079133368359531649180631928695406369308717022035195449530737238709864455565998536983888734632086554145437119224897431041953415678841931546686189199155358998709809830122575259441784734765180393702018483895526307498216040031950722882616600928531157181789226771690378417017455984731088691493468481556411852642631047504649455759204990492418645193248031935651934280623090874035207388618232122828656320777257021430811148596403931903618105692346829323697903634963470663410400197086576561817369132983686078359401234103144401472753354369228776766369229447497940733355214227210531645430711823059837268012176112033869394341227481398488168774536021346922094358024532320121981076394408197976675855763096173794882919488277725246508382763669722727885198034769184972497860271685564816777533855662718974981814611294545821292653601297531511284827118938041156162376342964265257104023546598375911711389028320092256194728213041234190900805328704498600388702420889879596965065100318030591312336372768364926061837956606630719262905)) x51 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok52 : fits (run 512 a52 27782 (Replay.Compact.unpack 512 27782 223343709124966167407706072312829338531494876729513444426919166346005245884127378330591069622969308568133650890217508623590841045081045630236748089938515502917061504770625809719317036087923547733623905215074507705199989472599274137812449382641204661889947105358952894012091049474281880100104883428955349578888388445269259210146480754130451245395361323808176970720877350488837791219812190435422048572066006495955842597718963981043038586334655572343481652349093581171150334456495392953558563710452716036700840632664414637768465871351149238841592380385619739404503333280495140699831595072779567590001134858648889386718556565779594150572153574229724356583487871805588237699470514343782828498482941340393471994443986356083028031027144416038579374785631243641818609791668363903339251370428914686204796203628628945258738285011624151074992189762974681113974027093821712935818166270085668932169805907148709692318879462770267714986711291304627111606570253579430830363315570531358865041234727912788952169749685099888688241154106391578245846417197419402054270180879213560466441001294372679238599075153957363472659618027700544418797086695298647165622770731751720712527484547279229422973706248313130945682753051449822404131105602816132881950519394854464544067242150294521295145291950516418011252668432100028464758593308228809234641149021619559250166910375211291839246167353785947593069922858406976620556613447992644222059784535199410836631010829693282930582576277202204162743723507513148376974776469626558474500854933945007344114155018251370604184739573007526318202649733512450653603421621910994425129344408408672290098743168326570068222097103189007954820980056671158534507421762927454898924720902848062519652839778230719475599634332180757687747061261609312822981815472324499299856938031471623542804233699028506939460613467902804341818378979627356890906495429273433370810545759746591539817079252981076889221183751141360473584989553545883122261938621962931656802023863990363677896678535417470675213683289090423051562975083861908425746544830435023350459985924426003029504355761295563992023112429745989709160724946417517507430658198331896347511864302243321039821812308179280562820415773048606014862507599866099249403500059062672551006721839980727438170515472899841862166963673145124019667340441218268900696905515659444895351206789065575655563628307749520366925889745984850974423124274717188438836484462576342821055795306341151814708922060227082288825716419833192319813323846765087793622642219652404142239295745094872582196100158588874501835410508426718292310921447141206562775666631042319211906312289791181123442395450614918203071932624279555718532035936299602139988429277630492)) x52 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok53 : fits (run 512 a53 28294 (Replay.Compact.unpack 512 28294 808468790281151829575829452407978025242013466255289705071727429743679245689013833676163205578979826065984607634127818799006667934977720331970209186477944482198204603919938143109395340970744133973943469338105900113312300310781711139539845996573871331374090372928433397206319387169538393033406458238559173199177673534525812904561790872635434187023484135424440825597638748443625320525697050262915581632839601364871492357490408261440772941073491661112675439554042700509018643047397572136104500390561205105432354638132929342604559827312902541718206047381761953066754498093745078366110717383022882319708052409826626973343450717892389004644698312899536807479475113223773315694875335808146963253084488675630765932856973722639414547108875499044359101893992258256547362137791040648395626519859108853613799922320288041693751476860668729917295950729853973176613910016398596978059354697516718323934328190296542364099771165442580158320787724458534567108341601183120291589990368075377960432811618962900605656910801610884240280966419129304477699995503573656192180584206755362933703337749800452943173465615853880677435914624780061506823051172032562733916748636269577327951206060387790754591372329021230291604645600414075444265264300434492717546037074863737370835972462051967849087801556444234834981293409664266108551531931691730350962414835504812023754119956781523958052857769406696269707048247498536000579035392849864323445515647629384695406427742692294996906257741655764134058039252525166147560440769225422737758472472223757428470141639588033478580016887459624044532401245940849602673986671006068032365516096711188550775534694414509374937617878316519443617261470712749173315634555647866933620360372286216063243109461776688929714343181642247549403264824633358843123019031854464882982341380335820010408434716406661723051086827186560817334717876248285340809806314824005398276310541846133526360866316649910216901008624692771250149070638371218547495452826151063309623438746750571047665302226319063835050762716406255079760200625947170070690727371398017121021380944724985181592786945832670868754802793170121141299997581217008909830366741645062053375221073875953722222266665734771884057781674700791792798318878239120145699609267882569288528382846046406579109544854332636240634380480402601887477231698658984190468631271636832318599699127703974127684032877426907724091315263043924432606502203490857453880397890999868598772510811196729109320125970495984369608495065745931844879089912513048956666934054255744516047851206660413787078630632395822207102400026237570091592001654936574675711690684744850523297112387860474440662914375314188009640712824338069206033562909400974288089753998552287402619563104719228034245826429)) x53 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok54 : fits (run 512 a54 28806 (Replay.Compact.unpack 512 28806 1012952408908899646969586145969096398168772039505905371202483609397539500688040682206579263720085475733515621183779508375462082611539101404861148838336080629054092984086087160810768167006767689693622398907431878812045360124345943328787039394081131451141579145168033663495713973225608754965769212450387973221183150246700503394341133446186202436759058944681664026686781809323666303182628258049976857133928479432608490326002018283442461176906369253086243741216870797291984790128306901598431351046773803164073602640079451018317902902857888194692180754692767596726019040835441943054435345441732703545351085865234485562908172510086940767513729890245396194939020554761431734984324428813540715467617156418127060364592112935059230347053046980686727333602746788305634698274594731249250730355177012280189153942401115236026628181380790032822615282555825847983252180509501459886163610543283554758809391073457277802506176054676028774164410088856211789879255411293049181246378745272139160615827235865055998565117502311842088787052717644829976156569976462987047676737332102493087685321506025753144042616762995169250526859432720806644585468544645815292387167794168112641641487601798121997551479542149845326838723099497784432391875273562858179671699347921737927438697604505232802961238181175091736247069104203382099323930095520316885458823993159620490638653149506090087809421668230135955602681206946192288875044129657832018684869177378026705247441699016579219816457367560893428185342463079779728500516086899436400603134601976117702733368980955397008415634164587314276510781553181598387001874358331662330737192981042498879471173946805549867533783215035245749808795638137716543660512339156396205049815064240575716657871923519532730871411887241754013996042764631973212604714930672416429832260836726884450423103109974785316758993018058580284370092970781733925636924814087035470892453259595183309404433086607064257214441891588071053363584560112418212101379720000134527544171784289793726283676988439554617174645216783752042059264727342789104465126314329394479713934352031515960362316572631435513596910941923798429091653848272106296917724352397564270780510848611694430994752104467795123582127314904009310623498560345468936635866153379235748087548710110936004065183323707814010429648187512055874146243110699747786129350102752920439221640652601292027004992984090878230031732673505104349951957129553654544166759597443847625053045041935557250639972077616173500482135916912071736783360766700552224465206321599220312757382388984087720546426998339656670169056887760572634213029820279939800199605535124373160340383805644365100380736549661490522660055751624327843377463532295951364411815554416849609906196508)) x54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok55 : fits (run 512 a55 29318 (Replay.Compact.unpack 512 29318 20151557634775416016846004223340619599175001043916071880786605445112453899844138215805928535951349701788027335873407070294488959778298806032588059125135794349837122159882962831563158858966748153610618917144021922652024139627181760369835551489549246824341271045389404739263017763613199563459242130439511776222399620027458244765412274604138603433908767862935084603596102927658132462081595301460674274052314671856398935564744345226707203308867825392585452885612362312755812082388928483005704525479947335020895942084713567323120439504315584782127824485001099798434997272445234600852718041744240242989582070984796360822978315316111397582095268153803182108684593005181558038190785787980367353239424919413704974633372028333995315263826225314110652592299071979227182505896563632056375666483834932701256241564286731925873182816241991856805699003350177101381671268878281990284389565953976996114514553571823068897064704320834484668711593917824920285281827696182169349496957766777703338050108152112547240001364895761108356519833807067596583224480685919024000102715775181846885643425691619664730121493519065294253427741042003126710649957443012732165458248920351569031298989378396056395708006135070482444653057058797632545659700290067604917281534612726142672319399485047496591346919621892334589291445121462639195926161015888297296779757815171057985469319555665247214467533832595298519924989706242083793486266048791819212529085233644208695234905544082490052649343059699152485254802420436739545236610173200415687651322142106186613479935260876098417647504964100657076332387749066360776265341651990272225893178494309383076704111822503874135666940163421502452178269572065678021105801390825996451240036846448197114358469212628170638462241158148575195383057575810726400843208356341768876215034158241046017806758722454487760547562007835415662165973875939536509292137085072655130727517208322207742427671930215703869942562011890648576855249713105953552615343280710601811076866452722082937712394994132155405096135891489586450196917121799201885975651515487476357998879328621352396786318165756337550947594599727211745724601214914949831751428607438527322519731322341830909898087514095800199010986173059156538792920276465025106936057597494301154827954897043433439405231141854565563573088852262730442940742674214119029593320316473677222985945219032798580949343982019198838292221311740683678568571929736901629641885197294760596673822562163449197609465101779231937318806001716746233399413878317729300614076029919905575940812495240381363606784361924807499001170596350232019056937200533581565171748345699053897531467051987915886272835899382562646453075969739878372523328722417851254334569719492547597628186244)) x55 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok56 : fits (run 512 a56 29830 (Replay.Compact.unpack 512 29830 786774620774775073143344403706213660111576562897204604255510491787760258036436309200836160429995515025708469296804337983295565312863522476294071453460902303361632255601193736223039882285218509122530408412783987005025793904370667983073618316237819486327164832179470092202257452258967182816333008214211350702717138336122925668400311439239565020242388627283306467433061020577999824572565937467148088163980721190361311503978077103169443788438844895408705684743377535203581871769654564289489473314719471980697092164461514629869912342884528895288888661212639433356132160525160211240460289799366195005463994140448768989219456711118541092509953122577649503300720477749630086741520557374516068530676080801520607105196714865849601026630160165263888567832356131388398662590865136726164999121487923639257668541093194143673600529387364487031266989579948160868709295226049957463133064657425938296833023237270608527453697621391348953260694161266643899678100562057732950688069933241779142374508245600971875448471675856281324125347146571982729309893887236579819317109727872043083141024797842943086476757138430074369772413388275607267711505835784464617518213359807789054370224523761327693977466687783697965794313545603068999563849743703359822489931543629825928180201600319128607299473536897979139692540256083117624373110247525941646681852966190132440767440660748043934718079830579464756938249007022378373408915786357461828705159288283067853666170858670120330998060003714917250522183903625992773901517620300419582120874352245968926850955728239564869557743339444862893649168218361213164050942211710486216074608538385125230668841859909288159641656477512513194921434032572129190266690105856727910201700490575254428274918300440905218935814444400585596112627398489807844655296564263603006853486215791373546695224269272097558503070055658231024401486680077092493091801795953365747266693910881730809243845726713873221330817703458784297555975538094360130067293422563347534823247322783454600629989399497254363313101354641439458473000927528253228044886036734853695308776579205675507178322103275249820625281537620631164223045978207801470450171776052546290238573100288082187067640897648155471613775417523393269014661702690337639362244910585391301592278076709536360221516889985380235795972712807086094417234678083661129351983971922156707570834237921435165415262305309225101400019186718498040143678928857824237738388441772968385649393567741297258908526803072373605353062718567142359662858786161647713964595487806288038562796026311367969903421356355281746702115095747096273965014210554851229552303982141527468214204176057974799429783929993424827326414158902279940423839866161202050219087125881562628607185540)) x56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok57 : fits (run 512 a57 30342 (Replay.Compact.unpack 512 30342 591351498479168922524925440412710682068553170151930728821398174361046006762737911345710348260383272934653974960216858658022525678997790788299822068684779599045861005808033432771827574327281485047807112271270666905903611141355572486270597527084890510552138330668597781283559117487980822486551330166506470645415652503185177275113012459076732785497411615634675084042358347557333406797512669067558567855328423430804933046772081848949957169994180392423850799919063458950657708621371366727495184767738444187334513860241776151729912819219420345210970346286267105152074373644313739027134656070806847669130566305734053508769393705627846128557458575244312737310286306692665586073675803708679530454812833549663981007778396693509055813128069391203729086385459781040112028074674665163190715924277696183123891597618388790238604478867338366820054306940052445621056217093673552095167740504411696844704343985834223094353934015751865117707087595497852294709213041016116463339947632302107680595140215103312844555270937880936606821533705846682220226878650624540281649617520200623340517896534306894404151073427605630698607427697707649125035360123245264509159821851861158724374318728586479316707995433897737405249940605452363511729030618234409501126513197284119283133171481884882511289426049511616686251768763170881626994846936005217924183667094409101545118131046244854773874599443347000113713527069715784715153105775115218050419472858376794773439159396110342470004546018852683758245530837902040076842003533090980440452309150826570298968535310677872129875549552721023258173248446907878744192115505712684481571659580115676062983374811797730505406949648126004672489502206446389130085286573913667835227294891004261058041535271215386365181525510914621005031698217286397658279784017302013205270460520148236364466142780581329914386846272411146609655899476791183860872653907864276472409236059232160583872490016746842017622932735129483016690914996180334165593391140648055828218354517521135939501808308408228014140055589990222402382868042069599416278147648184268115963379432412916498923737367950543874886825172114490052037976076776908805679242691924470758705238375309794848789640149697018738859616970922134350908413166327526972093371264197907550283368364207407507424011943989223160667937549503246166393010289645977157447704282363157088629062306618258677714531686584982279312017634711568808467289916693072478470479520888063562199543407305467872192549276025336225179467002266520376128381733993003812870230202095291220591056564586338018737833131491082491145758436680800229952665969984990922858738027649058554922406730251786361978484071391410496375486863253562967149588137808368105)) x57 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok58 : fits (run 512 a58 30854 (Replay.Compact.unpack 512 30854 723186120671593760830155002635879375999763096603704668040040156283209514065669737796078606036701567165453012405821877102752301037912125771126779175673891686854466690421423671666786836200744657933082505654878780592975831250349872838696605414338963513366036715480038119157033332552798638139929202889773756923572875505104289708913218875848426300092412905932389012033728182477673471559194087417216422857654356797121991353018693501341324879396587437863946793298480822584702136553948914425937381674296444728872156616675572170057422344769077170070678312402196658315036913333110812674386103134494581928594916428534640274983804208864415612084606319018085980124349570546532713172105064858222376790166111258940607518773299408139950207918947507598307656849463729819232619039531798765100569742690754044350503281640210415664902152487328041516898241217946505082135453164747764971993300808792847895558375548979371663928211570905941415799686213553998524697162017181230283594701938026340047908614230598912930885003008804239365515498715848351493428767793043491885777517491970066080234740199116163989247209252047380931487076661276238255436898558907019510044919292664653923928094532812558131452410248080647678648165838522714637699087582872438568035127382701346688079793462593788055300586306868509802155524711226126620864512035851603120321316329103534831711813621340693740597799643582653048224629814832610942476383348539604109041062648817111181229709995741432228414039590948731556475604738193715472115880300507953930034939799737462718720837677526769265717826765225737007425920245348906065051505603024245846995132933099780799926254287937930034884678241305896902554931009951318411949865791342116539867853676423832781584599813465948687970061540408230234564805747037671875298864602524236914809414576296678164585636186590146535099505820396855480882452408157307789941599875229990872972725039563653751896618694335965564253785214590531604992179876440543076634264421069119401069643517223484467697613656369106770777640857460289851125893679071566979173662502216093886492217470553298373678803444591713308267187684637865908476860530472025053360236422297885569003742135149082213617373222024662027712556835314081243107648289409570485354404227039557373820015345907847425491584063365789923504945288935032813777780044492017648093298800505934667831927542781838110146037317885782104432906876176313443227818112582116968378271458144368327818037014123378616871315958627297703551494509676333313828658192666789155957941201405399786947679568724291748861822077437087456885119454244244072927620182954827294258580406150499593678021313715990009807715061584909151459032606658970596396033452235557928582087938122846524)) x58 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok59 : fits (run 512 a59 31366 (Replay.Compact.unpack 512 31366 138620400866706293321410581262908192044757142766011374837245375720199387283799563061677602452113156366391894810537349825926755641416743796297726251751211770544099108355277281555205152486304193231515647466275033689604677108813795856502194393421227528894060110730155577652857533490267064185863947750697596927019338480396207117577371025462790559440101967025598790911480835990997948225263824229372744398246732015534380365584049721795630785302904505068720148492103035733065643823785328865627160801916217580113852738375991358798688578066493075405140347339725767599160271216803214918676511520856179211697916693061334474655117709498637195381831164111705749789095076591293501085834124241628156406400248811757198184591735164358476159529804794819804604059492667203225557498806754706498791398485527979912757321590095666227181919227183044637637880329005604274406802682287510004218159579462660169191986306484583182981878361007038184835118196559007045345975773238807291977779106841044140038346166035331291196393240097155000151221965027562301318437500384399471454902978728774959722423220474673909775138975944780566903537345957330799574488287025694268300154303328779053471841555475362614228931261073626638535724985870665514529952837229279206169869976901302005804635323844545746158680524399617562973535049177214518903966056354483867855855102399090222422836245970681734499647778197260490387101749010387519985837116052581498591277202022490159840665102215298498360057857446526792710083301366670393756338390635591395479123519036991762149900529406250765105721722662944463481356226257671880812150496798586838383541515162394520002734360835678776012436752336019499537896868114166702157052875408672830287538698162639312308341380002604901719859188913354693032466625155135710814552176039879444218356175709367294293158013688507533203992076173224196650415001447546044039797559645163315081021196828121311485074533323625832937199009671499721119026805865406594059839139032845286202301186337072750420927549150557689327420838621726527337834229810059710960112299560786445410557704875126504025802214171280125740126746726545819254302295997228600895400475140417425987498323422161633825674736231185775444273945513075857018582767535682307295539934650871496006684935204282610007885178895722602601886178840719478974676577800661115030361743993085394651341571140600071297043635985712452980839281398959949786799214009477323477445311941090227200350880559368763647486410087548353135630262523404119900390222839389113953970166911628794219474623323527133407738623905332695431258228907541203942827288917004287821589972259193325608617560353282174455348624534762905079584676613352311291025149392581862498757831034047983558412309376516174310591492798122055302672736180396433677882438524649484588217226151643629437854814278989099681973837649988515149205691134346387161240516675208116142505903353369976729922023383053845094661590197730599957523976966525175418806997413)) x59 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem ok60 : fits (run 119 a60 31878 (Replay.Compact.unpack 119 31878 147382190791800169295839696296909074647212884578545612346089857173305722983799970935414597308319041597521932084266526654313432173035584549515228437479601111062152334733997129083492863271668916731900182973870853778725255724491075213563721516211845145672962982864563614005174468533746488397203449087663038367492596160958860674767922201851758526826734879313794062739185354368104556814115294236065118725043114493811733776429627515611440894176807381107776936319657735303718965372749406479854178141290563510550583510670723057358321265754238780151038560342465285702890315230997287612110053703844213353523873103545540726651424690562479034032871995861825813914145168295242292195405313043247854983191324305077458324436113119406749075466493224573504156190671886965318354969927639632748651849416954181161571129577837322826158)) x60 = true := by decide +kernel

end
section
open Replay
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem noStore {f : Nat → Bool} (c : Claims f a0) : False := by
  have h0 := init c
  have h1 : Good f a1 := splice h0 ok0
  have h2 : Good f a2 := splice h1 ok1
  have h3 : Good f a3 := splice h2 ok2
  have h4 : Good f a4 := splice h3 ok3
  have h5 : Good f a5 := splice h4 ok4
  have h6 : Good f a6 := splice h5 ok5
  have h7 : Good f a7 := splice h6 ok6
  have h8 : Good f a8 := splice h7 ok7
  have h9 : Good f a9 := splice h8 ok8
  have h10 : Good f a10 := splice h9 ok9
  have h11 : Good f a11 := splice h10 ok10
  have h12 : Good f a12 := splice h11 ok11
  have h13 : Good f a13 := splice h12 ok12
  have h14 : Good f a14 := splice h13 ok13
  have h15 : Good f a15 := splice h14 ok14
  have h16 : Good f a16 := splice h15 ok15
  have h17 : Good f a17 := splice h16 ok16
  have h18 : Good f a18 := splice h17 ok17
  have h19 : Good f a19 := splice h18 ok18
  have h20 : Good f a20 := splice h19 ok19
  have h21 : Good f a21 := splice h20 ok20
  have h22 : Good f a22 := splice h21 ok21
  have h23 : Good f a23 := splice h22 ok22
  have h24 : Good f a24 := splice h23 ok23
  have h25 : Good f a25 := splice h24 ok24
  have h26 : Good f a26 := splice h25 ok25
  have h27 : Good f a27 := splice h26 ok26
  have h28 : Good f a28 := splice h27 ok27
  have h29 : Good f a29 := splice h28 ok28
  have h30 : Good f a30 := splice h29 ok29
  have h31 : Good f a31 := splice h30 ok30
  have h32 : Good f a32 := splice h31 ok31
  have h33 : Good f a33 := splice h32 ok32
  have h34 : Good f a34 := splice h33 ok33
  have h35 : Good f a35 := splice h34 ok34
  have h36 : Good f a36 := splice h35 ok35
  have h37 : Good f a37 := splice h36 ok36
  have h38 : Good f a38 := splice h37 ok37
  have h39 : Good f a39 := splice h38 ok38
  have h40 : Good f a40 := splice h39 ok39
  have h41 : Good f a41 := splice h40 ok40
  have h42 : Good f a42 := splice h41 ok41
  have h43 : Good f a43 := splice h42 ok42
  have h44 : Good f a44 := splice h43 ok43
  have h45 : Good f a45 := splice h44 ok44
  have h46 : Good f a46 := splice h45 ok45
  have h47 : Good f a47 := splice h46 ok46
  have h48 : Good f a48 := splice h47 ok47
  have h49 : Good f a49 := splice h48 ok48
  have h50 : Good f a50 := splice h49 ok49
  have h51 : Good f a51 := splice h50 ok50
  have h52 : Good f a52 := splice h51 ok51
  have h53 : Good f a53 := splice h52 ok52
  have h54 : Good f a54 := splice h53 ok53
  have h55 : Good f a55 := splice h54 ok54
  have h56 : Good f a56 := splice h55 ok55
  have h57 : Good f a57 := splice h56 ok56
  have h58 : Good f a58 := splice h57 ok57
  have h59 : Good f a59 := splice h58 ok58
  have h60 : Good f a60 := splice h59 ok59
  have h61 : Good f a61 := splice h60 ok60
  exact finish h61 (i := 31996) (by decide +kernel)

end
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl _s _n orient
  let d : List Nat := [0,36,40,48,33,31,34]
  have hp : Q7.VReach.Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      ((show CertV.ports ⊆ d by decide) hx)⟩
  have fit : Q7.VReach.Fit [0,36,40,48,33] [(31,34)] d :=
    ⟨(31,34),by decide,fun _ => Iff.rfl⟩
  exact noStore (Q7.VReach.PackedPin.assemble hp orient (by decide) fit)
