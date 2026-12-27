import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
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
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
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
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
end Wedge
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
namespace Wedge
theorem color27 {z : Fin 52 → Bool × Fin 64} {t d : List Nat}
    (h : Q7.VReach.Physical d t z) :
    (∀ b, (emptyCols t).countP (shade b) ≤ 10) ∧
    (emptyCols t).countP (shade (odd6 (z 0).2.val)) ≤ 9 := by
  obtain ⟨inj,adj⟩ := h.ord
  let p := restore27 z
  have pair (i j) : (p i).2=(p j).2 ↔ (z i).2=(z j).2 := by
    rw [← pack_injective.eq_iff]
    change col (restore27 z) i = col (restore27 z) j ↔ _
    rw [back27,back27,Fin.val_inj]
  have g : Good p := by
    constructor
    · intro i j e
      apply inj
      exact Prod.ext (show (p i).1 = (p j).1 from congrArg Prod.fst e) ((pair i j).mp (congrArg Prod.snd e))
    intro i j
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  obtain ⟨w,v,sh⟩ := projection p g
  have he : emptyCols w = emptyCols t := by
    have eq : ∀ x, w.contains x = t.contains x := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,sh.seen,h.sh.seen,p,back27]
    unfold emptyCols
    simp only [eq]
  have hz : (emptyCols t).length = 19 := h.sh.holes
  have cap := sh.capacity
  rw [he,hz] at cap
  have ar := sh.area
  have b := sh.split odd6
  rw [he,show cube.countP odd6 = 32 by decide] at b
  have bal := sh.balance
  change 2*w.countP odd6+1 = w.length + bit (col (restore27 z) 0) + bit (col (restore27 z) 51) at bal
  rw [back27,back27] at bal
  constructor
  · intro c
    have le := (cap.2 c).2
    unfold Wedge.cap at le
    omega
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  have := comp (emptyCols t)
  unfold bit at bal
  cases hx : odd6 (z 0).2.val
  · simp [hx] at bal
    split at bal <;> omega
  rw [show shade true = odd6 by funext i;simp [shade]]
  simp [hx] at bal
  split at bal <;> omega
end Wedge
namespace Q7.VReach
open CertV Q7.Orbit001247
open Wedge (cube shade emptyCols odd6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def bank (b : Bool) := cube.filter (shade b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem banks (b) : (bank b).length = 32 := by cases b <;> decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def holes (t : List Nat) (b : Bool) (i : Nat) :=
  ((bank b).take i).countP fun x => !t.contains x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def idx (b : Bool) (i j : Nat) := 2860 + b.toNat*352 + i*11 + j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
noncomputable def plus (t : List Nat) (p : Path) (d : List Nat) (n : Nat) :=
  if n ≤ 2860 then total t p d n else
  decide ((n-2861)%11+1 ≤ holes t (decide (3212 < n)) ((n-2861)%352/11+1))
variable {t d : List Nat} {p : Path}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem carry {m} (h : Valid (total t p d) m) (bound : m < 2^5722) :
    Valid (plus t p d) m := by
  obtain ⟨k,u,v⟩ := h
  have le : k < 5722 := by
    apply Classical.byContradiction;intro z
    have l := Nat.pow_le_pow_right (by decide : 0<2) (show 5722 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound l)] at u
    contradiction
  exact ⟨k,u,by rw [plus,if_pos (by omega)]; exact v⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem val (b : Bool) (i j : Nat) (l : i<32) (a : 1 ≤ j) (e : j ≤ 11) :
    plus t p d (idx b i j) = true ↔ j ≤ holes t b (i+1) := by
  unfold plus
  rw [if_neg (by unfold idx;omega),decide_eq_true_eq]
  have z : decide (3212 < idx b i j) = b := by cases b <;> simp [idx] <;> omega
  rw [z]
  cases b <;> simp only [idx,Bool.toNat_false,Bool.toNat_true]
  · rw [show (2860+0*352+i*11+j-2861)%11+1=j by omega,
        show (2860+0*352+i*11+j-2861)%352/11=i by omega]
  rw [show (2860+1*352+i*11+j-2861)%11+1=j by omega,
      show (2860+1*352+i*11+j-2861)%352/11=i by omega]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem step (b : Bool) (i x : Nat) (l : i<32)
    (hx : (bank b)[i]? = some x) :
    holes t b (i+1) = holes t b i + if x ∈ t then 0 else 1 := by
  have lt : i < (bank b).length := by rw [banks];exact l
  have e : (bank b)[i]=x := by rw [List.getElem?_eq_getElem lt] at hx; exact Option.some.inj hx
  unfold holes
  rw [List.take_succ_eq_append_getElem lt,e,List.countP_append]
  by_cases m : x ∈ t <;> simp [m]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem monoC (b : Bool) (i j : Nat) (ok : 0 < i ∧ i<32 ∧ 1≤j ∧ j≤11) :
    Valid (plus t p d) (neg (idx b (i-1) j) ||| pos (idx b i j)) := by
  obtain ⟨a,l,r,s⟩ := ok
  by_cases m : plus t p d (idx b (i-1) j)
  · apply right;apply posOk
    rw [val b _ _ (by omega) r s,Nat.sub_add_cancel a] at m
    rw [val b _ _ l r s]
    have e : i < (bank b).length := by rw [banks];exact l
    have := step (t:=t) b i _ l (List.getElem?_eq_getElem e)
    omega
  exact left (negOk m)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def inc (b : Bool) (i x j : Nat) :=
  neg (Higher.Glued.VCount.hole x) ||| ((if j=1 then 0 else neg (idx b (i-1) (j-1))) ||| pos (idx b i j))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem incC (b : Bool) (i x j : Nat)
    (ok : i<32 ∧ x<64 ∧ (bank b)[i]?=some x ∧ 1≤j ∧ j≤11 ∧ (j=1 ∨ i>0)) :
    Valid (plus t p d) (inc b i x j) := by
  obtain ⟨l,c,k,u,r,o⟩ := ok
  unfold inc
  by_cases a : plus t p d (Higher.Glued.VCount.hole x)
  · apply right
    rw [plus,if_pos (by unfold Higher.Glued.VCount.hole;omega),counters.empty _ c] at a
    by_cases g : j=1
    · apply right;apply posOk;rw [val b _ _ l u r,step b i x l k,if_neg a]; omega
    rw [if_neg g]
    by_cases t1 : plus t p d (idx b (i-1) (j-1))
    · apply right;apply posOk
      rw [val b _ _ (by omega) (by omega) (by omega),Nat.sub_add_cancel (by omega)] at t1
      rw [val b _ _ l u r,step b i x l k,if_neg a];omega
    exact left (negOk t1)
  exact left (negOk a)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem allH (b : Bool) : holes t b 32 = (emptyCols t).countP (shade b) := by
  unfold holes
  rw [List.take_of_length_le (by rw [banks])]
  simp only [bank,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
variable (h : Physical d t p)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem limitC (b : Bool) : Valid (plus t p d) (neg (idx b 31 11)) := by
  apply negOk;rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
  exact Nat.not_le.mpr (Nat.lt_succ_of_le ((Wedge.color27 h).1 b))
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem endC (x : Nat) (b : Bool) (ok : x<64 ∧ odd6 x = b) :
    Valid (plus t p d) (neg (endpoint x 0) ||| neg (idx b 31 10)) := by
  by_cases a : plus t p d (endpoint x 0)
  · apply right;apply negOk
    rw [plus,if_pos (by unfold endpoint;omega),beforeF (by unfold endpoint;omega),
      atEnd ok.1 (by decide)] at a
    change col p 0 = x at a
    rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
    have bound := (Wedge.color27 h).2
    have okOdd : Wedge.odd6 (p 0).2.val = b := (congrArg Wedge.odd6 a).trans ok.2
    rw [okOdd] at bound
    omega
  exact left (negOk a)
end Q7.VReach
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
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
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm


namespace Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4342045)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4587973) (leaf 70926889590881)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 67627817787491)) (leaf 4473241)) (.fork (leaf 4588017) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 58384753)) (leaf 123710025179351)) (.fork (leaf 4587981) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 4456857) (leaf 4366867)) (leaf 4440493)) (.fork (leaf 133605897822307) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 54368727)) (leaf 53778831)) (.fork (leaf 453979579121) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1109271653573455062323789299776)) (leaf 137996964552795)) (.fork (leaf 1228113899115946189564484649072) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 127007486189767)) (leaf 136904298930377)) (.fork (leaf 53008689) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 4571561) (leaf 72020360585219)) (leaf 4268551)) (.fork (leaf 141302345244833) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 135805324288227)) (leaf 16516627844052246619)) (.fork (.fork (leaf 16480603444543774819) (leaf 109410601984131)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023808609)) (leaf 101717107974313)) (.fork (leaf 129207986053219) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 57072417)) (leaf 4587989)) (.fork (leaf 137997233119323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 57629541)) (leaf 4227357)) (.fork (leaf 4276533) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1238016210762704572061983604852)) (leaf 98)) (.fork (leaf 124802288099427) (leaf 53746059))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4440501)) (leaf 112707257376845)) (.fork (leaf 458543538941) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4243741)) (leaf 72022507970563)) (.fork (leaf 443643552467) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407791) (leaf 89619258433539)) (leaf 673482905652448238364382052360)) (.fork (leaf 4243763) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 54712833)) (leaf 35736342732817)) (.fork (.fork (leaf 4424177) (leaf 980510172086854270676569718796)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 54139323) (leaf 461630923525)) (leaf 4407799)) (.fork (leaf 4374813) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 55237185)) (leaf 443509318355)) (.fork (leaf 464852542219) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66528037642313)) (leaf 53582199)) (.fork (leaf 4555177) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 891386950410734484999266664520)) (leaf 464718308107)) (.fork (leaf 469013799703) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4227393) (leaf 1049843277800703140339202981928)) (leaf 4555235)) (.fork (leaf 132505178595533) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1138976170440675999679115264076)) (leaf 133605897429091)) (.fork (leaf 141304358969569) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4506083) (leaf 112713163448397)) (leaf 435857973953)) (.fork (leaf 35737953558581) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 141303956250849)) (leaf 62129453998121)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4456849)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 827006209981051255601953849414)) (leaf 52231030431771)) (.fork (leaf 4424133) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 35738356146207)) (leaf 114912455172233)) (.fork (leaf 70926889607261) (leaf 4571545))) (.fork (.fork (.fork (leaf 48453926946) (leaf 29139004465157)) (leaf 4571535)) (.fork (leaf 16079778123998781467) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 1109252612881106658073752371264)) (leaf 53332690001951)) (.fork (leaf 132506789404841) (leaf 4473289))) (.fork (.fork (.fork (leaf 435992208065) (leaf 141304358904033)) (leaf 119309428007063)) (.fork (leaf 473577759523) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4358445)) (leaf 436126442177)) (.fork (leaf 127007083520135) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 124801751212099)) (leaf 136904835915977)) (.fork (leaf 4309265) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 29139004497941)) (leaf 24740152582149)) (.fork (.fork (leaf 55614063) (leaf 106115288703129)) (leaf 4538755))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4292891)) (leaf 445254361817)) (.fork (leaf 4522497) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 688339999733990172990103502854)) (leaf 56171187)) (.fork (leaf 575) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 4587983) (leaf 58039191)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 478275953455)) (leaf 68725718556749)) (.fork (leaf 92918464454791) (leaf 4342113))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 55040553)) (leaf 139105067163771)) (.fork (leaf 16516663028424859803) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 55630449)) (leaf 16480616639220310139)) (.fork (leaf 4571549) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4292987) (leaf 118207768879239)) (leaf 41877512257)) (.fork (leaf 52883652708) (leaf 16404006515675783203))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53385567)) (leaf 99517413531813)) (.fork (.fork (leaf 4374801) (leaf 4489665)) (leaf 4424117))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4571575)) (leaf 53942691)) (.fork (leaf 137997098901619) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57730333745221)) (leaf 43432789811215)) (.fork (leaf 44) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 57793401) (leaf 18144022454287)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 78624276406403)) (leaf 124808194449539)) (.fork (leaf 4489679) (leaf 4555265))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 35736342732825)) (leaf 85218258313243)) (.fork (leaf 112711552868493) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4538849)) (leaf 47833655336967)) (.fork (leaf 124805644050563) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 132507057823917)) (leaf 62128917192781)) (.fork (leaf 69826572574767) (leaf 48934106505287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 72019286777859)) (leaf 141304358772929)) (.fork (.fork (leaf 123709622493337) (leaf 473711993635)) (leaf 172))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 985462537371051437238592258062)) (leaf 85214231765019)) (.fork (leaf 464449839883) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 35736342749209)) (leaf 4538785)) (.fork (leaf 127008828317795) (leaf 42414448713))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 54429248413699)) (leaf 67626341195803)) (.fork (leaf 4473315) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 101717107974297)) (leaf 4210987)) (.fork (leaf 4473321) (leaf 4211015))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 97318389293101)) (leaf 91819355463811)) (.fork (leaf 85214097530891) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 97318390276241)) (leaf 448073278175)) (.fork (leaf 56187573) (leaf 39192829977))) (.fork (.fork (.fork (leaf 40132468775) (leaf 57432909)) (leaf 35737416605713)) (.fork (leaf 121509793341517) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4522393)) (leaf 457066963705)) (.fork (.fork (leaf 4292909) (leaf 4555257)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4506097) (leaf 4563499)) (leaf 42336097181701)) (.fork (leaf 110511187435657) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 76424849481731)) (leaf 123705863954577)) (.fork (leaf 55269957) (leaf 133))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 737863646672391243276268879882)) (leaf 58384669)) (.fork (leaf 871577492225609516479488393248) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 990405230067978467210733617168)) (leaf 911196408632676376074215096368)) (.fork (leaf 647) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 812149115899509319876720754696)) (leaf 53331750412365)) (.fork (leaf 30238247673863) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 625)) (leaf 469282267927)) (.fork (leaf 641) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 442301211343) (leaf 54499815)) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 7 14 6 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 102814740275227)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 136904835899561)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 851768033450251791294591041560)) (leaf 673482905652376172523805573128)) (.fork (leaf 132503030833297) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 139105067032699)) (leaf 16408510665058967587)) (.fork (leaf 106113677861009) (leaf 4374825))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 443777786579)) (leaf 135805190037671)) (.fork (leaf 55073325) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4456951)) (leaf 4506061)) (.fork (leaf 4571573) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 133606435217507)) (leaf 1049843277800734667185996464168)) (.fork (leaf 76425118900227) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 53286355050)) (leaf 4325661)) (.fork (leaf 911196409186092210184164016208) (leaf 55990941))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1158785629363652716749034913876)) (leaf 55433817)) (.fork (leaf 72022508199939) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 4440541)) (leaf 4407759)) (.fork (.fork (leaf 120407060602907) (leaf 56924943)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 15971647750865510403)) (leaf 67624193450011)) (.fork (leaf 4358441) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1163730740281207899548793618518)) (leaf 693292364427837485998026178568)) (.fork (leaf 1049843277800734667185862017064) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4588033)) (leaf 16476099295160590435)) (.fork (leaf 91818818592899) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 39058595863)) (leaf 4440531)) (.fork (leaf 70927023349823) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 51809779796) (leaf 121510330736797)) (leaf 53332287332425)) (.fork (leaf 655) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 14844950634499)) (leaf 121510330736837)) (.fork (leaf 44535523123217) (leaf 4456897))) (.fork (.fork (.fork (leaf 57056031) (leaf 1129071441495734758279226654792)) (leaf 54335955)) (.fork (leaf 80823433846787) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 132506252353741)) (leaf 122606352326811)) (.fork (.fork (leaf 57465681) (leaf 4473333)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4522401) (leaf 124801348558883)) (leaf 4399639)) (.fork (leaf 16228415060087103611) (leaf 124802288082979)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 109411541508227)) (leaf 70926621139049)) (.fork (leaf 64328477483107) (leaf 4440517))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 66524279119897)) (leaf 470758843163)) (.fork (leaf 4555201) (leaf 137997233119339))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 132506789388489)) (leaf 129208120270947)) (.fork (leaf 62125695672361) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 54696447) (leaf 72018481422339)) (leaf 599)) (.fork (leaf 53332287348809) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 123705863954585)) (leaf 4260161)) (.fork (leaf 68727060930605) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 55220799) (leaf 4292941)) (leaf 57269049)) (.fork (leaf 970605443289509498214958530568) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 16223858129850556443)) (leaf 136905372803303)) (.fork (.fork (leaf 58384665) (leaf 140204577906811)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 53598585) (leaf 577)) (leaf 30238650343447)) (.fork (leaf 95117218521101) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4489633)) (leaf 1138976170883411369896697167948)) (.fork (leaf 50601672770) (leaf 4227345))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 47380054034)) (leaf 732911280207620468745741565960)) (.fork (leaf 136905372803273) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55531042054213)) (leaf 52822711)) (.fork (leaf 457201197817) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 57285435) (leaf 4473303)) (leaf 136901614280857)) (.fork (leaf 101716972740661) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 454113813233)) (leaf 822024830477183337389646970892)) (.fork (leaf 53823291506) (leaf 4456873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 1188490447982663666200514658400)) (leaf 4555191)) (.fork (leaf 80814775779332) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4292929)) (leaf 615)) (.fork (.fork (leaf 31339772813353) (leaf 657)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53332287299657)) (leaf 931005867666333555936184696888)) (.fork (leaf 136904298930329) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4588003)) (leaf 45501833335)) (.fork (leaf 4530727) (leaf 58384695))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4211031)) (leaf 31339772813337)) (.fork (leaf 58384761) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70927023743041)) (leaf 4497955)) (.fork (leaf 53330676293661) (leaf 54172095))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 137996964618331)) (leaf 4325755)) (.fork (leaf 4538777) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 970595771292620742025836265480)) (leaf 120407194820635)) (.fork (leaf 4374789) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4391269) (leaf 110512261243017)) (leaf 1178595087991454503742496538716)) (.fork (leaf 455456154355) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332555735117)) (leaf 61026049777679)) (.fork (.fork (leaf 7194383321030331514884) (leaf 55531042086981)) (leaf 5021748))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85221748859011)) (leaf 99513654485013)) (.fork (leaf 72020360519683) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56154801)) (leaf 639)) (.fork (leaf 95115071037453) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 120406926254107)) (leaf 46440415236)) (.fork (leaf 85214231748619) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 51132727140421)) (leaf 55253571)) (.fork (leaf 58203051) (leaf 4440451))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 88521357615247)) (leaf 15935627749403353115)) (.fork (leaf 4211023) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 123709085556937)) (leaf 4210999)) (.fork (leaf 4235779) (leaf 4424081))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 56515293)) (leaf 4325657)) (.fork (leaf 86322065793051) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 1158785629216065251710269030484)) (leaf 102814739554331)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 585)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53331750395921)) (leaf 136905372803301)) (.fork (leaf 4243811) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 112705378295821)) (leaf 107211175518211)) (.fork (leaf 54909465) (leaf 53401953))) (.fork (.fork (.fork (leaf 43756789853) (leaf 138005287166179)) (leaf 136903762026697)) (.fork (leaf 101716973494325) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 67623924949019)) (leaf 137997233119347)) (.fork (leaf 461496689413) (leaf 43085619283))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 125908377215173)) (leaf 112713566560333)) (.fork (leaf 16079734143533146123) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 119311307448473)) (leaf 114912724066449)) (.fork (leaf 45636067449) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 141303419248833)) (leaf 123709622067353)) (.fork (leaf 4342093) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1188499817268455151218130681952)) (leaf 645)) (.fork (leaf 4473317) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 470893077275) (leaf 112706183602251)) (leaf 990414901474535384244131266576)) (.fork (leaf 121509793800269) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 61027123585067)) (leaf 53332555767885)) (.fork (leaf 53332689936415) (leaf 478410187567))) (.fork (.fork (.fork (leaf 58384741) (leaf 137997098901595)) (leaf 97318390243373)) (.fork (leaf 35738356211759) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4473337)) (leaf 57088803)) (.fork (leaf 53795217) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1010224360840251973481320742936)) (leaf 4456865)) (.fork (leaf 48856629288) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 53221707)) (leaf 4342043)) (.fork (leaf 128106594902153) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4588021) (leaf 7129)) (leaf 827006209390692394298373619726)) (.fork (leaf 72019286728707) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 16476112489837125755)) (leaf 4210967)) (.fork (.fork (leaf 53017886822) (leaf 85218258296859)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 469148033815)) (leaf 461765157637)) (.fork (leaf 57613155) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 26)) (leaf 67627146567723)) (.fork (leaf 136905641205941) (leaf 54729219))) (.fork (.fork (.fork (leaf 56367819) (leaf 46173003905)) (leaf 4473301)) (.fork (leaf 123709085196433) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53331750363153)) (leaf 29140078370853)) (.fork (leaf 42334217707533) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 46734412161093)) (leaf 4456953)) (.fork (leaf 141303956250817) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 66528037642341)) (leaf 955748349207967563039883952259)) (.fork (leaf 53330676293663) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 34637770743847)) (leaf 4506085)) (.fork (leaf 473846227747) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 42280214599)) (leaf 5014110)) (.fork (.fork (leaf 130307497500845) (leaf 112705378295877)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4342041)) (leaf 653)) (.fork (leaf 448207512287) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243717)) (leaf 69827243532351)) (.fork (leaf 1247920940039705221736103870584) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53332555702301)) (leaf 1129071441495734758279361364040)) (.fork (leaf 138003407855771) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 57809787)) (leaf 140204578857083)) (.fork (leaf 42686259806) (leaf 54428711542787))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 5021876)) (leaf 4227333)) (.fork (leaf 136901614297269) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 87421577420827)) (leaf 4358525)) (.fork (leaf 1143928535577249675705230868558) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 51129505521691)) (leaf 124801348558915)) (.fork (leaf 123709622493385) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4309289)) (leaf 4309361)) (.fork (.fork (leaf 88521357598865) (leaf 53975463)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 673482905652448238364382052364)) (leaf 58383297)) (.fork (leaf 4456905) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 40266702889)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99515801968661) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 643)) (leaf 4456945)) (.fork (leaf 140204713140347) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16084238292916330507)) (leaf 46732801122309)) (.fork (leaf 141304224751841) (leaf 4235779))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384737)) (leaf 4571537)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4489713)) (leaf 46843117578)) (.fork (leaf 35737416622125) (leaf 4440565))) (.fork (.fork (.fork (leaf 4538769) (leaf 66528305913909)) (leaf 35736342700049)) (.fork (leaf 123710025162959) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 136904298930391)) (leaf 54494462076)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 55089711)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 123708011454617)) (leaf 56892171)) (.fork (leaf 52212482138) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 62127843434573)) (leaf 439079592649)) (.fork (leaf 117111747322053) (leaf 56498907))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4309347)) (leaf 54680061)) (.fork (leaf 48933703852101) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 881482221023039860632889884708)) (leaf 139103322218701)) (.fork (leaf 4473239) (leaf 16223910910703919227))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 62125695688749)) (leaf 56138415)) (.fork (leaf 583) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 114912724066501)) (leaf 53330676293649)) (.fork (leaf 66527500738601) (leaf 4522489))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1105924)) (leaf 55827081)) (.fork (leaf 124802288083011) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4211043)) (leaf 4522421)) (.fork (.fork (leaf 17043571204103) (leaf 871577492225609516479219892256)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 673) (leaf 16084304263614980227)) (leaf 114912858317001)) (.fork (leaf 99509359501333) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 124807791796355)) (leaf 138001394393243)) (.fork (leaf 99509896388629) (leaf 4506023))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4268551)) (leaf 5218380)) (.fork (leaf 4424105) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 48934106603545)) (leaf 99509627953173)) (.fork (leaf 53205321) (leaf 681))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4358443)) (leaf 95115071070253)) (.fork (leaf 138004481728715) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 5218508)) (leaf 4292939)) (.fork (leaf 57105189) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4571585) (leaf 633)) (leaf 767577834835439091427274276886)) (.fork (leaf 131407143526567) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 67627683438643)) (leaf 58186665)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 49259331630)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 455724622579) (leaf 649)) (leaf 134705544077493)) (.fork (leaf 58384693) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 136904835670185)) (leaf 1084509830362490931464203714614)) (.fork (leaf 140204578660475) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4571523) (leaf 4506057)) (leaf 125909315919971)) (.fork (leaf 70926889525345) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 708149458509379421723259224078)) (leaf 98416693764227)) (.fork (leaf 44535388905489) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 42145980485) (leaf 112707257475149)) (leaf 67627280851043)) (.fork (leaf 53959077) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4227369)) (leaf 629)) (.fork (leaf 58022805) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 87421711769627)) (leaf 476799378221)) (.fork (leaf 132507057627309) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 95118829920301)) (leaf 35737416605737)) (.fork (.fork (leaf 107211712913411) (leaf 103916265447477)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 4506029) (leaf 445120127705)) (leaf 15971660945005240323)) (.fork (leaf 29138736029701) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 911196409186092210183895384112)) (leaf 58006419)) (.fork (leaf 990414902064898750246514917392) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4440525)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4506001) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 43891023967)) (leaf 132505178546321)) (.fork (leaf 1010214688548219814063071363096) (leaf 55777923))) (.fork (.fork (.fork (leaf 58384681) (leaf 48934106112023)) (leaf 18144022437905)) (.fork (leaf 70926621089897) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1267728283084220674327277469824)) (leaf 4276521)) (.fork (leaf 138001260109979) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4276569)) (leaf 4506089)) (.fork (leaf 68727329169461) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 673482904471784551806394269704)) (leaf 4456887)) (.fork (.fork (leaf 51407077454) (leaf 4473257)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 34636696870927)) (leaf 129207851311203)) (.fork (leaf 437334549187) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4489645)) (leaf 106114751766673)) (.fork (leaf 1079557465668652625655670014100) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 132506252353737)) (leaf 72018749874179)) (.fork (leaf 665) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 451026428647)) (leaf 4522397)) (.fork (leaf 4571529) (leaf 4276579))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1208304440598833875863278780520)) (leaf 140204444672231)) (.fork (leaf 4424129) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 92919001325703)) (leaf 141304224555201)) (.fork (leaf 31339638497305) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 732911281978543932467369508872)) (leaf 440690401997)) (.fork (leaf 114912858284177) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 56695539)) (leaf 55401045)) (.fork (.fork (leaf 135805190037703) (leaf 458677773053)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 62126769446957)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53332555767837) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4358523)) (leaf 119307280490633)) (.fork (leaf 57662313) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 54352341) (leaf 124806046703747)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 127004935774343)) (leaf 57645927)) (.fork (leaf 1178595087991454503741959667804) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 4292893) (leaf 990414902064898750246649167888)) (leaf 250)) (.fork (leaf 18143888236565) (leaf 16512123694669062235)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 118209782145159)) (leaf 136904835801289)) (.fork (leaf 112707257344069) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 70927023824991)) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 92919001391241)) (leaf 53331750395977)) (.fork (.fork (leaf 56548065) (leaf 47832447000599)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835915945)) (leaf 111610833232003)) (.fork (leaf 123709085556881) (leaf 138004481400955)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70926621089889)) (leaf 62129454227497)) (.fork (leaf 58384725) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4465183)) (leaf 139104127393965)) (.fork (leaf 48934106505241) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 762606125262424593148619816980)) (leaf 70926889607285)) (.fork (leaf 141302345474209) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 55450203) (leaf 53025075)) (leaf 70926889394241)) (.fork (leaf 67623924883483) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46574649350)) (leaf 51944013910)) (.fork (leaf 136905775308983) (leaf 4243813))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 16408563441617887363)) (leaf 4506063)) (.fork (leaf 1129071441495703231432567619656) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 137997233135739)) (leaf 66526426767385)) (.fork (.fork (leaf 67626206978075) (leaf 1030033818471898054197563752480)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 475054334761) (leaf 2163392811492445440261135065858036871672676356)) (leaf 70927023743073)) (.fork (leaf 120406926319643) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 52642485)) (leaf 136905775440087)) (.fork (leaf 48051224604) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53762445)) (leaf 106114751766697)) (.fork (leaf 55530505150469) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 55974555)) (leaf 54876693)) (.fork (leaf 812149115309177476872504115208) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4260137) (leaf 138005018534011)) (leaf 123709890928845)) (.fork (leaf 70927023611969) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 57482067)) (leaf 4588001)) (.fork (leaf 15940171481205268579) (leaf 57826173))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 1228113899115955198962762645616)) (leaf 141304224751809)) (.fork (leaf 437603017411) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 138004750229731)) (leaf 4407703)) (.fork (.fork (leaf 72022507954179) (leaf 841863304062557166928214392852)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 141303956119769)) (leaf 1109271653573455062324326301760)) (.fork (leaf 631) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 57990033)) (leaf 4530727)) (.fork (leaf 99516339658901) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 125909316690019)) (leaf 4301323)) (.fork (leaf 101716973658265) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 133605898084451)) (leaf 35736342749201)) (.fork (leaf 4522423) (leaf 56711925))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 86322064891931)) (leaf 671)) (.fork (leaf 56908557) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 42334217674757)) (leaf 141303419347153)) (.fork (leaf 1005271995260933923337441165334) (leaf 58384765))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4407695)) (leaf 43488321625)) (.fork (leaf 792339658304644129070137081888) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 127008962797667)) (leaf 434515632827)) (.fork (.fork (leaf 53565813) (leaf 33538661785629)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4424089)) (leaf 62128917192777)) (.fork (leaf 4432411) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 85222151577731)) (leaf 69823350956063)) (.fork (leaf 34636696870935) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 476933612333) (leaf 693292363247137775041065943048)) (leaf 970605442699177659059233914888)) (.fork (leaf 130) (leaf 54430590853123))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 85214097530899)) (leaf 4587977)) (.fork (leaf 4358513) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1247920940039705221737177874552)) (leaf 4596271)) (.fork (leaf 1188499817268455153417153937504) (leaf 124801751228515)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 438945358537)) (leaf 45631544647683)) (.fork (leaf 66526426865689) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 49796268086) (leaf 437468783299)) (leaf 110510650499207)) (.fork (leaf 635) (leaf 138001528610971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 469416502039)) (leaf 4227353)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4407779)) (leaf 53002939))) (.fork (.fork (.fork (leaf 42817151055) (leaf 30239724216359)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 45099130993)) (leaf 35737953542169)) (.fork (leaf 4522451) (leaf 4276553))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 464584073995)) (leaf 792339655980340863884071403552)) (.fork (leaf 4358505) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 466060649233)) (leaf 134702322458677)) (.fork (leaf 4276505) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53332287234073)) (leaf 132506789159081)) (.fork (leaf 1030033819615609698666218127392) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 72019286745091)) (leaf 110512261111943)) (.fork (leaf 693292364427837485998026178580) (leaf 451160662759))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4260113)) (leaf 15976151900248694787)) (.fork (leaf 56531679) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4391293)) (leaf 68726792233005)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 138003542139035)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4538837) (leaf 58219437)) (leaf 55958169)) (.fork (leaf 4325697) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440477)) (leaf 4555181)) (.fork (leaf 4292907) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4407775) (leaf 123705863938201)) (leaf 89620063739907)) (.fork (leaf 593) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751212067) (leaf 441898509007)) (leaf 1247920940039705215139034103928)) (.fork (leaf 673482905652448238364382035976) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 117110136348821)) (leaf 911196409186092209084383756336)) (.fork (leaf 132506789388457) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 107212249784323)) (leaf 58384685)) (.fork (leaf 113809185431687) (leaf 4587979))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 99517815234611)) (leaf 56351433)) (.fork (leaf 57449295) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 985452865374135659451705769998)) (leaf 4505993)) (.fork (leaf 4473237) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 56875785)) (leaf 55056939)) (.fork (leaf 68727597867061) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4522453)) (leaf 4456961)) (.fork (leaf 4972718) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 122) (leaf 58384705)) (leaf 4309293)) (.fork (leaf 4440461) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1049828770395719859609753681960)) (leaf 4309253)) (.fork (leaf 55528894341157) (leaf 4358465))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 106115557138605)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 130306155323469)) (leaf 16228362279233740827)) (.fork (leaf 439213826761) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4440533) (leaf 53332287348761)) (leaf 136905641074869)) (.fork (leaf 138004481663099) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240c3dd8c4e98bb284c01985fb18b7184453e829698b3291452689f31862239c03088970f66315e20784d298ab2f9c5f48c53856a29640d84c5182ea11f431a84f9189f0f245ec8202989b258c6244c4b8c5a31263a88422988f311c53e8a87052e2e044da4c478c222dfc5c4829714fe26d2622cc191842310e2198b190ec5310658d8b23187f10cc60b8762987b30f45f58c19118a2c742194c3d85ea2bc458d88c5183610ca61dc9891873247c61bc9fd06a530d623087c90f3930ce23084850f3930c635c85ac985f151c39381be985b151c1ff81be9857151c03881be9853151c4ab81be984f151c30d81be984b151c15581be9847151c3cf81be9843151c23181be983f151c07181be983b151c44281be9837151c2a481be9833151c0e181be982f151c1c981be982b151c05a879c9827151c4ce879c9823151c332879c981f169c30c4c0d84461862605c3eb0c3130264f48618980f1e741a58546980b1e7441b8546980716143ce4c01840e1e725ffc3cb0f392ff6410879c97f7188c3ce4bf98f4e1e725fbc0e90f392fd6375879c97e71e741c0846097e31e7443b846097df1e7429d846097db1e740da846097d71e744a2846097d31e7430a846097cf1e7414c846097cb1e743c8846097c71e7422a846097c31e74067846097bf1e744db846097bb1e74340846097b71e74190846097b31e74407846097af151c0ed80de97ab151c1d180de97a7151c00b80de97a3151c50f80de979f1e743d1838e979b1e74234838e97971e74073838e97931e74445838e978f25fc30c4bc581be191c2a34bc381be0b6c2a34bc181be1f3c2a34bbf81be122c2a34bbd860a18625ddc7fb0c312ee625d8618976f04fc30c4bb591b218625d9c5970c312ec61e38618975f186401e82a8975b186440d82a8975718640af82a8975318642de82a8974f0e3c04e879c974b0e3c4c3879c97470e3c327879c97430e3c174879c973f105406f4b9d92da037a5cdc63301bd2e6606f80c511052e5e06f89ad11052e5606f867511052e4e06f831711052e4606f880511052e3e06f84cd11052e3606f814b11052e2e06f88e311052e2606f85a911052e1e06f822511052e1606f870f11052e0e06f83ed11052e0606f805911052dfe06f89eb11052df606f87a9071d2dee06f846b071d2de606f80eb071d2dde06f888f071d2dd6367861896e70da430c4b71871e149c06f4b6f871e068406f4b6d871e24b406f4b6b871e17e406f4b6981e20e3a5b3c895071d2d962ac838e96c707741c74b61874a0e3a5afc019071d2d76510838e96b71b741c74b5990d20e3a5abc38f028a00025aac38f11be00025a9c38f0b3e00025a8c38f043600025a7c38f0e0e00025a6c38f07ca00025a5c38f00a200025a4c38f13c200025a3c38f0d5200025a2c38f068a00025a1c4a3037d2d0609081be967f271c0df4b3d8d2606fa59dc2b1037d2ce63d081be966f119c0df4b35837e28d42a34b33837e1bc42a34b31870e06fa597c1bf0a82151a596c1bf0372151a595c1bf129a151a594c1bf0c2e151a593c1bf0542151a592c1bf0f2a151a591c1bf08ba151a590c1bf01ae151a58fc1bf137a151a58ec1bf0d12151a58dc1bf0652151a58cc1bf102e151a58bc1bf1056118258ac1bf12021182589c41f05512c4604682a8961f18fc1544b0d85aa0aa2585c7c705512c262308483037d2c1e2308105037d2c16230856b037d2c0e307846096030a542304aff88c213443ce4afd88c216ac3ce4afb8456118257cc4610e2a1e7257bc46107e61e7257ac46100be1e72579c46113e21e72578c4610d6e1e72577c461122a1e72576c4610bc61e72575c46104c21e72574c4610e9e1e72573c1bf0282220a572c1bf0b32220a571c1bf042e220a570c4610c26000256fc4610f1e000256eca0f05512b6e4418367037d2b66441885d037d2b5e4418525037d2b560bd82a895a7241c1544ad18bb20aa2567c25505512b363a282a89597106c1544ac992e60aa2563c63b05512b1616982a895871f041544ac1855201cc30c4abf8552256430c4abd8c3a0aa255dc2a9055a186255cc2a90a96186255bc2a9038a186255ac2a901a61862559c44305512ac6000899908c12abe000866308c12ab62988882955724ec4414aa98c16220a553c28f11052a963c28882954702fc4414aa19352220a54fc66f11052a764f1888295370d1c4414a999106107406f4a979106022c06f4a95910625dc06f4a938c7a220a548c8830f8a037a547c8830206037a546c8830ad2037a545c88303d6037a544c883075a037a543c8830046037a542c8831406037a541c8830d7e037a540c88306b2037a53fc883109e037a53ec8830a32037a53dc883099e000253cc883029a000253bc88311ca000253ac2a9066a1862539c169055129c647b82a894df171c1544a6d84860aa2535c733055129a620482a894cf0004313888294cb05dc0004a638e860002530c01f0001297e000849d071d29760008119071d296e00088b9071d296600083c5071d295e000803b071d295600089c1071d294e000868f071d2946000832d071d293e0008819071d293600084e1071d292e000815d071d292600088ef071d291e00085bb071d29160008237071d290e0008725071d290600083fd071d28fe000806f071d28f60008955071d) (q (ReplayFast.packedGroup 6 0x6fa61ec547100606fa630c79d0b4a118264ecc9d18c236142238215193a30f46ba8209014e215c456874d13da201c49f8d89118a2f6c5f18bed185a0ccc58f8d7b192614cc33b83ef0bbe1224362876902560ad45768d8698c331845f58c2d05ea2cac1994c61918a2bc45978c609b1308240538857115a1d344f68807127e2ba45798b1d165e0ccc60e84330bd6126c50c89a107be317c299867707de177c24486c50ed204ac15a8bdf17ce361e1e48203120603ea61ecc3d184630b43b18b27066530f64628b25165e1d8c61283329b0b361436b849b15e22c9465182eb078630f417a85eb184235fa6c2c8c517d6306c6118d851aea1d8c58c8b231b05361636b849b04da17ac17583c31879360e21982f5186e360617583c29aff35d43b14c9d8412029c42b88ad0e9a27b44d78533193a23145748af318a20ddc22883ef0bbe1224362876902560ad46becbdf17ce319a64ec209014e215c456874d13da26bc2998be317da32745f18bdb15da319a64ec2b502561da436284890bbe0fbc2288377193a11f26bdc26d05d60f0c22383df0b2a26844628a19183635e624d85eb086535de10480a710ae22b43a689ed135e14cc2ea8c9108fa0ddc22883ef0bbe1224362876902560ad45768c5e9aeb27f435e4c37986e063a61ccc39013d31d642f8c7498df02c46374c73919e31ca6b9c6b9122d31261318c489ae302644c14d6f8c960b726b6c7d1091935ae08588ae9ad315dc0fa4d67877600ba6b2ca0d0d95358e1b2885a9ac3148c0ce4d5f925617da6aec2790ed9356e21e80ac9ab3264c32e4d5785f21fc26aac4ad025d354e1e780449aa3272c34c4d4f866e208a6a6c4eb02d5352e47c85c89a93103403e4d4781de224a6a2c55503b1350e1cf80129a83287436c4d3f86e6219269ec9350c0d34ee144877e989b14ac6264d39834a313269bc5ff189934d61418c4c9a671ddc6264d318d721caa697c6b9080934b662680950c312f1e5e38c4c9a5715d46264d2983e23132693c3b7189934960158c4c9a4728246264d218d8e313268fc3631899347642c8c4c9a3714846264d198332313268bc2bb1899312e62687ab18953456626846f1895344e62680ed1895344662681d71895343e626839d1895343662680111895342e6268a1b18953426626875b0c31341e62684290c31341635c807a9a07257c6264d018c4a313267fc2b7189933f635c8a1099f71ae44664cf98d72163a67bc6b907a933d635c84c3071d33ce37d8c4a99e30f6c6254cef8096312a676c9d3189533ae3508c4a99d30cfc6254ce7989600c41544add95ba312a672cc4b0d9a0aa2671c9951895338632f8c4a99bf0bec6254cdd8fe6312a66dc4af189533660988c4a99af16346254cd5841a312a669c3d11895334662686db1895333e6268375189533364338c4a9997312c2968c4c9993312c1458c4c998f312c3c08c4c998b31342258c4a9987312c05d8c4c9983312c1858c4c997f312c4ef8c4c997b312c13f82a89977312c3b882a895672acc6254cb998960a4c6264cb788a6312a65ac0c9189532ce4d88c4a996319e46254caf8636312a656c809189532ae35c81e69953264c32e80d8994f196c28f85730e9a0974456816510ae237421c8076994b317409a4c6391921fac3b482b50d8a2bb42448c6307de177a651cc3713fa09b435e818f163a2c9461f4c9f8712140261dcc3b186e27f401c857f05d60bd4136818f0d7a3102642c36b16aa2d445a58c830ede26d42c88a4f18e21a7464284d2994330ec5f88bed17ce2f7c65086770a6632445f88be717be16542238c9f186e27f461d8bf117ce09b40c78c8d0d7a0ccc620845105ea0ddc2bf847d050e04f464e4c9f85d600e41e1828705ea04f464f4ca1918a2ba45788b2f0792080c17a83330afe1144143837711ae20bc31a4c9f95d6319e1e48c670405327627c8202992322845f38c90993709e43b68bcb179e229264cc1e517d2325e1288202992b2fa4649c8a11923240c1014c8f948a29345298a570e2d323661b89fd164e2c7c136818f0d7a30fa645c997191316444e74c879862225c4f98a91151e01841fa88e709a626d43d983d7190b23f42074c8398de0dac058876f0da2164430889cf171632061258c7a98ff17542ca844715d600e41e1828705ea04f45f284f9040531f649a8607053531ee4b38c7b147a28fc47384d300fe11d263dcc31112e03cc3d9807f11ce291c2694c79986e27f4136818f0d7a311263bc29716fe184263ac66118df083c639c8290496259c6388c73147e291c6374c7398e60b0439d88290676092c4da807f169a134a639c0f308ea225c6188a3d11ce2d145a384d3136a18bc19d873a98e329045248c6f93e630c44738c6d8f66225a635c2eb0786111a634cc3b0412029c42b88ad0e9a27b44d7853318c60fbc2ef84890d8a1da409582b517ce2fc410182f50afe0a1c5ef813d0792319e27c87ba98c730dc4fe8c3b18c61144175837704da063c62886bd027a3114143857f05e931965228a4d14b21c5c0d84c53970a2e3462d4c5d8882224429f8457170a2e340aa80690bca1f5462e4c55841204ac0538857115a1d344f6880718aa24fc101890301f60f245ef8be118a5318e33b853318be00e4143813d0b2a3144223837707861144630c2f518520cca62fc8a10baa) (ReplayFast.packedGroup 6 0x325c0f24e95893610ac2f588491885394e37f82509d0f309c7438e529d271d340844e9198be14ca747c2ed000e2cc2746c8a10a653a2e3f781ce9d13374c24d4d9d8b163672743c2eb0ec635d41364e69983e39a47294e5d97922f2c3844de3988a111c1ef85951342378c4628e5d05e9376e3108dda9d0b2fa423e8e5b04053a0e6ad8a369d032284649874117c6390273fca19016d39f657d8b310cf616dc0e44e7b8a5e072a73ccc910a6539de70782b49ceb35b43ac4e738bbe1f3411d4e1d9c3a2312738c9dd1266141a737c5071b6f36dc3064e6d814610cc61b86509cd701941e089f49cd310cc61b82ea9bb734d43618dda9ccf1cd468b4e658bbe1224362827500ee029c503872d10ae22b44888dff02ca160c159844d01662eba731c2f100a539862c183890165397e64a85329cbb28646118c5189361d8c424842a988b144c13682eb0dae0f0c24d82f5085617ac4248c449c9711f463c85d507922f6c5ee8e4a975f12d45d78136987730ec3014d859b0a3142708ce11052131e663c86349cb7361427c4c9d9b0a327272ccbe117d2361a71cce39116d35f66c28aeb1af932164d08a1905e937de5ef8bed17e20f2446282f501f628643a089a10dfd2f5610485c508da0e143c9881107f214245ea8df705c21cc42c88587056a36b46c48c849c8f391c4f24e57856a39562c387309ca730ac6178e4a9ca312dc0014e4f969e2d2463d824b16a607544a480d1171a16cc64589f90ea6044259fcd650d922cfc0f94e4d960a2c2455e4e4b85ea2314724c3c31c39391e2278ddd12a139166b8859a9c8710cc17a88c50bd61bfc24d8a191341383e1f78e0e9c831bfc4624e3f9b0a2f845f48c669c7b215c21c4e3b91e226041ee4e398ec638de424875c9c6b03040a983909c670c642b986b301252df64e48d599ab22df25eac8910a7e115c5ea4e31871219c2711cb2315e230746128c2d08661d8c71188c49c5f1d744d088b710c53106289842b0bd621246204c3f893610ac2f58849187d38b64ec82510405376e6848dda9c43354c3864cfd871225d25b5cb6b19f935ee6bd82f51832378c2ca8e21086538ae3bd87e69c530b643f580290be5389e17086d09be730a46f982f49b7b140c2444e038d8a380a6e2c8910a7e115c0aa80691b8a31cc6de878c9c4b0a344d54e239aea1654710c5eb088e126c36b4e1f8dfe1d0270ec4470b29314e448853f08ae05540348a7d1236044464186d118a5386e2288e089b7b315c6de837c98af341c62b4e1980d2179270bc1551c2b01a448d4d5d9aba0472709c9af13d9384651282cb18f305d46c2cd85050e30ee01c8c3b18f20baa705c46d070a1e4c40883f9030e26145098e0a9bff029c42b8dff1159383e2ef812b0912383636287689c1711042fd803318a5382636283ef1c0f177c2444e05992621bc0204e0384ea01da61cc3c31872028a700c9390fed37fe2ef8911091205943628dfb04ea0acc03b4dfd8a5e1ac26fdc9c518961a426fcc793102137de4cb846d070a1e4c40883f90a120b841b586d10ede314a6fac45702aa01a26f9cc1d185a10cc60ac8c5186e31ac2ca4bd582aa01a46de4b7d96fa2f3c5ea8c15038d37c607d893e9bdf1d4c06885b313f137b63dd85329b0b085409e8d85088d376e03c89e51bb61cba6f5ca7d03aa25240688b8d0b6618444fc8c750ea612426f4c0fb07be240a6f3cd6b08f137964f988e69bc72fac63088c49bc3059403b89110872377e45688569bbb14bc0e04ddb8fbe0c4a6ecc38911a5375e25b81389b672dcc6d94dd59a0e06ea6e9cc1f184e10cc3b18d750bd5374639a8153023d36366e48a411b8a16445c88b951b19373e59984009b9b226c55c82c496df34245f08bdf06f61b9418789a70ffe160467a8b6b16de2ec26e5c46d0dde073a641cc6f19061b444da8b890c212d6e2a28b5b05492a860c28aa104bd37266e2859118ba04d4448853f08ae055403485e505c2311c47e89f317222e546388d8c9b8f36244da4dc5912214fc22b815500d21794170836b132e1dbc3688c529b872d142694dc18b221dbc14b4dbf8a5231d46378c529b7b246c248852918ea31bc6294d979b2e28ea6d5c3911b5606da6ddcda911a536e649c87729b6f0e540a988e898af349c43f4c71949e315c6384db599ca0b0c3e183f6988f0dac34e83d70b22265c3b786d1188d36ce34381b69b630afc6d7c8cb189136b65a58b5118f536ae49c81d2981f2dcc6078473064e1fd26d4c3891475369e3ef899a9b4b0ea42124da392720e526d0c52f0aa5367e34387f49b3b1ebc6244d9b8fbe07fa6ccc6711b2f0e240074d95873612dc0044c8596aa2d444da8a4f150e31c42698c85081e311c47e86d11b221a726c5cd8b080e2bd457980430e62224429f845702aa01a42f283cd056a2d2c5a88b5516ae31ec0d8824b05c20dac5c28b8d19160a5c3b78c850b222a1c6c9c9cf1369322e53e8a7f0c2226d43688c8a9b23265c2c84d8b95ea07544a480d10b6627e43a98111170a2e345c88b951b1e0a5c6298a7f18ea1b444da8491132e06c42c88b491b15363e088836b18de1dbc29486d10b22124430881b1150e2d246c6c9b51b1731ec6c4c9cf049530f65a48b4f18f531866308c3d0f3a08842304c3d987a151c26481be987b118432081be98c3318461e846105ae))) (q (q (ReplayFast.packedGroup 6 0x31fe23e8c7918fe3acc72d8c4f1c962312629cb49169e31ec1258b53136a273c5d18c5d18a612cc1be8c570f1930565978b2b164e2c7c60a4c6f98de0a5a6e4cdc91dda2e1414b4c6386663844113818305b200a42f98c630fd623145f682b49903350412d4c8395fa32ec6638c829b8b33940868ac5045d2f565a589f3148a0ad42c387311a822d2452181b117aa371447d837c972f04441b58441026a2e5c6408b4913e6290c0d88b9717262e3c5c384911b1e31d462d4c8199163202649c1f90c2132561f48478988b2b14672884d07d21edc1178eab9d56104a742cb57191e0ad4742812b163e2c9c3b48c45192a324c71f4c45988a1b1276acba3174207bc69485449da32d5c64782b5169e2d2463d8b5314ba161c76887310f4a31745dc81351daa19f270dce1b0ed13bb652088910a7e115c0aa80690bca2e345c88b950c2232344da4eeb9c02074a774ca95043935de5cc8e871aee0cca743cb1d16362c647434ee797a22f5c3fa4c478e96343c4be4c7786d631dc22084d3026a103c62388fc990f2cbc0d88a4314962bbc6438c55026932464648c910ed22bb43628c5f1889364e4e785d097bb23b45ee872f0fbe18841898b5c990721cc66281cd195614541664c77947e293c52d8a81151227cc63b8c7b190616441258b811b25320e5408a8919060a5a772c98b0e522af2771c0831dc316dc26d4e3389b616dc4064df79a92172a769ced311f93a0602185871d02196c15a851f1bee24fc7194e598632396449f4edf97d22f846c5cae90792362c1014edd8e9a22b276dcab3046130e661c82f49bbf029c3a68dde9db335545e58bcd05c539062528cc50ca93b0e6a38ec29b3f302c6cf4e818086196c28f857301261acc18c893f15da3a0429989af13da1d344568857014e161c15a8be717da390464b4ed7912214fc22b815500d217945408a89170a2e3414b8c8d0c213b5602384f102e231c4769c3d7136936e65d887f51b72127a648c5d508fa0ddc063822703060b6401485f311921fac3b482b50d8a3244622c4890a66177c33b83ee989332f40ad81bd10e60e5c2c589fb18922b0c3d74e9781e611d444b88e7147a30c2649caeb15d230566bd8c151afd3a165ab8be9191e3a1415a837702561da436284890bbe0fbc33b84510a660ccc6498e97185931066208c449d8f1cfc1f84c53912214fc22b815500d2317409a8b4f1236044462388fd18e22e14448853f08ae05540348b49169e31ec1258b53136a273c2c8899714ba314c48d8ec7052d3b4610488f51b1a31740d8813516ae393c15a8ecf8b0e0902633c9f90ea531ae57e8d47197627ec0ab898b11461b9c6558ccb10e537d66fa85e496bb35444f28b5d0b4538be2198763109238ba63bc36b132e1dbc3688c7697bb34243108078991b31bc36887d505c200cc3b78591139e092c63d8b4913e6290c0d84c559656315462f8b27191a2f744fe8bdb17c62fac61183c904060bd43b187bb0d7a13e41368c6b04292f7617588c5007216541438447027a0f0c17a8bdd17ca319a62ac5330cee0fbc2ef84890d8a1da44648167057228cc14e86830e3e210458f8a8d150a2e145c68e69052e18442fd81f90c9a026c0c38c5507f21714408846d070a1e4a721cb2b164e2c7c6138d7f1c8535d65e38d4b10e136065958c8d1b020bd26c3cbe717be2bbc6c34c4396aa2d445a58d8d0362290c5258a5114aa30c447384d3136a225c3d9840f11fa0f5c62e813499332d5c6478c99056a24fc1e683190cb61acc28f80930ae5393e52e8e4f1d9532265638d9c99172e5c5c98b8f170e0dac6238c8b11fa0a5c638876f191226d261bcc25183a09b461b8d7518853b3669e812d0f6a20ea765c1d5129203445c285b3052e27e43a98ec69d9312dc1cd4ec798de14a40888491188e06c447e8b49169e2d4c6388d8f152e320a762ca6b0c6220ea761c82718ad30a62c58c289d83117c688894e9d77352c6728eba9d7f1f8430f81229d7b02246058d3d16a22d2c1bd8009061e0a344fb839b0272251c4eb8d3b0f16246275dc89919b616ba6f4cd0710fe365c63e4d999d5e366463e4daf8f5e36ba6e9cd3d158e16240c24d8b9b16196c28f857301261acc5788c6105ea2cbc5928b1d1732374c199849b0632286449f89a11bd1313e5748c4e9c9b137c7264eb991ea1e9275bc26d0ca13ad60cb884712a13ace23e8e5b17c6080a758cbc70c1a053c4384eaf97922f2c10f4e6f91da39ba650c30f145e2fd2704c1871309318e1998e11044e060c16c80290be6318a6becd4b178e21c41e0853698c71fac6318d7d0569318e1998e11044e060c16c80290be6232463187691942382260acc171842308c2198c1505e938865228a3f1c413ab61f88eab8e7e0c7a6eccdd910f93aa61598e9b13ca3a9e71288389b6f24cc6a58bc713ba36dc7384ea588ae1362751c49118ea18426e8cdd11a2d3a8664f8a289d33009c31089e498ff2bac6c24e4b98fe392a737cd4b178e13ec2398e6e9bc7378c58c8d7a98530afc6244e63832e398a616cc2d118a30a42ca8e99088d385e22b8e1706f93a7e4878e9d875202a274ccc251d313a6e68088dd0c893a666f98b1916361d8c17a8d751c470f0c13682ea9be7388c6f94dff91ba37fa71dcb05160e393471d84f49d2f2ba471f4e43983e30ac6178e42992f) (ReplayFast.packedGroup 6 0xd3a6aacd5509253cf66aa87d69e7735044c74f399a861b5256dcadb13713cde69e853c9e6b34f44a34f339a7a21e2798cd670c853cbe6af89049e5b34f441d4f2b9a8600da794cd410fc13c9e6b7850c9a5b34b40f14f259ade1e62791cd5b10393c866ad81609e3f356c1974f1d9aca20f278dcd4101213c666b285069e2f35441f34f159aa22792789cd51043d3c466a880529e1f35043224f0d9aa2168a785cd4902d93c266b388509e0f35bc06d4f059a86285a781cd4306dd3c066b28a0a9dff35040914efd9a820bba77dcd6503e53be66b283b89def35440474ef59aa225e2779cd5104ad3bc666888609ddf35ac07b4e3f9ad6157a645cd7111b5316e6b8870098eb35943644d8f9aca00b272ccd3d04bd32366a887489c8735ac3db4c5995fa21ca6f5cd3d12252a5e54b886a9b9334f42824c6d9a7a1782528cd3d030929566aa85fc968b35544984c639aaa1dd2634cd0900f131966a8870894b735ac0264dcf9a7a06da619cce518652dde5b68d3b107d315e5e38c569b8b352c6e24ee995ba3ba276dcd471db539766a88e5c9d5f35447574eb19a963ac26fdcd5b1bf53b066b78ec0988f35046234d0596ee3412655ccbb1955339e6738dce9c8335047204dcd9ad63732761cbb51d85326662f822c994732646514e699d0e39a2740ce8107e935de6bb8a5b01be0d242a34a5b94b606fc210854694b7220c1d880de9aef35dc52d8883004a037a52dc1bf0e8e151a6bbc0df0d5a151a643cbc71a46315a769cd6b068137ce5598cdf13f530d60b289111159327625b85e69867352c03182650b5d313e6808c4e98bf317c6198c9d186a00040ca838e993b1e7402b838e98bf30d462f879d13ce0e3a62fcc330002146c1c74c919a921fba6dfcbbd0d0e2dcc63e4e4f9a9212aa745c46d0dde2f0c7454e559816234261bc3890ed531fe4588ac51d753a5e27388ad0e221d326f2ccf507521ffa523ca711b39370e31782c108ea370c5238a3f1bc9370e6e18e969c131e4c40883f91c1138461138e11018e0ddc63f82eb186e11f472a85d498ef31dc0ea894901a216cc4fc875302220dac2208e4e98ef31dc0ea894901a216cc4fc8753092236fa63bc1d5129203442d989f90ea6044463b81b09c1f0ddc2284d878c9a061c1fc88110f260e1423685c51b0e383c6488c5f193a37cc7698167057228cc14e86830e3e210404d8c869be737cc326818707f220443c98385163e11b46bb85c498bf2bbc62f4e0f8a6619dc7074d879922296415a8c91193a30dc175864d030e0fe44088793070a11b42e28209014e215c456874d13da201c6c3893e993b324462a833319223154326818707f220443c9838508da171464e8a5b013631945778af918d1324652d809b0c9a061c1fc88110f260e1423685c51d0a06c270dc6b31b0b024c6c6c57318bb147c526c65b1daf3b5c2038a4d00861cc462e8e4f826a393a52dc8410e3e1a0c14e8a330572059c52d8d8d1b0a0ddc70d88c89b1b36346488c1511921da436284890bbe0fbc33b85331da6318a52dcd8d1922395660a83329b1b32447698c2c949b293476b840703aa252406885b313f21d4c2488dbe949b010c3988c5d026a292c0d84ed780861cc41e68ed694a7294c398858716aa293415a4a5394a62d1c6c64a5394a62d4c0d84ed79dae319452289f31b193b5e62182b498831b5c620849a96a32d4472a8ed696a32d4452d82b49daf3b5c5a28d8c9daf2d3c76b81b098ab292c09a8aef15ea3152525ca4b11fa0f5c52a4a4b9496103c5288ed709a531de5258ed718ed292e5258a431861292e5258a431bc930c66368c3094ab295452989b49daf292c521806094a7292c5218a5107e9295e52b8a4d948a293452983f494b7291452680609b0b2bb46c24e0b9c16296c76b4d899c16362452d8a3f1c51382e5278e81136938a64f98c7a9947323c5ab82b498872d5c6214ed39da6328c1758c7f06ee031c11381831c513b4e7598af30569321e76f8af503613a067408c8701be242c1c74c87990e220c42980de990f0004492838e9d033a0464380010bde0e3a643c88306ba037a740c0df02fe0e3a765cac31a8e2acc4978cd50b69325e46282f51432268437f86d7088e16545cc8b8d170a325c49f880713da1d344568857014e08242e2846d070a1e4c40883f9030e3b2c52f8b57188631c439885911d020ccc5428a8d190e0a5c30889851da53b2e40389ed0e9a22b442b80a717322e545c88ecb0412171462e8e0b0e62161c63282b49d9704d452b82b50b0e32643988bf50aa224e43048cf513e63b2c521840703620f3432d851f0ae6024c359831906662a145468dc89d972d244f98a43036237ac7654ed380661dba52bca5314ae3b4c62c4c6594a6295c6324c998dae111c6178c2b17323b7c64c8b8d170a2d5c64782b517d22d4c5a78a85151a2a3c72182970c2226d464b8c8d127e1794403806913da05543a68457115a14fc42b8891014e395264cce4f118a0ccc2038595079a326432d86ff0a3e26842b98a1901260bd43598aeb1cb12e4e6b3830d0ffa1f2a724cd6f054531c66d6824b16aa2d4434e89cf11fa31c44da4d8797da3acc4628bf115f2361c72482f49ddb359c4bd4c579a9618326cfcbcd1792367a725c7b5123a00b2627cd5b179e2f240a18d3710393ace5f38bdf1b15)) (q (ReplayFast.packedGroup 6 0x3fcc5f48ff6a0633d4476f8be917de394a595cdaf0092367256dcadb16562c9c58f8f55190a30646108e38969b31c46b98f8a968f3adc7368c171afd35ce5a98d729b87370c5a3867d0d3a05c25a3cb47169a31ea6b9cdc718792a465489000951f34847524a9196fe370262acc5515222a3c7408717193235ca56dcb27163e30fe2898c3e97032e0462a8a8f151a2a148048e2717162e245bf8e291b82371a5c0ca8f150a36446378b8397062e046e38e289de32dcc35d8c7c9d53354446e8ea89c8f35446838e469ae727cc0308d7295fb174c69e8ad11d763ab441d4de9976a351c6f44bdd981a2bf45ee4db7977635946db4c8380c2134c47389b507ae320a618c06109a6239c33e804718612b666728d4b077a16ba731c4ef1aa2398a65fccbf0b6e1c0c56c4c1198220e2450a8ef0956b2ad44c0894b15b534b654a854f059234b2817cab50ca6116456d502d997e17041f08ad8a05730443ef86d31de140a654a87df113e34b262cccbd039a3162813ccbd037a3162812cab5053e2b6a811cc1103fa3bc2810cc11006a3bc264bca9508f634b26c5cd8b185e325a6d5cbb51a8e34a45b98d071a7a1a6c26e88ab1b560a9275acd071a8e13bc75a4b7996f234fc17b4e7596f234fc0944c13982639d2559cab31a8e1c8256fcab31a8e27ea6dacad31a9636d26b1cd6317a602ba6a7cd4f15be081280fcd6117a2173253bcd3f14ee222280ecce51a961c6280dcce51a96018a80ccce51a960fda80bcab31a8e27ea80acab31a8e16d2809cce51a9608ba602cce51a9616ba6b4cd69180a0072808cba31a8a08ca807cd4b178e14da806cd4b178e2502805cd4b178e06ba5b6cd3b16da2462752cd071a8e21fa6eacd471ba92b9e6838d4712a12d6e6a38d0716b538866a38d07054929ee6a38d070a8936ce5de8d3d1b6532a66b08bd1048d2f5e5e88d610e6d354e5e68d5317ae1e1a682ccb9071208fc6824b6b80c2134c473869d190529d653a87df077e2daa76acd47176e3b52570cae114f632a2698cd4d179234c2697cd4d179234ba583cb0715ce3882634cafd096e170c6344e1595fa0e2411e8c689e8b28ac1be8f451c2938665158f451c31319e5158ea518cd37e61be8df907f21422713c1b11c4e1842751cea30361382670481b0a01306c4170836aa00f06c42488528a00b073c448887aa0070a5c3c685fb096531ce14b878d0ede31ca767c2970bf604d273fc2f51cfe1f9a711ce2305e93a4e17a8371060531e61e480410f7621ba707c3c9066631e47074ded9bda0f226f8cdf10791361619984e71b0a26bc02d4dbd866611f47074e139c260cca70dce1b06320cca6c6cd8d04ba0592708c1651c2236f262ec23b1d26317263bc2b50f4a3b3c63b4e0d856a383409550018c2204443684d8780661842649cd87192538de21980a30ec638dc1814fff8866028c2f587da9c7338e42194eb79d6e028a7fec71109cd3fee3968a07014d293652683610e5938f603b8e3d1dad394e4628e53040530ee46287e71876165270fce1f11893fe6462804f01093fde48182029cb7396c1014ff5808211f43704ff3808222844374afb8e7e26cc57d4abd8e7e16fc55e4cab8e7e11fc6554ff18e7e104a7f7c73f102533362db83a119993fb62db80fd19553fae2db89da9fd316dc3574fe78b6e09ba733c1531ccd2ec60a9849f17613f960a986689fc7054c51c4fe182a617d25fac4b703a22fd27efc4b702362ec267ac4b70f0633d27eec4b701f13f6e25b85da9fb312dc3454fd7896e1c727eac4b7087d3f4e25b84449fa30e241cc8bf49f9f0e2405e8cf49f9b0e2412c4fcb871209ca774c0cd06223ba27e4c0cd0d093f1e0668228966326044438b309f8b26040658afa99cf26042718ce69f8726041d74fc19302093a7dfc9810cfd3ef64c083249a2f153c1228d169f77153c3ee8bb09f73153c0d58cf49f6f153c2d84fb58a9e09ea7d9c54f12513ec61d485109f5f0ea40f04fad8752067a7d5c3a901c93ea61d484369f4f194c4058afa9f4b194c4c64fa38ca60db27d0c6530cb13e7e32984029f3b194c3cb4f9b8ca613b27ccc5c1063a2bea7cbc5c1002a33327cac5c111c23ba27c9c5c1114632aa7c8c78d04fa0bfa7c7c78d088212ca7c6c78d132e31ca6c9c9b50cfa0f5c0b84dc3936a19f46c98dc29f171f7c0068bf49f131f7c4b08d169f0f1f7c2c08bb09f0b1f7c3368cf49f071f7c4124f818fbe11927bfc7df0d293df640f8ce69ef71bdc6734f798a9a2cc27bbc32b19993dd611c8abc9ee7137c55e4a9780362a5a7b8c1471dd13dbe2628ee89edb20047744f6b8b423ba27b4c5b91dd12a4e4848a929ecf13f45494f658f7a32aa7b1c56319553d860368caa9ebf22345fa4f5d8c52345a7adc40b1a2d3d6645d8bb09eaf182467a4f5590c626827a9c9d90e813d460f2893e9e9f215c0534f4d88da0e127a5c8910a7d3d26088836a9e8f110409a4e379c6e045c0d44f458f260c8a618c4f11861320e47e8c31881e30c26e8cd5b1ba205826cccd511b3131ae6418c6a9cdf35947374df39a8e37ca725cd651c9539c66b28e709d33354474c4ddb9aa22bf46068dda9d7f350475f4ec59a7a3b12550cd3d154131266a38b0d15fa129c6778c489cd735947354e9b9a823a6a56ccad90d493d0e6b589d69e8335ac37e4f3f9aca) (ReplayFast.packedGroup 6 0x155c6d78a4d18fe361c6e090c3995a29cc7b44bd7a1f63d345e58bc917ae343486190fb1e9a2fc4851909d190a43dc6bf8b191866064c5658e6d1a5237e287bcd0d1e9a37d45f890a3213a32147118d7903d200847158eb7076a347c69490c11b9637e42278acb15b243da861d01b158a2b2c87b8df9089e430a5ebcbf1214642746428bd717e2428c84e8c851a0e1a6c757844f1bba3884455856f21ee2b1480d8c331afe388c75b81011c552f5e6fc8acb203630cc6bf8e231af207a40108e2b1d6e0ed4860831301823e0c7008fe31da63c1c6058d3717ad43ee5f890a3213a321455f8bbd21f3406c6198d7f1c4635e40f48e2aa1ef36bc5958b731f7543d62508f22a1e72c4c7bd50f1979e2f2400486e51fbe366c6898d151e45360e66f815b21462f9c5ef8ac3202a068c7fb8c991be232bc53883971ec143be6388c5f16ae3d3c10485c51e9a38248348cdf17962f246ce8a4d1586437426e8d671e1a113c7d9901521de068c6c150ef9586337c5e090151e763b2c6a28d3f1b9634647454d83995e3262869ccad21ae30a2866c9bf219643346c38dc121a6406480e8ab721a333147b44a8b95062a2c83350d5a1aa08247a78edd1cf235dc5cc8e12a1b7309460e90d9a1ca388a86ad03917e243547118c1f184e439286acc5f16ae17147a68e0917e2428c84e9039190a39e45c28d5f18e22f3c5e48b991aee43545dc813b050a438c07f8087215637ec2508e7b1782307c613906521b235c48078d2521cd43665dc8c5f16ae3d347048a131aca357c6388bcf1792056c44090d92012361c53e9003178203fc4b790ab211637ec45f84a1023e3f4c7128e7b1fca43046b390db1b5e43746fc8d21217e15bc86f50d59732317c5ab85c51e9a38245f890a3213a40e46428b85188631c475c8b8d183e309c83289bf219643545f890a3213a40e464290cb137e39e46af8bcf1792433407090ab1bf622fc7e990cf1b5e36745b986671b3e35e471590d11afd43566c390d51b8143968728d82a1db31c46c88c5f16ae43a2875cd771732384a874ce2714fa2c82873ce6d1d6e439658c8d7ea1c7284c8018f8f21c329f46c350df9916403a86ecac31be5436e8608d67214642745e68bc916e613746cf8eaf0fea38ac34d8ac11bf22b3c71f50d99c263b746af8c71179e2f345e48f8f1b8203fc4b78cad2156422c6fd88bf1fa6435c52684dd175d435e53989a31ed143568699019203a2adc5628cc51ed2268c6ce50d3a19626fc86990cb12a626fc53989a31ed2363c6658cc51686406c6bf8ab9212a35e2869cd9d158a043480d8d7f198e33146bc80b91ed22aec7bd50d1891e36d2867cac511624062866d0cb12a626fc6c7862b155a35fc80c901d1af22ae46638f7aa197159c1ab90c99afe35e2863cd1f05ce34dc72450b197ce2f7c85850c5979a2f2460587f4a1871a6c78950c197962f2478b84b11e1942fe5e58bc90d3622ac78b50bd961e1c2c6f350bb9c6a388285cc8ab1c8d42de7098ddf9bbe082285acbcd1792302c40a87f4a1672d546d68b4b1863364c5208a49149e30c2858caeb215f396c6f650ad9c4a3f545e58bc916963abc67dcf0d05fa33ea855cd8d215335dc70950a7958e04b46f55039a1462f9c5ef9038a14b428c5f38ff71fe52ca656784311c7d2cb6851909d17e22cb45948c84a14735dc70d50a18a723d8284fc89919b632c477f509d9ea23acc5f38bed1ca5426e79d8fe7101931a6606807518d142665ec8deca12f32c47944fb993e601847408fb8a12b199c2b38f7aa1272c847c7899f1a592e0e7c78b8318e542465f28e5aa11f0ef4809508d8baa30545748e5b17b2383a6eccf071bb23b4a845ce3d1dba2e647095089985e30ac8329078a10f29a45118aa0a10b40145e08bc320b2420e34b8c90a1032e145c6907f9c4e31ba83ec55711da0acc7898dfb1bc31f8c6ac4ed79dae002c29c8de0994f329c76b507b9c723a4a83ccc851c3d41de76e8c5d024a38f283ac7fd043241ce61a8e3c9dcb18ac77c4b05960a2c24772507199b63bfa837ccd9202941b60d19014987f36a47ac4b218faa284c6e08ecf14964022594cb29164230fa548cf491b2211dc2088a90a0d72e345c2903588ee10448334e87984e307c74390351cd141a65c68b8514fe2a1c833cd871b8141966138c1f1d29418e5c68b85169227cc5219057a012415a830cd2916b5417e5c6905d970a416e751900714fa31ba82ccca514963d2c6fa9009171a2e1482bcc73209a3e32609cc2717862f04695866b1e220bc45b487e316ce3c6c6488c4b18263c9252ccb8d170a296452b8e0920ab3d1c5098d8714fa3b3a829ca41149227cc5b55051a092370c52089f2a09f32945258f4b1bea40245c68b851b223704826ca7d1c4d41265ca8c7b172232948248a411b2541265ca8c7b1722382c6528c311492364a825cc2b184e307c617904b1856309c6178b1916362c746bf8e1f1c4638aa825d04b1af235fc5918b251b064122825cf53185630bc36b8e7f1c562bc470f50499c56387a70dcb991c35411e4619026a08b2e346c34ce78c0a339a821cf4b1b22385c7a48b85171a370453e9000a08333cc813503f94e232dc7b0503d87563dea74ac5131d2940ee5f48be120732bac81bcff71be140d66bc8b231afd35ce5a48d891ae629045248b6aa067)))) (q (q (ReplayFast.packedGroup 6 0x66c33b83ef1c0e44345f890a3213a321454a8d571abe31b46388bcb179e2f345e48f4f1dba384c5c78bd1183a309486d8e95137e43345e78bc9198a32d480d90ff1869433686b90cd1cca02cc07f8e3121c604cc7894e619d6639a2863d045221a352c8838a952182355c30084b917ae43ea822ceb31cd239e285fcc6d217e31c2886d107152a29fc8608b551b5a44348228d93218e30a48838a851cc22fc4851909d190a43045cc8e13152a4114616908b14fe36b45aa8d931a96355c6af818b0226317467d90f71c56434485681151e55431e852891d185137466b085571ed232d46c650d1984e307c5e18bbf20ca26fc5cc8a6b15a2355c5e48db103be302c8688f691972331465a8c33215635fc6bc80211d6e34ac69b83b51ae2155c6e88ba91bb133ee5e58bcd17922d2c5cf8b9d19f530b68838a7f21822d546d68d9304d630a2822cc6d208944367598e68965729ac3918a8114fe2d545a583b304d63cb46ce8589190632cc7b04e619d6639a473c50d1937e2b4453590d120353ed65e58bc916963ed2883cd7721822e146368a131d9e441c6388b571642442c7308b2b221a2e146368a131d9e441c8858b2b1cf2069c616510da14a243473c8bf11b82357c621908b221a2cac73c90eaa21b3b747a782091d7204ec1428d8720062a1c54490f718523b747a782090b8a3d345f890a3213a442c64290650bd238ac8868bb91a421a6c863510d9bf2360c70c4b2ba2163acc734510b9d662fb48854e619aee2e647308e7918e22d5c5c28b2117e2428c84e8c8520ca26fc6a58c6d14263b3c88390c11aae384c76e8f4f041217147a68c2d214a066c59590c103363b747a782090b8a3d346368a13170a3b3c8838c711b822d5c59082131b0e433c70c4b2ba006336c80d8abf158a2b2c6d78df9178a2efc5c690fb16e6341c79c8b2b1fbe0452616cc6d14262e1476791072182355c30084b917ae43ea884cda70e3539867598e68a1ff43fc7308dfa98db3acc5f68c6d20723a1c36b8e1ca20f3acc5f6910b18e22d5c8838b851642370462191091cf230b48848e791e9e43ac76e4c2d84122e646bb85c51d72384c6148f4d1cf22fc4851909d190a419463690b32182355c6af8bcf1792062c135891d211642943fc89330782361c8568009117e2f0487b8e2b1776403c6878d111a423c8c6fc8d8d159a30b2885d0391c3a3a1c36b51099d6639a27dac2811f6a02ca883ceb317da441c81c8e1d1d0e1b5a883cc6d1426441c5c28ecea20f31c45c28dc1171a2fc4851909d190a42cc6368d8720ca2aac614510583d24322533cbbf178a2f345e488d117621dca67dc8d51e7a06241348fb59f6a38c467d8f12975f2f345e48baf14992aae4df872315a229b47968aab025a299c6028daf210e33147b050cd979a2f248664c2d8e4629b4796812d14ce36bc843903ea1eb2fc4851909d21ea32148598ad119521c8c8324c15982a30b47094c6d98be3acc5ab8d771c123d342e28b991cd2082473c90f99e9e44067098edca1832e1463890c10412171488090f521f2317c5ab8f4d1c1241148598bf12146427464290650e4638645638b8d170a39646368a6b025a419a881cc291c3229b4853504594263d1c7678a7d208943067a78edd21d643d47598e691cf1431e2b790fc94cf299c5aa8b4b150e082c6414b478a2e0eac4538b46a1fb2f2c5e490bb1e2d2ade6368ab71b9143e65c28b8d21d943d67598bed2072387474386d6995329ac72c51019d662fb48808e1d1d0e1b5a877c605218542fe30084b921c543365d78ffaa1ab317c6388b57201243b41098f8ea2032e1473c9039220239e45f890a3213a40e46428b851abe310c62f8c7116ae359486a8bd11ac22e346bb90ed1c2637d476e8f4f041217147a68e091782307c613906512a6433475c8bb9050a438c07f896f010e42ac84590d31b82361c85f8a8917722fc4851909d207232147a782090b8a41940ad823518e2317c5ab8f4d1c1241a46138c1f177e2f145e08d61179e2f2466f90ef1b0636bc5958b7321e232a46b8900f1a1a343c6888fbb21e932a64a982351b1e18ac5548d7f1e7635e466590f2a17f37e4690869b217e2f2c5e480090dca38947c18f1309ba32a285fd00f1ae2363c3158d7f1d6e42fc45590baa20342941c18601034e12e45eb90fa99e311246788f7aa1f743b46fa8d7717e2428c84e8c851886317c6388b5717322f145df8c1f184e419470989bf1dba3d3c10485c51d723d3470490e319b643ec87b910119b6384c76e8f4f041217145f890a3213a32146af8bcf1792105c3df83a7215636146fd88bf023e3f4c7f190ff203643e46b890fd158a30cc56c8d7f1b96431c75b50fda1fa36ba880d08b2202384c76e8f4f041217147a68df521822b1456590ff1b5e37e41408b731816341c7dd50c199b6384c76e8f4f041217146af8bcf1792406c6198d711afe35e40108eb7076a430418980c11b3638047f18dfb1da63b048558c0b109636bc6c28ad905ce372a880d0f915a638aa87fd0a3213a2b145698daf1c5643f65b990c4a1ef309c60f90d8a1f32fc4851909d21f232125ebc4b921da35dc0d3860107062fc4851909d190a357c6218c5f18e22d5c5e88d6104ce384c76e8f4f0412171475c8f4d1c12438c66d8bc5177e307c6139065137e2f5c84587bf2156) (q (ReplayFast.packedGroup 6 0x441c76290d5195a2fc4851909d2216321483282351d66298c73490eb21ae42940d39071188543566148ec514c62a5487590d5155a310c5f890a3213a442c64290bf1d6639a485290cb20ca26fc54290b721ae331480d8ac51c3142a65cc90a8955b31b4638813b050a438a531ceb31cf242c47344ec5a1d6441c6368a13214642746388eb316ae2fc47628b85164237048858c851cd2419411a895311020e3453190a5155a310c5dc813b050a35dc6c39003218e42dc6fc8d071a4239545cc8e131dba307c61390f71c5642b4822908b0d362a9c6ce8a4d15922dcc26e8a6721762b046b388ab1c860fa46bf8d791d6e338c6748f26954f42b42f48aa6a08b143c7808aa91c8142b628b83ab21912a9e7808c750c56199c8644e55a20e31c45ab8b8516422fc4851909d22163214832823518da37048758ec5155a310c09d8d8714260a1480190c71aee42dc6fc8a89150e2f5c8458b551df232646578eff19c643345cc91011ca9433604481790686439a85bcf4d0b8a2e6485b50c795122a1c8638e41195e43325ebc45b177234845eb4e5597822ee45268b730d0e302c72a8a67050234346ef4ef995122a1c11a8b5521a63262556cc6d18e22e146e08aad171a361a5ebc69b17ad2ab65468ec518e22d5c5c28b21155a2b145cc8e131dba3d3c10485c51e9a3862556ceb3221639a453190a517e2428c84e8c8520ca254c4df9107155a2fc4851909d2216321483289bf2196433a556cdaf1b3a432c80c8aad1e02077c77c4a63a2163b1487590a3213a2fc40d38c4314c62a9c56990f71c552a9e5c28ec521d612e48838c7117e2428c84e910b190a419411a90bf034e310c6368dc11b0e26fc75d8aa71c8137ee6cd83e30aae37ea84fca89150e2d5464c8caf20e1298e6388b57170a2c845f890a3213a442c6429065137e43ac85f8ec5034e310c6368dc10972361c63f8daf18162ef45b98d77070608d48838bcd17922e645e28bbf1c263b747a782090b8a3d345318acb1bf2341c6dc8557213e42aa531cbf1214642748858c8520ca26fc11a8ebb154e3902854d0a918b92a960a88fbf0c923c0463a862b0cce3a3a762ceb31cf242c473450f5958a336c80d4e5596e62f345e486871ca943ae8758c289e0b35f47824ab799663da2865cc1f184e432a875cb8d21d543ee65a877d1ed143ae8758a73152a2a0453e8a7f21f631b4851909d18e23acc5f88d871e8e42cc8858c851cd241943918ab721d629f46388bf1214642748858c8520ca08d46368d871e8e42cc54a90fb220e43d47628a8504d6422c759910b1cd22474852818b17e2428c84e8c850bba434487b8e2a9d8b438c6569070956f310c55b891d214a24cc8718cad218621b40ef8f611b5e32645638ec4956f31c45f890a3213a442c6429065046a1c8c6368a73152a2a0453f910719522afc5638daf156e2fc4851909d2216321483289531d6639a488389331a46429486b89a3196a31d459f8d71173242ac5e08c1f184e403c6bf86e51af2366c5008aa4956f438c65690c30f72390455b8f6114c53b162c48ec494c7298c64c4aa5989e3ada875cb8d21f62cac8598a6d220e31b4851909d18e23acc5f890eb123a2a9459590b318da428c84e8c7117e2442c6429065170a37045558d86954b310c5c28dc11b0e442c5438a89190a39a483290a50e4608d449990e31c822a940d68f2d19322b1c6578daf14463d82875cb2b18da428c84e8c7117e243ac7a782090b8a3d348569039190a41943919045170a37046c39103216541166388b57170a2c82875d0fb165642cc8759045220e428c84e8eb317e23b7460a9039190a41944a98ae51732384a572cae515c63bea822d10718da428c84e8c7117e242b481c90a5190a24cc3bc90e31b82361c8328723046a4112856ceb317da387474386d6a1d743ec6218b2b216629b459590b315a2428c84e8bf12216321483287231cb1310e6218eb904123d3c8758edc965731b45098b851d9d431e66f8efe9b2732b486b4dad82b22f5a6efce7b201d43ee7598e79216239a25ebc56f217742ec72e50c199c2405a71ace3518c9434e6578b8f94e242825aac1ad1c81411655b8aa51c8143360d68c98a20f310c8838a85219a41145aa8b8f2216434c5aa9045220e2a548608d570c02069c25c8bd721f5434e5f890a3213a321482290cd220e2a546368c4318e23acc83290d316aa3d3c8758edca1a7082475c8e69050a429486990e2971f2e3c09d8dde96ab3acc73c90b11cd141168859107218241145c68bf12146427464290650e462a0453e8a7f18da3acc5aa8dad1b0e3d1c6c98a6b1cd24294055891d1ed236746598ac7193216247965045a08a2fc4851909d190a43348838a9514fa29fc54290c11aae357c6368c4318e22d545e78bc91b5a431c6c38f4720ca364c5358b2b1e9e43ac76e4b2b84122e6475c8e1312663b748718cad1ed23584595908b215a3ed445f8baf1bf61df46c64b2b84d6322459550c7971e1fe46efce131bbe3ae2822ceb31cd239e2866d10b1852433410485c51e9a441c54290451732384c86090c71cc242940cd910d17e2428c84e8c85152a355c2bc8c5d173641944df90d7198a406c5628e189737357c5e58bcd21da43545cd8b9f173a27fc79e8d8504d233f464d50cda20e2a1482290c1218e3984852890d2116) (ReplayFast.packedGroup 6 0x2f4c5648b0f11022b9487d90c321de42ac6b08e891e320fa464a87051dde0d6c8734fb79ed6348c6e88bf1214642746428ae5220e08646278d011e1e3edc87388271e7a2b8c6fc4b219592428c5f38bdf1ae21a8c20c84fb1c7e439c700c8c3206d2b8e6708761202d37465958dd115c642cc48e8c2896572e345954ae3971a2b8a696ccab1edd2b8e6148ae5165642cc5368bf1214642746428b851aee43b457190b71c31429e0ac856f1da52b8e59590b318da31c4832872315c6429c8334e238a2e43fe1f48eeea16b18dc4908f009ba32e346e88eb317da2cac85990b5214a43fc7598bed216a429470e8c411b6237447b58bf11c4634b287fcc3b031630a285acbf1214642746429065185242d459590b31ba2428c84e8bf1031643dc7154fb797962f9c5e48bdf1c4a3f6c7868eaf05fa3cc2553cdf51a4234646fc8ecb1b9542d66d88dd11ed627746964dd1971a30a46d88eb31ba22fc4851909d190a419459590b314da3dac851909d17e21c8c85a8aad13ba38ac56a8e589ba339a48524d2d9aae2b9459590b31ed631b46388eb31a5a1c8c5c290ed18522cac8598a6d15ca2a3485b8a631c3134b66c38e69214a34b46bb8dc114d6374461481df04d6430c79e8f8f1a4643863fe8db6a16b1c8c5f890a3213a321485a8b2b216643dc7158ad5185229b472c50b5a0ca2b946968d77216e43b43918e19165642cc6368c7115c637046c390a714da30a2696cf6b1776441c5ba87b11a5a0a0485a4b2b98da3d1c8708b2a95c731b453e8ae3154d3dae7b58c2897a72f445e98f3e949b2e645264f6b9d662fb47b58b1b164640e470e8e890dad3dae7b58fb715ca310c87f8953137e1c8c7db8bf1214642746428b8515ca310c6368c711c0236bc5908a8514fa435c4d190b71996331465690f721962e34715901b203a43b46c390e315722afc5658f47212a37e46548e891a4e209c5a18dad1b1e109c79e4f6b97e2428c84e906519093ba65398ac5203640646638cc5021a3ba47b58e8f16263df2654cbaf19512c867008b8518e22d5c5908ae51aee42dc70c4e01937e3edc5f890a3213a32145728c43158a380486b8cc52196406a700c9bf1f6e2fc4851909d190a2e347004eeb9dd63b4a700cc71170a37045728c4318da361c86590ce9f6f2fc4851909d190a41947db8bf1214642746428ae5188626fc7008b0f15a6299c5728e0118862b4c58789bf17e2428c84e8c8519ce411480d90191eda04347444ce7937e2e146388dc1171a339a533cdaf03be22745338f69208a2aaa533cb8518e237045c68ae518862b4c4df8c6d1b0e411480d9019198e123c7bd8e889557331480d4ce795ca310c6368d87208a433a700ce01137e3edc5f890a3213a2b9462191071d662b146738e6921ee42947158aab150a29cc5c68a671b62077c6e88f691b3e33146dc4a6797e2428c84e8c8515ca2aac87d8a7d18861c8c5c2867707de31b46388d871e8e42cc5338f3d1b62077c86190d121c5339e5c28b8d21d938065c68e009b7335c480d50d1a0ea4342555cd57170a31b45098c711b823b3c55590b3171a2ef45728c43158a26fc11a910718da35dc6c390b71162433c6028d7119b237e46d88c0b1b3e2f446dc4aab971a31b45098b851d9e31c46e08ae518862aac6c34fb797e2428c84e8c8520ca3edc5c68ae5170a35dc87690b71c313db63028a73198e33146738f6c9987336c6024fb79f6e2fc4851909d190a2e346615101894e40da661c881137e2b946218ad3161e2e146728c6d18e24114867901920363bbc6c38cc3117a37045398f72a08b07a44268e889f6f2fc4851909d190a41945c68fb6a13f1df465a8f949f6f2fc4851909d190a2e145728eb31aee43b485b8e6921ee42947158fb71c31358e2408d62995342cc5688ca89b73341c5b98a7d170a2b94621910718da284c6388bcd17922f145df8db91762155c0e990ab18fa209c34d9003213e3cf2700cae5170a35dc85b8e1921d943f669390fc9f6f2e145728d77137e1c8c621910718da31c45628db11f6e302c5728c43158a2e146bb90b721da26fc391910718da284c6388a7d220622c463f8ecf216630148018bbd16e633646fc8d07104e36fc5188bc5177e3e1a7dbcd871e8e37045398aa71ba2367c6b8883112e2406480d810d19ba35fc75b4dd197a2384c6e84d9f96e62ef46058815169642d46cf82810ee636847db8e011e6a41147a14a4d949a35dc8804c2da17e3cf2732c4dd217543fe2f487c315a62c3c5f890a3213a32144df8881203640647778cc7168242547444cfd8d36366264dc1e9109a3a3a79ecd7721152e761679070a13f1efc84f50fd939a43f2872cacb19b230ca711ce2302f202248724b9f9c4618e42eb90e497372b0c860510d9d9e42ca730c59d1e1932266759026975f24748594fb58fda37aa571cd871e8d44263338b1314024422572ceb31cf242c4734510999d23dea6cfcb73102a367c8848f3e94cf42cc1358aa6a1f729cc87d4aa7a1662b1c654cca9216541160fd8b6c9cab250c77a50c78ffa42fe19c8d98955b2ab47114d2d9cf634b46878c56955b106427d90e4992f2dd43d890b51fa6325a875cd2118ad298e56390d5825a3cb287ec56f0ffa43f2849cc7116ae2c8462f90091f1e33fc5ba87b121260a048624ec58a2e0eac74451079852))) (q (q (ReplayFast.packedGroup 6 0x2cae5958c2898db0b945284b2b96562e146e88c6d18e23d1c6e88c6d142629f42ad910c9e8f361c7a38dc10c6242ca595cdd118da31c47598b2b2166369467f8b2b216629b46d88dd118da428c84e8c711b22317c7598b5717e2325c54d8db119fe2cac8598c9714da428c84e8bf1221643dc6428e2b20ca2b540c5872315412a6e6c38e271f1e442c87b8e691c562c3c0c58b851aee370485b8a7f15022a6c2088c4319323cf43fe88ed1a462fc4851909d2216321483288810e462b546e88d4317ce2f7c5288faf1cde3abc6b884190d4638fc70090e69d5f1ff46918bf1214642748858c8520ca22040ad8dd11a862f2c5e48c57001238947578f0d139a359c6fc8de7156610b470c4da59b4a37447598bed0f6a429470e8e870dad36966c3910b1cd2429439e8b851b8140fe005903e9f5f2fc4851909d22163214832888102b62ecc70c8df91b3e2acc2168de699332fc4851909d22163214832872303162b545368a51214232642c48e18a12735c471f4c979ba2350c63690a3213a31c46c88c5f16ae2fc46058815192e20546e88c6d214642746388bf1151a29f423b90b72126310c5dd910b170a321487190650e463ebc6d28eb11e79325e6c38e271f1e442c642906502b6325c6bb8dc1216e29fc5408a9b0822310c4ee8bbb190e00246eb8ed31ace307c6138faf21fa2fc4851909d22163214832872314da09ac52890a11932162470c50fd9e7a43f41da8df92182439a64bcdd11a86325a7d7cac71c3133fe7598e79216239a264bccff192d36965f890a3213a442c642906502b63acc7348dd11a862f2c5e48a8d0f6a11dc5c290b7214a310c87690fd13ba1ff46fc8c87001238947868c1f184e359c1da90c121cd3ac6536826b154137ce7398c2d8fda2942883c7e51b072c448134bd7860e3da26e8d10b171a37426cfd0a317ce2f7c8804bcd904e3882820cb1120812b968518be717be3dae32b90369ba330a46e88bf1214642746428f6b15ca31b46388eb3179a2e146bb90ed216e39a483290f71b3e42942f4882d084e38ac79e8bd71bf2360c5728bcd1d6639a46cf90a5084e3cf45f890f7214642742f48e2b1ed637445dc91071a460ce46168ec91b7e36c2616c009178235d26c1d0e3218637046c38a871512360c70c4d9f97e2428c84e8c85170a43b4832815b15ca43dc7598e691aee42dc5e68d571ed637445dc910718da31c46cf8e2b0eae3cf461690e31be62b945e68bf121ee428c84e8d9f1c5622cc85487571e7a3dac6e88bb9220e1a6c75880091d923bc46d84eb19ba23ac45b98db09d63441c6e88f6b17722f346ab8ae517e243dc851909d1b3e38ac3ab8f3d116642a45f38d210d36315c7588c7d1b321bb40878da51f5e35a476c4df39bf2428c5f38bdf159e44046f94c2d86721ff46cc8b731b61367e5f890a3213a32145c290651b3e37425e6cbf1214642746428bcd20c935968518be717be3b160939036979b2b945f890a3213a32145e68b851aee43b47598e6921ee3b147158d65216e38626b2cb0f1102428c5f38bdf1592388c7448667207a3fdc6778df09d8b3b145c28bcd1aca254c7b58dd117722fc4851909d190a2f1c8838b4b1ad636c45b98c0b185a00243728ebd1d923f4c6eb8fd51b363e0c6df90c51ac22f1460f8fdf203e341c8788d5f167e31d47448d7122123b4c87386ab189e33da616cdd11b622dcc7628b85179a254c7b58bb917e2428c84e8c8515ca441c6368c71185a37446d88b731d8a3acc5728b8521da39a46bb90b718e231b45e68f6b150e2a2470c8ef912a63dac6e88bb917e2428c84e8c8515ca441c6438d71219a4424744862b216a3c0479e8d5f217d3be68718ef91b063d0a616cd871b82268c86190e3190e35c48668c751abe18dc6164f439e7a2f5c6fc4ec597e22b945c290f718e231b45e6888112a61e6c6e890a3213a32146d886870d76137471590a91e7a3b147a18dc11b0e0af47808d8f0cce24f474480551b9a1b045a24f439d8a2c3c4a989a321ae363c66587ad207a3a22590c65718d52ae6851909d1d662fc473490f71c562c3c564870b1572379a77cc96f1df12f3644080dd02b63dac6e88bb917e2428c84e8c8515ca441c7598be7179a2f245a58b851aee43b485b8df51cd243dc8528db11c322dcc1938d9f1c562c3c5648b211e8600243728a291cf63b247e98fd71fb232747ee8d9b1f96327c61b84d71e6a31f46078bd316da384c76e8bc1184e3d3c6b482091db217141e98aa71b0a40445728b851aee441c75990ed1cd242946e88db1064e3dac5f890a3213a321444090b71c3243dc6cf8e2b161e2c845dc8f431cf6135c5e98b4b00123f5c5b98ec91e6a2db464e8fdd17ce309c6b48ed907a636145e48bcd1fa6303c63e8c7118da209c34d90e31e7a40741d38dc11df2361a808cdf920223b2c7458b7906723edc79e90ab0862064472a4f439ed6441c5e0900c9b3f36c41938b7315ca35dc85b90ed1c3231c4636815b1ed62ee45e3910714262f9c5a58bdf13ba302c6cf8bd10aae42ac87d8bc1178a40340048e7b1d92375c7eb8fdb1fbe135c79a8f431da6341c5b681fb1ace37e478e90dd1726400a654cce3071a08d44c884171e4e332c77f4d6399be405279fcf191ac63cfa84acacf0142405a72ec69b1cb92ae68518be717be049c81b501da20e) (ReplayFast.packedGroup 6 0x32046158c2f1c363d447fc8e931a4604b45638c1f0a26350c4998e6f152e3c6c1358d5f02fa050c77a8d8508e23f1477d87e51685320654d8c811cde1ed454b4ead98ee339471788b11d5a2bf470b86b50e2627bc02e8d2711f63efc7f38b051f8e369480c8d8d1ff233148028c9b1a023fb434b8e7f0a722edc6538fc296eb113c7888e631a07009c7af4f539ca23ad45ad802717e93f0e78d8fc19a0e20e40c08e511f123a94626884716992d0e3338ffe94ab29145218b211f4d40ae6ba8fd1801228a47288eb516b6009c7e8507d8ffa05bc6918f0f107206041a68e251f02366c6d18f1320fa35d4805862117521a8c8154aa99aa21c4c4f78fbd1fce36346538d4f9a020acc5b44abd9e3620e40c08abd1c4a05cc8144abd9a0e20e40c08e251fbe23fc8144a979a7e272434b8d85200a11c43e98a96a0f72c745928af120f539be8518e6e96d305bc6a08ecb200a1a5c78d8839069a38947f090851a8a2da45598d671e2d2c8629c8a7116222c82817c151063e40bc55e4fe794e2002c65b8f92985b2b1c0898c2c9f433a9c78950c59d6a381257ec47721a93f1e56388b1175f11dc6024ead99b22b1c4588477180a3ab486a4dad948a395c7a58dad1486291472b8a59151a36c45218a451cae416451f8dc316a2294c8298c7b195e3d2c6fa8c2914e22ebc5cc8e13158e32bc5228e571e9637d46148a71148628f466f8fc71bde2f045e190812112156c0968afd0d6a1c4c4f7805d218a3f4c63b8fa11f463ef47c98fe72116401468c9015202e353451187891d7e29dc79d8d451ace357c6a78d3f155229546488c5d04ee142c5a14fc79486305c7518c6f19be2e647098e1b158e32bc6148a71148a28f4844855b025a2bf435a871313de01747e390c518ee3e847d18fbd1f823f0c7c98fe7012e422c80b8d4d0f72288c163878900160e5c75f8a771e763d4c6b38d8d1abe36146a78aa912ca340c52a8c5d0a162dd45ae8c790626392c0438d9b1e123c8471183ab1a7234dc71b4baf975e37bc70b8b8517824204844855b15fa27bc02e8c771f263f9c5d98d210a723e0c58b908b200a36a4277818d1d492ebe521905e9b5b319c6d64f7d8a7232aa6d6ca4320bd2a367a58df5151a42025a1ce2516b943763918a7321b92e4e3918cb314e618c45638f6121bb3da44368e589e3b29b41358aa0982f309c7db4deb822612a46f54de39a3a378a611cc232022305c2898d7b163a35e272ac0212191378e34b8c8096db0f7c5b68d7b9af62c6c6f14b6d964a31445b64fb7985e307c8088c9d1d0d3a2e6578a710c623d843dc8f68a03b2b34843501187be1b5c5b68e1c954f34845ad4b6d95e231846424e7d95923a5444090ad0a1e39f2607c7b50e7a419a81bc2f3206d39f671f8dcd161a2c2c1f48e7c9f9733544978eda9fbb0934161907e9c5f11dc208907e9cd72c6c5918e2f1cd531b65638c6c9be72b1c6ab850b1be539ae7a88aeb15e2394c70f8e6aa0f741ec7a94c9d963a2c948644b79973235dc7095023a0463e227d4cfa91d3a2de25e9cbe917462f840048e7b1ca23f6c26b8a7b1e922f4a7ecc0f50102419a7ebcd87195a37025a2cd8712d237027a1c7bf212d3f565d18e51216a3f5253bceff12b63cea581ccdf202e3fdc5818df095b32bac63c50b3877a42cc56c4c1b9ab23c7a7fecd5f1dba0fbc1aa85651ffa30d44e48d011e35371e70685c4a0a7414c5278dc69eab2b0c80b4e2d9f0e30347c54f539ea23d4c7168e6b97b237c2862ccaf0e2627bc02e8fbd1f263f9c862502989de3a647318b4c9df7210c72c8efb1f8e025a5bacb750f621de41e990290e3639aa67ccd5f12de105c81990e7064e069c6be86a31cf6135c78c4a59841217147a6904f14b2395a58bc8b514523c127cbcd211746386c6a181a71c8240cc04390e71abe25bc07f908b1b1a0acc26e869b217142265638a69025a156c79650d5958e29a486a4f059e0a35d2700ce01164a422258acb15162e3e5a7eacba3169239447ea8cf9151d42d669090b4a05b40b47cb4d7b9882144c1ef8e1d1af63d5460d8c23164638e26f1c5131bc53e7e6568a7d0d6a01747cf8fe714ed41b65618cdf20d942d685a8a8ea17f3a9485ac2fd14f53be66058f8699ef137459fcd210d3637a25bcce4f192202945bc507d87c641f2878cc0b1915407e80b8b011f3129de77f8f3b12b629da862ccdf202e22a475f4f8399ae14d479d4afd825a22c457e4fd399be3b2c29a8fbd12463cea75ec8990a6a426e66d909b180943060ad90169e670a148608f329c6733645618ecb1c662b62737cff31cde2bac8444ed996e60c9c3008c7c9ad32dcc1428eb121833b2469180091ae943f60f4884d1d11321e6bc80211d6d3ac626e8c7c9c0330ac6138c1f1ea642247498b1d1c713abe2b88b671e213e467c88f8d14ae292c72b8f4b1bea1f547578a7d152a389c8718d729d5f41646b98b85200539be6208c2f1c3a31e264bccb7192d3b3e5c28ece9f5f07a474450a79816429a64cc37f1ec1320e4f98c829537340410c8f0e992f0dfc7c950a395d231e2636c7ed18d933fe2c48f2c9b4b334c56c4f4993ba1a8c7764c799fe617547fb8bd918f140ae8158f889eef2c5458b8f7698df31bc7a490071b8235ca859c6f92025443676590049e8f3e1c3725053a0a6371a6e1d0531b85)) (q (ReplayFast.packedGroup 6 0x54418f8fbf1d5a3fbc32490831f4634ec16f8c5d0af20af46c7893d0cce318c0a48e8ea107373c3768e9d1c6733645628e33202a40146a28d1d21053bbe66c8c0514aa0542755cd5711622b1422d83fb1b6b39fc62e8b0f1b6a1f0c3858eaa9e1733047854eab9d563bba815cd2120553afe61581971d7d38565da8ddd1b522dd40078b631b9d3bf629a8efc9a2330ac5ad8eb51d7f009c6c5507b9856307c574907a9f3317a471f4fe797ca381275eca430cee0fbc7038a451c1a17147a68e0914263e445cc8e57151a384c70d8f4b1bea2d445298a5920a631ec7e28c1718523af46a18bc12102417c44c80f51bde31dc7378bb91fce386c6178c1f1cd630ac5e08caf14e22b0c66f8f991d7e357c6888e149fcf385c1248d211aea0024764909b064e36c2688cbb914e2173c06a909b0dda28c400781d31f56366c7188da31afa343c6888d19200a3b2c0ab8fe71f2636346a68f231bc23c4a84dcc7d16e636c285fc18d1a3642fa75eccaf148a395c7a58df516a2294c52c905318f6290c5468b99185229c47e28bc1185e2f0c615908120be37bc75e8a4320be37bc70d8c2f183e39ac5e18bc1195e3d2c6148a71182e2ee484d8e1b185e307c7358e0118562f0c5df8bc5178232bc5388ac31fa6401453b8e14a137385c1248d212136348470d8c2f183e39ac521905f1bde30ac5e18bc1195e30a45388a45182e3d4c13b80091afa39bc6b690051f0617b4655839720f62bea84dd08b0a723e4c3af8f83200a0634547838b1b523a745148d6d1afa39ba75ecc7719ca336c5628c7f11620c7c75e909b1956401458a8d3f0a72385c8458bb51a3606347a98277192135b60c68c911c9e34fc4638d6d1b0a27fc2388e41085e1d7c7ce8fa51fce2b846ae4e15a11614e45908f6320f6295253bcdb10b9e34645dc8caf1c26386c5b984dd14ee38540d38d7d1b2a3ac253bccdf02ae1d7c80b90151e763bfc53b8d671a8a34fc6af8d8519221f8c5824f99985e307c7358c2b195e29c45228a430bda1d7c655839720f63e62582c27721bf38947884e1594e23f9c7c98d8d1a9a0e5c6f88d09181a31347ef8f591c2a002418488550d86437a58accaf197629145218a41063e13547f78b15160a407c8164dad9772173c6908db11d62074c6d18bc11ae93f167e28dad1e9e2de476e4dad9b5a29f45218ea3148a395c7a58c671b5a29f45218a451cae3d2c6fa8e2716a2294c52c905318f62a1470d8c2f183e39ac700905120ca30ac5e08ea3196632ec7a88c2914e62a5456e8ac71992385c649826b0a723e4c7f689ef13aa132c6368e59160e350c3188e2f153a3e3463b84f51c76349c47d8bb31aea2c3c5888ff9001237c473f8e5106be3882649ca451cae3d2c6d68a7d14863a8c52c90511992385c5638a851852305c8458c931a4e41dc5a88a5314b2414c63d8a451cae3d2c6fa8c2b185e2f045218a851c362a54717873d18ee39bc5d98fd11af941de6968db099272b1c53e8c931f2218c46968db09f8b3f147a78b791db93f165a88a531c5229648294f6582de1ff46234d2d996629cc6968e5913de3e4c3dc8f9499932b1c5428e1b185e307c7358c2b196629145218c2914e6332429c8b211eca41ec7e24cc998522a145cc8e13182e422c6d88a7d1486291472b8f4b1bea389c6648f8d158e2d445298a5920a631ec7008ea31bde32cc53990770e262aa47de8d1d221941de6168c5d20ee142c51e8b5114a629648298c7b02de291472b8f4b1bea2f0c5df8a43150a386c5398a951a9a002c1cb8a231b1a329c6f88e591a0231347898d091c5e113c63b8d231a2d28f67c98fed02ae132c7658b07200a347434b8a3d14e632cc7f689d502de41946158c2f178232ec5428e1b1ea22b7483e891d031634b42b08e6f1a863dd43fe8b09188e3fe41a68e7f1b462eec6ba507d9c0241946158c1f17862efc6178bc1150a386c7a88a7315ba39646a1873d153a39bc71d84f50ffa41f47fc8b0f1622312c73f8df110aa2f7251ecc77082234b472c4cc9958e29cc3188cc919be28f43898f9f1f7a3b2a664ce591a5a36c264bcf9302ad34b66598a7303be288c6964dad9b5a3d3c5bc8edc9d5b0d5c2b38e8e9bff3d3c61a8e071bfe380a6d6cb5114a629648298e29147e290c5228dad1b86395c7a5905f18ce2b1c5a88a5314b2414c7148a43148a395c5468e1b185e307c735905f1bde3d2c6fa908120ca30ac5e18b85177e2a647a88b991c2630a45388cbb148231ec7568b5114a6414c7148a451cae3d2c6fa8a43210204b45638a8d1c3630bc60f8e6b20be37bc6158bc3177e2e647098c2914e232ec5208c7b182e348c64b8b5114a6414c7148a43148a395c7a58df521022e645468c7b1b62348c521905f185630bc5e08e131c363d2c60b8c29199205bc6a88d23025a2b1c521905f1bde30ac5df8c2f178a384c70d8f4b1482350c49990d50e2627bc7638fbd1fce36346538d0105662da470b8bb31cde2a5c55e4cc9999205bc6a88d23158e290c82f8def1856307c5e18bbf185e2f046a08a7114822aa4616901d15423b3483b8d571cde1ff483e8cb91eca3ef476590050d2e311c41c8181069a38947f08f13210a18840358b4c9993385c5d9902a992f422c29c8f1d0d6a1c4c4f7805d1d8e325c7c98fe91b1a332465c8b0514aa385c47d8bb31f82) (ReplayFast.packedGroup 6 0x3fe47a78e931cae3d2c6fa8ead210631dc5418e6f1b622dcc1938d8b1f8a305c5468a851c3630a45218a711966307c83d8c2b185e3d447fc8e93148a2de476e8f4f1cae3d2c6fa8a7d1d4638e4756908318ee2a0c737851320ca38046d8832716e62b1464287391bde33647d18bbd1cfe2c8484587fd1e6e1ff41938fad1a56317279bcf37001e074c6d08c9f1c623f9426b8f65162a3cfa6c5ce171a0e2ed46938de91db2211c6c58a309f472b1470d8fa319b234748028c97125e3abc8454a83952a2a1454189a31dd13ab66158c2f150a386c7a8907b1ff23a4c60f8a831a860a143008c771cde3ab44d18f949dd33f747568f959f2a13547744c9794e214e464b4e3996f22a345218a7d1d4619dc1f78e07148a38342e28f4d1c12284c7e28edd1e9e395c7c88f4b18ce38e46158c2f150a386c7a8907b1ff23a4c5228edd1e9e395c7a58e0120ca307c5df8bc5178232cc56e8c2914e232ec5218a41182e295476e8f4f01023dbc6d84a559cde36c45b9832714aa386c7a88ff918522ee4560908b1ec6385c1248d211b2a426a52acc7719b62b144b48a549b2b36546ba4ac197722dcc2e7902b1d62385c51881d31586368c5608d751a1a3e1a71cca451dba3d3c72b8f4b18ce350c6158c2f150a386c7a8907b1ff23a4c5228edd1e9e395c7a59065183e32cc56e8c2914e232ec5218a41182e36c45b98f6f1cde069c1c18c7719b62b1452aca551cfe2ef46058e39063e3fbc7be8e17211609245df8bc515ba29c426a8fef213e385c6c68d071d7e0acc1f18bb101823c5271ccac519b62b7461990f51b4a38e43028b371ee232fc6664a55958a2a145418b0f14aa054418f84d519363fc47ca860503be43fc71c4f6f985630bc5428e1b1ea241ec7fc8e931c02419460f8a451cae2e646598c2914e2268c7b88f6f1f2a3b847be84d5211641e426e85cf16e63d2c60f8bc3177e2f145e08def177229dc70b8d071d7e348468886f51bba36a47c3844f001e1a7c7f3507998ee3ab487a4fe79b9e2d8c6324a55958a336c6198a5521e929de5618ecb14ee4012546ca8d1e9e2de476e4b29961e1d5c5944b158cd6376c6238f5f16ce17c47884a5583d238e2590cac51c3e2c8264bcc971d953d8e29c8caf14e22b0c52a8f629a07003c6d08da91baa065c6814f7d995e29c47be4fef863e3fbc7658b14958329c45608c0d181637c473f8c6b872e129c6354a8d951a290c5228e571e96319c82f4d8b9b1630347c350a3a1463fcc7f39078951b290c5228e57151a386c7a88b991c263d2c6fa8b5114a629648298c7b14823f142898c1718523af439c8a99185e2efc5c28bc3183e30ac832908120be41ec7358ff91c023a4c80c8e1b183e30bc7358c2b20f63d447fc8e931486417c8328a451cae3d2c7e28c171852350c142860118ee39bc5628ead219e054418f8ff11dde2ed45de8e171f4e39fa777ca45050a31dc6a190cf11622b1470d8f51185e3fe4521905f18562f0c5df8a9916a2294c8298c7b0e722e647098e571e9629046148eef1732384c6d88d5711622b1434386bb1b693bbe7778a45050a31dc72b8db11a86290c82f8c2b183e2f0c5df8c2f178a1ce47a58b731f7e385c6838d271a221bd46ee8e151f0e19ac46e8107181a408a777d08b084e3bbc70b8d27154a357c1aa85651b0a36344e48d011f8540668418c77158a22c480c8a4320be37bc6178c2b183e2efc5e28a990e722e647098f4b1fc222c45628e1b1ea23fe47498c850e723e6c5d58bbd1b6239fc1938b2121161ff47898d2b1f5a3cdc00781d31b42327c7188fe509ae3cfc7b24f13961e336456287391a82386c3fe8c5d1e6e1bb40078e9d193e38c454d8f651b1a2d945b3800b210a3c44789892f1ace2fe476d8c451be23f247f78f7919de31627cdccd911622b1470d8a711f463474802892f1d5e422c29c8eef1d962a7c47581571f363c2c7c94fe19c2e341c5da8d271fc2426c00781d31b522f545e68db1108e2dcc6c58bf7176140667378fdd1d5a406469d8a431e9637d45c28e1b1cde3f744588ac5183e30bc7358c2b20f63d447fc8e931d5a406418f8ff11fde0544832905f1bde2f0c5e087391c263bbc8458eab1ffe39fc5de909b0dda3a747194d3b9c2e2ed46938d3b176a30ac7558e531a2134ee8458427154a357c1aa85651b0a36344e48d011f82311a7ffca4514863e9a7f0c3271b61394e6d4800f21353cfe7228b671e320cf47894fad8ffa0c9c39c8b5f16c60b7c6238839069a243c6fe8e251fca3eb426b8f131c8a0cf479f4b219ea22c846f88bd91ca5317658787391a822d7c5b18b6105be311c62e8839069a1c2c4598e251fc23c448428d67125e3b6c7718de69d5f34ac39c80d50ffa426c0078c9f1c623d945b38eaf1e26359c6a68bf91db637c47e48b1118b233ac6778ffe9f4733645628e1b1ea23e8c39c8d4101aa1ff484d86ed001e3a7464f8e3115363d946c68b6516ce002c8428f111e2624bc6b38bf91db637c47e48b1119e631627d1d08b164237c45ec8e52a1073804617906518562f0439c8d23177235d40048e512106321470d8f5115863e8c5dc87391ad236c27d1d08b164237c45ec8e52a1072f546d88b6116e63cca7d3cb0f0bd238fc2538fa69d5b0d5c2b38e389f7f2dcc4588ac51486417c6f78bc317822a6439c8cd9180a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c705906914fe33fa656cdaf195a395c7a78edd1c26319c5cb4cada0f6323c6148cad152235cc6568abf159a410c7ea8d21022a00245e08f0495232b4463b8f4f16f23b72544cd731512361c6e08a7f15021c5a544ca8715121c5a656ca6d0e4641a43188cad1ed2077c72c4d6395a236448008a911ac5329683d8c8f1e96395c7a78b791db933fe3188cff0e2d41a67a58df50faa382c6b98dc120d2361c65287169af741ec70d90311dbe2fcc6bd903b20ca3212652c55b1ac7082c79650499a6e3d6a7e2cfc51e9e2de476e4fc5971a3f1286ecad114e232cc20890dc9f8b41ec6478e571f8a2d24824907b191e395c6b1907b191e395c7a58df50faa284c7c88ca51b61358e5c28f4b1ae636446b18a7d18ce40026b1cf4b14ba319c63750dda1ba3d82652d07b191e395c7a58df50faa2e647098c2914e2386c6b98bf317d22f845c28c27194a3edc651903b20ca43dc391903f1ac636345638c2914e241ec8188c8f15fa3c745508ecd18ee329c6ab818b2066348c6d64d639b0e37046598f61072e3fdc6f84dad9c56155c6db4fc59b623f147a78b791db93f1683d8c8f1cae2d248248fc520f6323c72b8f4b185229745c28ca5194641947458c6718dd3f165c6907b191e395c5a4904920f6323c72b8c291e9637d43ea8d73170a329465190650e463a2c8449066a0f7309c83d50b399a642ca83dcb8d20f540a67b288ed0ffa40a27d0c16f14e21c8c81f8c2d1be630d473988dd05663a6c0928fa0982f40fc61a4a8d902a3b4a814c83903023894814505f995e3d8263acd5f18e941ee83d905f1b612a165388a84a0bf29145bc8edd1e9e395c7a58d771486417c5468c1718523f146d68c669bc72efc5e288ff02e63e1a6d6cb9517223b747a78a5920a631ec5228e571e96386c521905f1bde30ac5df8c2f178a2f044df8dad0e722dcc6f18e1b1b5a2dcc5ca8b911dba3d3c52c905318f61ce46a08a451cae3d2c521905f1bde30ac6178bc1137e13746b48c771ac63b747a78a451782386c6d68b95172229648298c7b1486395c7bb905f1bde056c7548d1d1d964012754cedd1e9e291439c8d6918ee336456184dd1d51358e5628e17176a349c7a9883904ee358c6698da52166350c6cb8de916ca3d926f1ce3d1bc6385c6838bb51a4e354487d8e2d1a4e2ed439c8d751e6600245b08e9e9c5b31dc5628cd3077a42cc8098e2d185e0c9c3438ff315b2428a716cde918fa211c7168a30a147412c87e90a2a1f7350c1428c771a9f2b146d24d519a4e35048028d63031a09dc74fce511d85378e5ca8b9114b2414c63d87391a82291472b8a4320be37bc538815b158642847bb8cb9198a3b2c80a90051a8a34746f18e9f2109358e802818d21093aa66a0815b207e405c6c68d671d5135a65dc8d689eef291472b8f4b1bea30bc5388cbb148626fc6a182850c0231dc672907f19b243948408cb31ed2435c7bb86051d12428a6d6ca451dba3d3c72b8f4b1bea29645388a43147e1c8c6e18ac71b5a3b747a78a59147e370c5228e571e9637d45ca8b9120a631ec521905f1bde30ac5c28c2f17821c8c6b18d51158e056c765903f200a36346538d1d1a9d358e70b90d51cae3d2c6fa8d431c5e40ac63b4dad9c7a14e478e8f6119664202815cbb320553f165bc8edd1e9e291472b8f4b0cee0fbc7038d771c36290c82f8e0d0b8a3d347048a1318522a3460b8f9121a6422c6338a451dba3d3c72b8f4b1bea2e545c88a5920a631ec521905f1bde28fc4df8fc51b862dcc2e784dd1b5a3b747a78a59147e291472b8f4b1bea3f146e184dd172a2e448298c7b0b9e32bc521905f1bde30ac60f8bbf185e2f145e08cbb137e350c6b18e1721f62ed46a184dd172a2e4452c905318f6173c5b98e5718562f0c6178bc1137e08d463f8c77034e34847a9827700120c248078dab16be2d847528c911c2a40146af8efc9b572ed468384dd16e6307c5df8bc51b9e36ac5188ef9191543ee8408add21ae43bc87d8d8d05663afc5da8d0709ba173c5b981a71a4243147a986f51c2a00241848f870b3a43c48074ebf98ee336c7bb8ac5185e369461990051d12346c0c68ebf21460f8c7234dad9b5a296451f8a451cae3d2c6fa8fc51b8613745ca8b9120a631ec2e78b731486417c6f78bc1137e056c7658d63200a365477f4dad9c2e2ed46d68c7d18ee003c5628c7f1b52420485f89691b4a401277fcc7718fe3cee4b490809b2b2ee468c8d9518f93bf666b8efc9ac7296451f8a451cae3d2c6fa8fc51b8613745ca8b9120a631ec2e78caf1486417c6f78bc3178229c44df815b046a2b0c66f8ecb1ac63d8480b8f3b1dfe40146a28d4d0f72359c69f8d5f21863c54840844f18fe3ecc63b8d1919213f1652187231d1642248404d9796e62ed47588d97218939568738cdd203630cc72a4d2d940a249c7c5507f958633644588c04a1ab2b1c52190d51a5a41fa71cc44f0b9e116c2b78b7502c63192542c26b1cb13ed656381131f692a3683d8a8d150a386c71c8fc5185e307c7354fc594862a3453e8ea3148a3f145bc8edd1e9e395c7a58c669c732e545c88b791c7231ea83dcb9517222de471c8e289ea3414c7144e399dba414c7a78a589f8b3f1471c8739151a2a1470d8f51148629f47518cb3185229c45228c17178a30bc5df8c1f18562de4832907b1dba) (q (ReplayFast.packedGroup 6 0x35dc5bc4bf39a023e2283dca73196642825bccb8d1b622de483d8bf3170a386c6138fb7207643dc7678ca31ae632946fa87d5183e2efc6bd815b20022a2c7c890311f8a3b7c6478a5d17422fa45d18ba517c22dcc8458fc516e62de483d8bf31c36309c7db903b21ee3b3c6518c1f177e35ec4df8f9120622e845d18ba518520ce426e8b9706722fcc6138fb7207643dc4df815b20622fa45f08cd915963b4461f8bbd1c56440456f4c3f959633645b98bf3184e3edc81d90f7177e056c8188ba117d22e945f08eb114623e1c6058e2b22022b7a5cbcb97176a349c7618c3f1bd21bd47158d431f0e2b4c72a869f2171422e8458f6b172e2ed476188270dea36a47c3800f18163b647158c6720663b1473e5067858609348334cf1962633c27b5cbe917c233645658f6b202d42e633590b89da32b2c66c8c271f6e350c300901b219640ca5bcd07b16f23b747a78ecf19462f046bd888102b63e447e28d3d191e2e8c6148c771da20a146918d7500121b9473d8e5109ae3b0c5cb8db11d922fcc70d8c271f6e40ec87b8c1f177e40c45d08ba516e6378c7ef8c7d1816012419c8e2b21162b3c5948ae31ae242b48739033061a3c627c8cb8d194a37d43ea8a1320f635cc7c88fc5160632946fa87d520f6386c76f8c8f185219dc1f78d7b170a2e9c72b8f4f1dba3054709907121b62dcc6d850db9102254c4df82351b622fcc818903b190a436c6128c1d1e9e37d43ea8d731d0a342c26e869b17e640c481d8c8520022ed45d08ba3174a2f1c69090b519ee30fc37a8d43034e38ac7c390330d3e351c6334d0b9d722d1466d84dd0d36309460e8bb517464414715856f181630fc6ea8d0b0dea37746d48de91b4e0c0445a8ee7214e3ce41598831186a439c6588b9ca0e3422c6d88bf32076436c6128c1d1ae63a1483890d315122fcc818903b190a436c6128c1d071a037411a8bb51ae62fa45f08d211f2e350c7ec9033064e2f4c62b8d7113ba1a8c71590e70eae3b1467184171dee3c9c5328ccb1e513e5e69090d315122fcc818903b190a436c6128c1d176a35cc7cb9033034e0c9c5e98c571ae227743518e2b1952439a838ceb9168a336c8698a8917e640c481d8c85137e08d45da8d73220a3e5c715903318161a1c83884171c8e357c20b87bf21ce35e461a5071a0e22d547eb4ba7a0f62e148008ca5174e319a7c8d0e31f222e1c87c4e479a52439a6bcc83103de34dc6ec510595a630cc882901a9a8f42b42f48b0f1a8e2b247118e3f1afe359c6bc8e470cce31d25a2c89916893ebe5698c331f5e406a61fcba117462e9461f4ba7a0f62e148008def1ae632946fa87d516f23b747a78ecf194635ec7e28b031c36323c61490ef18ee2e9c59f8b731b612cfe11a8b3f1b612e9e8458ba716e636c25d3cdb121a62a2469090011bde35cc6138fb7183e2efc5e08235176a2e9c5d08be917462e945a48be11c82350c7ec8d75206600241bd8e7b064e39447ed8fdf1f52135c53d8c0b009240147a48eed19f2335c1bc8f19212e1c146c64e41a1a62a248008def1ae6309c7db8c1f177e2f0411a8ba717422e8c5d28b491f2e40cc6be800906f63f7c7d48049200a33e41bc8e409f2f08d44b78b551b0e364c6e050ef937e336c5628c7f1b0e37044b490ef18663a2259fc4dd0d36309c7db8c1f177e2f045cc8b79176a351c5d38ba117462e945a48d21167e42d40d38f970dea0e2c6ee8da91f0e3ea44d28a29181640148078a271916361445586a7169d30fe2b78c0b187e3752581cb8d194a37d43ea907b1c3635cc6148b97170a309c6bd90e31f6e2c0c63390019ae6364452e9000972f329483d8d73191e385c8218b9721f2395a637ced31a3e3ea41084b0382b62fa45f08ac320da2a245388caf16063d82847ccd3211d40068008a7d18dd2d3e57386f5177e378c723869f13a23e1a767cb8d194a37d43ea8a1320aa2a547674fc59aee2e346528df50faa3f1483d8b4f169231ec6b98e85191e2d4c6148b851af641543918c3114da2a246568d631cae3d3c76e8e13172e40d45f98edd1c26386c76f8c152076436c5cb8bd114da43846e98c66a06b3ae456890351e5a16246334d63995a41ec7e28ca51bea1f545c28a8918522d3c5a48c7b16a641546188a6d1af61c8c6b98c8f16f23b747a78d6320f62de476e8f4f185229b46bd8723194a37d43ea8d73191e2b1c2c48dd31e5a355c48e826b0316350c8458d4120f6386c6148f471b6135068358c769ac7358c5f98e1b184e3edc81d90f71b5e37d43ea9055183e2efc5e08d4114922d3c5a48c7b16a630c48188d73174e2e845d28be11a4641a455f8acd15aa410c7158c0b1b92309c7db8e1b1aae24741358e0a9b9337246a18c0f1aea40cc00486e5145239ec40a8e511fbe135c6298ed507b239c410c848718223e226e4ca6d1ae636446e4820b18ce4002834cdaf1ae636448348a6d1c36082c5508f2d1aae2474135818b1a863d1c845506998ce40026b1cc7718ce358a870cd231c3640c46ab891d04d6062c819908b21c238aa705d08b206624cc7a3cd23178e40c45f98ba1174a2f046138fb7207640cc87b87fd1c562eec6db8c0b1aea0f647a34cada0f63f146528df50faa2e145a78b4918f62d4c82a8c311af635cc64790e3195a35ec3918c2914da41ec6478e0b1cae3d3c5bc8edc9c17) (ReplayFast.packedGroup 6 0x39e46e88d43104e39948548fb71cf2399479e850f17e2321483288811ad62ae461450a9a1521aec7788af71cf23cf46a5882716e62ed46b58dd11a862f9c5ef8c7d1462003c6cd8fcd1dda313c8558e871fee37c257bc00f1b522bda85dcb8d1fb139967db8db11cca352c4138d2716e62fc46429065071a2ed473c84dd217633f44558d5f11ba2d1c70990ab19da3c9c66e8c43178235a2732cd4b104e349c5da8e791ace35947328f3c9fb337446388fd921c540de4e68af699fb352c5da8dd11a8633f26a5cd4b171a2caa858c18b1c7d352e6a590b11d6639a473c4d4b9a9640dc7db8d991b3e40e46cc8bf115c6323c5678d57110231441fd84dd215236bc85e8a4c98a3314479e4c8f97e240e48328c8495c743dc70f4d9fa0722fc46cf90f71c3d36663438db09a97352c5b98db09a97352c6cc8ae3206e2b2c66c8c8f15ca37446a18bbd18fa003c7188bcb179231946b38acb19b22fc48858c8520ca056c56f4ae59e7a3acc5f8910b1cd2321457290c120c9352e7598bf117da352c70f8c3b207243da76ecb8d170a43b26a5cd9915c640dc6a58edc9b83361c6e04ae39f6e39e26cccd9915c62ef46478dd11a862f045c28b8d1f6e40340048ec91b7e36c2571cc431f6e39e2545cb11151540366e88d4318e22f9c6ba900d1a4627748718fd91c3536667598bf117da366457190369b33387c61d903921ed2b8e7db8ae31cf2310c5dc8db1191e37446a18bcb17ce2f245ef8b731d6236640078e311f9a31942638f3095c72b8c7db8e791e7a310c6288bb9191e37446a18adb165a3a445a58c5700123b2463e8b731b6131465678be702b6405c6638c291c123fdc6f84ae395c6314481b4ae39e7a3edc73c4c8fa06e323c7db8e78991f323c19c8bf11e7a2e145c68fb721da40e464290f720ca38645618ae297332e645758dbd2122396c5f190d9211938165cc908ca0cf2be48334fd995f23f6282acaf920a9386e7028e1aa207371c88150ab973242aa871caf921c5383e5cc8e0e9c3f38ac70f4adb95b6387a6c3caf91b0d37e66e38df8a0072e646de5011a022400a835caf920d53d166e38f449c33371c70c4c85990a387a571cbed1d663874572815b202e331c5f38ff71be2382461450a194e24282628ceb317da2b942188c3a973f336456590169873387c64290cd1c562e7c61c4e919ae23a4458c8b0d18a222045948c2898a3387c70d8acf15ca2fc481c8c851ae22f9c2898c51083218e47028eb70a1e2b8c7718e3e9d23387c70d8acf15ca2fc481c8c851ae22f9c7488b3516da387c70d8ae517e240e46428d7118be3acc52f8be70d46175c7028e951cfa22046044b6d96da13ec702850f1b9a220404185131dc22b8c75b4dcd965237341f48d9c9d23387c5f88e8919092db674a8e6d02b642566709094991f323c5b6910b02b63acc81b8e9119be2e345994e919cd23a425b6ce1f16da2fc481c906519093b7670f8bf122163214832815b1d66310c7348cd91d212cce57c8c71170a438a709ce131666309c8734e13983e39b25a5ce1f199e3acc5f8910b190a41940ad8e691d2340dc6cf8e90991f323c7db8e78991f40dc7db8c8f171a2e1487650379b8e37e45c68b8521d9323e6d88e1f1b8e2fc481c8df521ee38ac70c8e1f1c362fc481c8c85191e302c5de906502b62f9c5ef8ac31d96405c80a8d67206e35145c68b851c3e2e6457c8bf1207232146e88c71169635dc8718e131fb23b748528f4f041217146e58bc11786307c61390e7106231ba5a2caf91ba22d146384c8f95f231c466f8b85171a438a820ca2d20813f165688a690e46417c72c8a2318514276499909ca0633c5c4798d2e98d331346344f919ca22b9a546cc0b151936de6918db6951733ac1798397204d35ee1cb8c2898132ca46ce4fcb95863f2a55dcabb1b3a29c48508ccb1c1134d669a8c091bb12f5e39e8bd697e731345f94ca5995e3d82651cdb31b612fbe0d38c569d0f33cc585887516af049c8134edf8dd2411a592c397196e12f46798e829c2328b47088e0295ef349c7104ddb8b9e376a5fecd291d692d661788f109e6b3cd45ac8c7c9c9339245fe8f0695eb2b3c25390169d232b3c80b4f29a0ae289c1d38f28949f0a146808f4d8e723c3a55dc6e902b62b0c32b9017198e33148138abb1ec138260d98d82a08f2c2c675904695d32b0c1798fcaa13b34943518c569b8736246e1508d9b7a17548468e1c9be3386c7468b7917be37c270fc3df1c3e2f8c70d909d16f23fdc7464e1f9c3642745bc8e8d07be2ba470f501194262be657c90111b8e382270dce1b216f42dc7a681bf03da220a7a6cf4d01be13fc4414f4d8a8e19cc0df50b7a16e3d342a38315037d3d3606f8835110542de0df856d1105371e5b583ef1c0e371c85b8fb71cf142de6bb90b69b8f2bcc6e38f4c96d73edc2ea8d77173236f27dbcc271f6d29265248a4113e6293c5b54af995f23a4457a8e689d232bbc62f8e9095e72bb452f8b791d1a2bcc57b8b251cd22f642ea8dec964b2bcc57b8e691fed2c766308b1d164a3a22630caf118c22ba464283de95d32ba47598e919d222de2808d0111dbe3a1c5ab501196ae2fbc8084e5f96ae3b7c5f78e1c96af2d5c72f8b789d9f2d445298f50a16b0bc427790b5032e38d2611cd09181a3f7a5b6cc2316d940ee5ec8e5a96f3))) (q (q (ReplayFast.packedGroup 6 0x291a77ad0651a561bcc7608e490fb234dc8028c351dea32347654ef5a07e3672708ce5f20ca42dc72b8e05209e41641f78ecf1dae29c46525043971a410a801d00303663842801d0031c06383c09387571de92fbe72f8b9517223e12801ce0707de35dc8014cbda04a419472f839714e22c4451f830d126e357c5778aed197a42dc72b8e051e9641647c683ef1bea434c6578bef20e631dc6798ac5164632d48404f8d9cbe4194827905920be370a803d0651cbe27cc8038f8d195e3d82666c88120c93aee4a99064a04b0a9c8324e0f81ba4192797c9bf20c932de3469064991b056c8324fed846a41927f5c72320c93fa67f48feb1fda3bd46468cb7195e1fa47974b999732383a84dc6a321cd2ebe5688bae993332dc5348c989feb348c7fa50b1961e42c2700c8d51c013bae775909aa05f36fc6d84c2d985a39ca72fd0f71cbd40f6333903c96472c8c6208cdb19ca40bc8128ebb199a07dc5584a6b94d631825cccb9918c143be6308b8d21dd3ebe7d78c60990f321c6304c39964630e2709ce1318c144168828c609cab39546304c9d98c22c8c64e8e7ca1cf439c6304e899d123182865d0cb18c12ab65918aaca15b42b463050cda19a318287bcb2321ed39b67368c6096632c8c5985065a0ca318275bceb718c1364e0408d929dcb18ac772882d1e0133a63028ce921e537065c28b8d1b812bfe591802103262cc2630cb230dae318263ecc7d064e36c258dcdb1144630a2591cb2316362bfc7448c849837211c5734aa39546406a7c0cd2b02863c1a551caa32025366e6cd8f81183635642728f229feb0a147fa4c7f8af60b447604c41988226fc63f50159882056c5619014963f40145c68b1e9d1b2aec5f54f69988226fc5628cdb12d23da459d901a95d731040ad90431f9640126a7cc41137e353a5d7ccd303ee2eba620cc4115d63a32790cc4d1a122f1c5d98d7d00121b947288d9b1f123c845bd8bf917f62d6c5b7507389821c148394ff59772315a6ddcbb7137613bc6dd8ed29c0318044cf8b4898373e046cd8c1a9d671bd45e64d039d66340a696ceb31a5938e67598e38a0573acc8154f539d663d4a52cceb314b12dd67598b749d1b38047464fb99d663ee27e7ceb31f9d37967598de496f33fd45bc4e0d9d6638327afceb31ebd32867598ca09f173acc7c54bf59d662fd27abceb31ead37b66f68b7899eb3acc67a4f859d663e12825d04b1d19395e7598e5698ef3acc63b504d8be2387271ace351ba92a1e4938e1c9f1f0acc74d88dd1e0623b478a4b1f9bde400284cc1971c392cbe1388e1c97b730c463d50cf8586433a86bccb3049a435a707cbdb1c1d2fae5f58b7897b72de45ed8b2f163e4262804d0091f1e3e345438b8b2099321636b8aeb19092d266e18d9120aa2d245a98c3118792c7e36b8b1f164e360460c8c21219140968128f7497133a340ad8c4115d638025c5cb8b17123d42575cb7915d62bc45f5cbdb213339dc84c8e1c98c331846428beb17ca3872766cecd1b8536ee6dd8dd497332e64535cb1f164e432265ac77d196a3a0a730c2b31cc13d061a880c31e81343e7608f07092e343c60d4b4f9a0e2f145a750b5908e2ecc85a510799d606cc8834bd794d62f5a859cac521652f366938bb51799320e7408c8296132c245578ab4a04b2c24557902495632ac453c8cbe980f301c5b88d529c3b3a3470e8ff69cef38742ea4af39d662bcc5b58e769f8329247e04c1382de304a814ca49205142165a490849a6b147469a4d51969235425f9cd0917e5376e26e8dda9bd729b46f54eb196e63ac2711cac91c453b365638ecc97af32d45eb4bef97722fba7e2c5d31f8930b65368c2c9f6b29b47da503d961a40f2847cac5211d2aee32b8abaa0bf29a482f4a87950e2e0a837cacb20dd2a3e5d98a8ea003400482a8a4b20b52a1e5438a48993b327463050f7985643da704c6571c1143a639e8f689b23415452590e91b21383e801903b1c1d2f6e5bc8bdb17c642ba821cf4b2086385c6b9905c9d1b3a345bccb791d673acc6d850118ade40da66eccdd0326371253aca751f0d2a1e7c78a7f150e40445bf8d869d673acc5ef8c0b21762cac5b98d4b176a341c6e88d4318e22f145df8b85171a3edc7c38e791462310c63e8b45104e438a759cbdf18162cac5b98d4b176a341c6e88d43178e2e147598827171a3f6488589dd21d600245e28fde9d672f1c5ef8c0b16562dcc6a58bb51a0e37446a18dbf14622f147c34bdf97be3acc5f88bed1876387c81c90f6a1772cac34390ba96572e34595510ba2163acc5f38e691c3542ee8858bdf17e243dc70f4bdfa216352c6e88d4317be3edc73c8b85217642946d88c29171a2cac5da8b73064e307c6b287571e7a431c34d8cfd1d620f8c260800f03a63b24682902121d935965c68fb71cf22fc464290651102352c5958bb51aca3b745648c29161e36c485d90a51ad637446a18be7179e2f2471f8c951ae241147448ff718862cdc6f890eb2082382437290ab1bf63cf276ece191db935966d88fb72176429473c8d651e7a23b46a58dd11a862dcc72e869b089e368475850ed9a96341c63890e3177e2f0c5a28e671a42310a72ece791a96359c6b28e5d1e7943be8328af921dd42ee85d8b8d165542ee85d8b85171a386487650bb970a42ec6d88bf1190a41946a58bb51f6e) (ReplayFast.packedGroup 6 0x2c7487b8e77177e2f145e08b39185236c479a8f2f1cbe2e145c6905514ae395c7a58df516a2294c52c905318f6292c6178b1d21ee39dc5df8bc5167236c48598d4f16f23cec82c8ad715d6410a79acc77177234646ba80090dca3b246118f351bda355c34383271bc62c448258b791a0e388c8218e8919aa312256bcc2b1cbe1ce41938d07176a349c63e8de90dda28c44238f87181a328259cce19170a2e3477a9001148a319c72b8f4a980b3cbc8328d9d14e236bc65d8a41147e33947268f731866406c6028b3912d62b5c0fb8b3120932adc7b34aeb991a3b2a79dce5f170a2e3482a8a4b11323cea68ccb85171a415452590011bde309c60f8d251a423464873904315d6294687b8b1d05e62faa539cecb163d29be5a88a5315ba414c63d89331a4636c45378e5f20ca30a45398db114a62d4400486e519ea27cc5288a451966395c8278dc3159a3d848248d7b1cbe27cc5228e571e96290c6148a7d1a462f1c6178b8d17862dac87b8e771d460fbc6f68c6717e62c6c76b4a6f94a23b3c72f9065191a32cc5378a451cae413c7b08d7b1b862b348248c571776426c84a904a98af30ac62b8aad17d52b7672f8a5894a324cc691873916e62ee463e81d31b462f046ba509b9782307c613909b20152c6e72f90651fd632344f98a6f19663d8458d8ac714a236c461482c719762b747b9803f1486291472b8e8b20b2437463b89331a9a2a5447687fd1566397c6158933178230bc8154ab3a0863b2c5598b1f1ace1a5c5ae8ea71ec943a6614906514d2268c65990e895df41ec8325049a0ca32ec56e8a6f1c992f8e5f58be31cee3fb48128b78997341946948d07171e40fc65c9049186940968328e5f204a34a46838aef15da09dc41c8b95177e2e145c68b9117862dac1f78e07200a395c7a78e031b6230a47fe8e5f184e307c5c88bbf172a2f1454c8d291a0e2bbc64e8e1f176e302c53d90651e5e397c6058bb715e617145e18bc11a52341c4f9884720c2393c37a8ddd1bc60c047698d7106863ae486b908f219e372c6fa908094f72fbc7e786f50b263d6453d817317fe296a7fece191dea3644869905320ae31ec47d8ffd164a30d469b8d011eb532765358aef15da049c64e50059cbe2e345c290011bde2f0c5c88b95178234a46838aed04ee3d2c827905318f6211c7279005185a33348328f4b171a2e148008c27183e2c2c8568c2918ce17a45648b00985b387c5db8a7b0dea37741808f2f1fd62dac1f78b8d170a40045df8bc51b6230a46338c0b1bc642cc7698f8714b60d0c5b980c318ee370c6168f4e960338fc7118b01207a3a227f6d0651cbe3fb45f58aef0de609dc63f8beb17c639dc6af89370e0a20cc1868e111cbe419418687051abe2fac5768be31cee36c46149009176a2ecc5db8e1f2006395c63b904f20b2370c7e28ecea01330a46d88d29061a1c1449b8d5f17d62bbc5768be31cee002480489f320c229c41cb8ddd06022a348038e1f2006395c65e8f4b18cd402672f8c291b621c1449b8d5f15da2fbc2c98a8d1c3e400c5a88a531cae31ec82790529c2341945768be3185238447a790031c3e40246bb8e0507de40fc61a50099cbe41945f18aed15de30a47088f4f2012397c8128db1181620547a78c2915da2f8c5ec8c551cbe40947078f4f185236c46588c8d1cbe3fb47a7906d19be38645c08e0507de3a5c7038c350dc63d0c7014cb19bf22e0470283ef1d2e381c61a8e03145a33cc65884e91d06077c7794c5598aa3ee470282010dbe0a0418083ef1a622a347a08c351756301c5168cf319621fd46b08e82a01335dc8048e051bf20fbc7038c351c0633cc7044c7f98fe42dc6838d291a662e645df8b85171a2f0c5798c4b07de40047038def180635c441886a31c3e3c1c7a78e0316ae3a1c5698cc71996334461a8f4b1e4a3d6c6fa84970fb2340474b8f29200942de85b8c9910621a8c70f8af31dea390c6fa8df91e963ae45c48431173d326685b8af30b8a390c72f8c99191a41943798ec10fb222fc1578e0d0cae2dac77a83ef1bea372c7e58d9d1b5e38248208cd11a1e30d264ccf4f14b23b3a783cf2f1cbe2e345c290011bde2f0c5c88b95178234a45768e5714b231dc7a5905318f6211c7279005211e319a727c7d91c9d300e83286f318fe34a46998b9907de312c7608e491806334469b8f07176e29ec6ee8301151a36c2783ce1f16ae38f461a903f18512d5e8328b0b0dd22d5a699cd3304a63c1a625d06513e634a45798bef1dea390c37a8df51e9630a458881b315a63b047248c0319a229ec8138bb7024e387a721ce5f172a2e445b58e2907de414c7038e0314b138366fc8ef59cbe2e545c28b8d172238a46c89052a16f397c83286f315de2bb441c90b71e9e3bd46fc904316d60fbc7038e0d1c06390c6958b95170a2e345c88d9120a631ec5698e49189634dc61a8c991b8638047a64e439cbe419485b8ef516d60fbc7038e0315de37e45c28b8d20ae434c6144ad3999a35c441886a31c3e3ae4585812715a638fc3ab8c289a1f155c6874ef5a0ca2aec7018e0716d60fba85bce5f20ca32345778aed17c61bcc85b8e571c0a410c1f78d7b157638f45c28b8d200237bc77a8f2f199a41945768d7110621a8c70f8c7716162b3c2538cd92026390c6248b411d113bd67608ef50fb241648028ca51d96)) (q (ReplayFast.packedGroup 6 0x30ac72f8f2f11da2e545c8905318f605bc3fe8af30b8a307c6138a6b163a30bc54c8d2720522d9434b8b671b962dd48478ddd15fe2b9c4558e129f4337e47658fa11a3a372a7dacf2f1fd63d3c86a8df515a234f457985c516d60fbc6138c1f1caa3ed46a78e731b962c163358d2b21ee2c745e18b8d185e2f046d8850b160a2fbc033843b06261d545bb8e1d0be223047278f0d17fe15746aa4b058a1619ac69590f7163a2f0c6178bc102de049470e85f100d62c1472750d59cbe3fac5c28b8d20aa292c77a8e2f21aa36c2534cb3916d60fbc7038f4b1bea29a478e8ac714b241947a78e5f1e962e545c8904f20a631ec5c28b8d20aa292c58f90431e3a349c6fa8ef516d60fbc6d88fa1185129667018c2915df3fac72f8ef5170a2e3482a8a4b15dd3c765c28b8d18ce400258fcf4b170a2e348008c2918ce397c6468b3920ca3d3c5b583ef1e9637d477a904f172a2e448298c7b1c0e2e147658e8d163e380c68e8fa11b612bbe5778f1d21013a3683290f7163a3a32534cfeb1cbe41947a58df51dea29a45c28b8d20aa292c58e90f71a862964531908119663d846bd8bea94b33d2c5c28b8d18ce40027a7cf4f1673397c7f58db118522ce452c8d43148a395c7a58df515ba413c5218dc3170a2e3486a4a439cbe419459c8a451cae2b745218ebb208630a45388f4b1bea29646a18b1d21ee41fc63b828520b232941cb8bea9d77397c8328ebb1b622dcc5a88a53148a395c56e8a43209e414c63d8f4b1bea29646a18c29176a09246c98f2f1cbe30a456e8a711486291472b8f4b1bea29646a18b39158a33943009059195e330c620810d21023da47444ce59cbe419452c8d431672353c5628ce51852294c5a88f4b209e37d48298ecf18f632ec5388e4d185e2e145c690f7200239dc6f78b791aa23f7466d90629b2731dc0d3828520b230bc60f8c27163a43dc73b8b791b2642048848e5f21ee2c746178b5114a6291472b904f20a631ec5478e5f185630bc58e90f71cee2f145e38d0716a2294c5228e57209e414c63d8c291b62378c7c38d2d181a1a7c5538f8b1bda394485a9024951f1bd454788471c3944268739109010e3a244908ee495bb291472b8f4b1bea3bd2522ca4515ba3b3a52cce5f1e5e30a46d88a5316a22f046178b85171a2c7487b8a5920aa414c52b8a4b18f6395c7a58df51e6a2eac5b9817307b22d248449059156e32348328e5f1fd62e145c690551496295c72b8f4b1bea2d24844905916722b1c6148a591d9e29c46178b1d21ee39dc5b583ef1b623b2c58790d5207e2c7c8258e2f1a3a31dc87490811e3a3b345bc90751b6d2ade8218d2711f643a455b9081163e2ebc63b8d750012394454788471c393cd672f8c8d170a2e3482a8a571cae3d2c6fa8a4b16723cd45a4908920b235246938d1d14e6410a6a4cc8d170a2e3482a8a571cae292c59c8d491e5e30ac72f8b85171a41545258a571cae3d2c6fa8f35169243a4840908920b22d445298a5920a631ec5df8c2f178a2f046d888fb156e2c7c5d78c77176635d4004837b1ca2308c5478847194135268218ecb163e3fac72f8c2b20ca352459c8b85171a415452b8e571e9637d479a8b49158e2d445298a5920a631ec52590011bde3b3c6178b1d21ee39dc5df8bc5178230a46d890d51c5e31dc587904b177635d40048a2918462fd461b8ded00d642141cb905ea1d3397c8328b85171a41545258a571cae422482c8c2914b23b3c5388b5114a6414c63d8c2f163a43dc73b8b6b07de2f0459c8db1196643a486e8aef1ec240fc5bc8c7720ea0e5c58d8a6f1bda3b5c8218d010aae3c82844d0651fd6397c5c28b8d20aa295c72b8f4b1bea292c52c8ecf167230a45c9cb9321124202587ce5f185229647678a7121ee2c745878c6b17d52ade7f58e5f1a922ce45638b85171a415452b8e571e9637d46148a591d9e29c45a88a5320a631ec525818d156e2ecc5db8c77209638bc0c58e58956f397c8328b85171a415452b8e5716a2294c52c905318f640046f78ecf178236c4752838b1ca23a7400490851aea3f1463b4f359cbe2e145c6905514ae395c5a88a5314b2414c63d8a4b185236c479a8b1f156e3cbc72f9065191a2e145c690551496295c72b8f35163e3d2c6fa8c2914b23b3c5388cbb16a2294c8298c7b185e2c7487b8e7716d60fbc6138b391b622b0c6e28e5f185641945c28b8d20aa295c72b8f35163e2d445298a5920a631ec7678c2f163a43dc73b8c27183e2f0c5df8bc517822ce46148db1177234646ba80091452308c5fa8c371bda01ac7278a8b21cd371663b8ce519b23f745bc907f1e76416439c86971a3a37147978c2b1cbe2d445298a5920a631ec39c8db1064e307c6178b391ae23bac58c8cdd109a36fc7364dc59b8a2a8c8098e891afe42045898ce90c0a33c47bd8eb719663dcc677830d2142270c6f68ddb188e38f476d883918d230d255bd0431a0e2ed4124818d1a363a946f48d359bc61bd2634cd6718d13bae6158e5f1ae21ce41938c27183e30bc7448d7f03d2321c6dfd04b061a2ef46058dbf1dd634d43768435194141fe7978e5f20ca33645618b85171a41545258c33203641fc744908116762ada7eece5f1e5e2e145c690551496432c7ee901a9e6b397c6669065170a2e3482a8a571cae2d445298a5920a631ec5258ecf185e) (ReplayFast.packedGroup 6 0x307c5c88b9517fa419472f8b1d21ee2fac8208d67185e38745ec8d5b171a2e145f98d9120aa309c60f8b91172a34bc81f90649a5f27cc7148bef1bca30c437a83130662116c5de8339206e37e452890e70cd63c546978c0b1ae92ff68259047094e439c6fc866b139a2ff437a838b1ca237747bf8f851d3a3ec441c86f3089e0bc48188c1297fb2e145c6905517222e545fe8bcc99e7397c59c9065163a43dc5f590411ace33cc5c68b8517e636445b583ef1c0e380c7048df9207e3aca64fcfed16f13ace5c28b8d20aa2e445ca89f31c522fbc7598c309aeb397c5c28b8d20aa2e445df8b95178a27cc7148fcf18622ef45b98f5897b70ce40b78bda979b2f345ed4ff595e635c48658ff51d71419e72f904f15e62e345c28bc11a86419c75c8d231ae929d65c28bbf178a29d25f9cb1d21ee2fcc5f54f0f9d72410a5f9cb951722414c7148c7b1b862f045f98f0f11ba327c55f8bb920f5327e64f82851a4635d47508a4e993f370c5ca8b9120a631ec7148bf31e1e327c8328ccd11ba34046178b1d21ee38745888e77184e307c54590e71a562a6c2f88b791bfa412c56784a7215a3e6264fd099170a2e3482a8a4b20022bcc8218eb920f62b147a24f0f972a2e448298e291e1e2afc5dc907a9e1f2ce48328b951722414c63d8c1f184e2dac1f78e071c06441c8738d37028634ac68087391e1e28c40078c9f1e3627246cd8db09e1f2ce48328c2f163a43dc5ca8b9120a631ec60f8c2716d60fbc7038e03220e439c54d8d37028634ac6808e1d0e723c3c1428b5f20ca30ac6178c1f184e441c8738d2b172a2e448298e291576340463d8b85171a4154525900115e62f0c5df8fc120863ae483d8ac51e892d7e78d8b5f139236c46cd8543097e39246d98c5a9e1f34ac39c8c27183e2f04787834d1b463f8c7f28d751c9240bc62d4a9b9a6e34ac680873917862efc3008a9b107206047648f8917522eb463e4bf39e9e41945ca8b9120a638a45b583ef207e30d283dca6b20f539d65c68bef0ece06042a18f1b1e4a125c3ec8e749a13397c6808bc317222efc5ca8d0917e637947ae507b9e9e2ce48328b6b07de381c58e90f7207e30d483d8e03213230046678d1d1a562fac8328e5f1e5e32dc60f8c2721ce29c45c28b8d20aa292c57985c520020e5c5458ceb1ec2410c70b8df91b0633046598eb91b96420472a81f715462a7c24a8df698032ce47a7906516d60fbc81f8c351c0e41ec7019099185e2c7487b8e77184e307c5c68b851802313469b8e1d1bda439c7008a8b153130067a78b391cbe41946468f2f16d60fbc703907b1c0640fc61a9099180205bc46e8a71185e2c7487b8e7715e6309c60f8b8d170a2fcc70e8ded05e238041cb8dc316923d848278df9198a32cc75c901715162bd46e08d6721ce412c5518d7121963e045bc86f31376437a5f9c16f11ba34045e18bbf1a1225745f98f5d1cce06047d5811f1e362df47914e0196723d3c8328c8d16d60fbc81f8c351c0e41ec7019099180223746808a71185e2c7487b8e77184e307c5ec8ded072e3d846658cc51966360c6b38dfd20962bd44618e0121cd37f6178816f08b63c442278dfd1b423c6c5af8ca29803397c64688dd170a2e3482a90f715e62c746138c1f172230bc5ca8bef18f60c4c2a190531862364482783391bf23ae466c90171c3a2fac6b38a51094e439c8258d2b1a6e116c7928c011e2142665c28b8d20aa43dc58e8b91185e2e5484c90651cbe30ac60f8c271a2e27346938d071a022f0c5c68b85177e34dc4558f5b1cce3944712834d09322f347c74d17a1ce273469388dd185e2c7487b8e77171a2e1468b8c4d1c3a37b41788eb5072e39446ee9047107204545ba904b1d3638e44dd8f029a2f397c61589cd1a4e341c46e8d0117862e345c28bbf185e3d6c7338d171ca238947a9834d09323ad45da8e9b1b623d7c78188ed1d3142665f78c7b0dea30c484c8bcc9f1f3e3c6d8507ba0ca3d3c72f8b6b07de40fc61a8d01184e307c5e18b91171a2e145df8b9520f62e3c6628cb920ca2c7487b910717d532e68738d2b028634dc65c906521ee2c7455d8bea997338046838cb91eba399c7288cf51f560d3424c811f14d23c6c6d88f0f16ca27247618d591e06155c78f4e019cbe3cbc69b81431a562e145c69055149630bc58e90f71cee2bcc5c88b95208637e475c8d9121023f748298aa316f231ec6b88e0114d22a6c1a68fe31c923872534cb8d170a1ce447d8a999bf22d22535cb3920ca2dac1f78e07183e309c53590f715e62c745c88b95153229a475c8ad1185241ac7978e5f1fd63d3c5368ad11a7a2e145c6905514962bcc2e28b6b07de40046138c1f21aa38bc72a8c671c323bd452090dd1b9642045828deb1ce541ae7018e5920d610442798477149236248298a9318f638a451f8a6d04d614e45778d6f1fd2359c7a78d2b16d60fbc87b8b1d17862efc6178e8d1bf2387447d8cb9108e3e4251fd0e7220e2faa72ccfeb04d629b472c50dda1ba4192520cf2f20ca290451f8ad1183e309c5358a99175e334c619901b180a3a245848b3b209138be72f90d5170a2e3482a8a4b1c3238ba86acc8d20ca3d3c6178b1d21ee39dc57985c516d60fbc60f8c2714d62e445ca8a9921aa37d47da8d4320d610442798477149236248298b791ece31ec7148db11f42)))) (q (q (ReplayFast.packedGroup 6 0x56455d8e029517419458e90f717d636745458e191de92c466468b1d21ee2fac6ce84a715ea41945888bf317222e345c28b95198e337c81390e3072e3d4266ed06517e62bcc2e290f7163a309c60f8bc3185e2e545e08cdd18f638a45cd8cc719c2337c66a90e720c637d46e58e1d17d601ac6bd8e4f1d3a0dec8478c29094e360a5cdcb9b191a397c8328b9519ba38a458e90f717d635ec6178e1d17e62e145c6905514962bcc2e28c27183e2f0c5e090e7202a323458e90f717d63a741bd8af5211d405676590151a8a393c6e58df520ae32945388c28a11f30ac5e0904b1872423a66ecc8d18562fcc87b8b1d17222e345c28bc120a6438c66f8b9b1eaa33745f584a71d3a412c61c837b211f2eec8074cdd9cbe32345c68bf3170a438c66f8d911bea2bcc2e290f7163a309c60f8bc3185e2f045cd8ecb202a439c6e58e1d1a8a393a5f9cbf318512a1e87b8b1d185e2a1a6b7cf2f1ade309c60f8cdd211e35fc6434b9b991a29445cd504da1ee2c74617904c96b3397c5c88b951c4a2d6467a4bf39e9e41945b583ef17e6348c6808c3514d640fc4f94a6b9e9e397c6668a6b16d60fbc5f98d231a0230d46178b1d21ee39dc5c88b8d170a2e545e08bef18f61b948298d912136397c8328feb171a2e145c88b9518f6414c6c8891d17ae402c57c8c0ea017440c6e0509b96f224cc6be909b20162afc5d98bbb1ae237e48258a51216129ae5358bf29a47348c5354d01a1ee2c746178d0117b23872680ce5f167241946808bf316d60fbc7038c2f163a43dc73b8af3184e307c5e18b91177e2e5470e8ded19a22fbc67a8c7b0dca150c829904f220e397c6468b91172a334463d9053171a2e146c88bef06261bd42be8181185e2c7487b8e771bda38745f98d3d183e309c81b8e5f191a23745c68b8517222e5463d90531b2237d45f785431a022bcc2e28d370be239d479289cd0fb237e46e58ecb1c3140de873903720ca0e5c54590471bf2412c5db9010a06f40dc55f9017171a2e144e68bb3032e3e3a80bce0d14a2338480b5037a06e323460f8c2721ce2b345288ce1202d40de7068197206d441e7019107171e439c0a18d371c923d6c5698d0717522de47069067159a3962668cb3920ca30bc58e90f71cee37b45888e1d16d60fbc7038c27183e27cc1cb8b8f1c0633446b385f1204e33ac8734cd199a238946178b1d21ee387446e816f05e23c5c1598db099a32ce44f98b6b07de381c41c82af117e1bcc6688d152082380c0b78d0111ba3c6c4e48d591e460acc6d84cd1a0ca2ce41578839185e2c7487b8e771bda27cc1cb8e1d1a022dac1f78e07184e307c5e18bbf1eb6334469b8d8321ce230c883904b1c0623740b782f11d363c6c4e48d591b622ce45b583ef1c0e380c46e88bf022a356c5f98d3d171a2e145df8bc5181605646ff8f110aae0f640608f0317762ec25c7d065185630bc58e90f71cee37b45f98c27183e2f048838b8f21ce332c69b8b5714d641048258c39000a2eec6ef5041a0ca30ac6178b1d21ee39dc6f68e1d17e6309c60f9107171e439c66581431c922d5c61c8a6a97e73d3c59c90651cbe2dac1f78e0721ee2c746138c1f17222e345c28c2f172a2f045f98d91208230d46848df91a0e349c7c08e1d17b6397c6938d071a022f0c5c88bbf172a34dc4938e671eb63d5c7288a6918352f6e87391071c0623745ed81971d660e5c84c90471766412c81b86f51ca237747c288390012113c4238a4f201e398c5a784f714e93e0658e90f717d5342658e90f717d63d3c59c906516d60fbc7038d091c062f6c8208c3511ba3e0468090f7163a309c60f8c2f1622387461883971516409c8738cd119de34ac2f88e891cea0bc46fe8d010be223746958e7505e230bc58e90f71cee2f0c5df8acf20f6304c7c48ba91c7e355c2f48f1116f2113c73d909c982733342f88d2b030210ec18988450a86304c7248d57212537f68258dfd1c4a3c440ac8db098633d3c59c8e5f191a2c445b583ef1c0e34247018bdb208230d446e8f81171a2e145f98d911bea413c6178b1d21ee39dc57985c520aa309c60f8b91172a27cc7148bef19ea30c40c086e506261c6c25f8d1d20ca30bc58e90f71c3a237422d87651e2a37f46a68c889a3b412c5678d1d199a3fd47cc4d1d96f2180406a8e9b1a4634746958e451b96439c78c8ae90aae36ba71fcccd1c7e2cf46f34d099e9e419472f8ccd18563cbc5b583ef208230d46808bf3209e30bc58e90f71cee2bcc6138c1f17862e445df8b951a1238248838abb1c3a334467790e713e63a24695814317de379437285431eba39245d48d7115a62ca45bc8c3920ce439475c4d09963a43dc5f54f8196722dac1f78e0721ee2c747c08f4f16d60fbc8208c35183e309c52890e71a6e050c6958d671a0230bc58e90f71cee342470e8ded094e412c5ed8e7505e237f47128f1102b236c27c0ce030cae2faa6fecd01183e309c8738d2b028630bc58e90f71a6e387473a8dfd171a2e1441c81150de63a6c7c090cd10623c0a5edcb85171a41545c88b9517b5410672f906517e62e345c28d9120aa43dc58e8b91185e2e5470e8beb208233cc5fe8d071a1a344c68a8df917b6419460f8c2714a2439c3358d671cea40fc4f94bfda0ca397c58e90f717d641046b38a2d185e38745ec8d5b171a2e145f98d91184e) (q (ReplayFast.packedGroup 5 0x30a25f7cb3920ca3c3c8258bf316d60fbc7038c2f163a43dc73b8af3184e307c5c68b8517822fbc67a89f3201e3fac8328e5f19ea27cc5f78bf3170a2e3482a8a4b20022bcc5d98c291d723d2c82790591bea319c5c98dc2a01f403c5ec8ded1e9e3ae46908b171b522a9c75a8a871c063b7c8734f4f9cbe2ce47f58f4f185e2c7487b8e7717b237b442389f317e62dac1f78e071e96413c7c68df51b8635341cb86e914c23fec6ce8e031be613bc17881971c69403e6178b1d21ee387267ace5f17de2fcc5798b91171a2e145ca8bc11f9e31ec829904f1d7234845d98b1697df397c7878c2f163a43dc60f8c2715e62e445ca8bc1176a2fbc59c90651e1e412c5b583ef1c0e30bc58e90f71cee309c60f89f319ea2a1c873900f17b2065c6f68edf1c05403e87b8b1d185e387267ac249176a3c3c87b8b1d185e39446ea88471c392fbe5f78cf518f61bd437284bf20a6413c75c8d21201e35f46458a871c421a6c5f18e1c9ca3412c6178b1d21ee38748328da9001e37742278e510dea09244f98bb51a0e30bc58e90f71cee309c60f8bbf178a2f646f68db118522dcc6f183971f0e373c823869f16c6439c6329025193d3c3e6d88c2f21ee2c747878b2f17762fac5798c0b1ec2397c6838bf317222e345c28bbf172a2f145e08d2119ba2fcc5c68b85177e2f145e08d7a99bb2a9c66e4f619d723d2c6fa8c2914e3397c8328bf3170a2e3482a8a4b1dea415c5388397195e3d82787cb1d21ee2fac7878c8d1c1a0e5c6144f0f9cbe41945c68b85191a37e482a8a4b1c1a2fcc82b8caf1ec229c46144bbb991a2e145c6905514962bcc5dd8bb71e1d3fee59c90651fd6397c5b583ef1c0e3fec6d78b85171a41545258bf320ae2e4c77a4cdd9f9e33747ac4d7b8dea36a47c38cdd96e62c5a646ce5f191a33745f98b85171a41545798b91172a35ec7149053209e438c75c8ce120da31046e08a7f1502320a670cd7b1c323bd26bdd0651cbe2c7487b8beb17e62e145c69055149635ec6709065163a43dc5f58d7b157632945388c2895772ce472f8c8d20ca3d3c5b583ef1c0e2c7487b8beb1576380c60f8c2714a2439c8268c2f1c3a33745f98b85171a41545258af30b8a2f0c5c88b951782416482b90e31d7237d48298cd918f60bc4765906f15ea372c6a2904b1a3e393c13b8e251b6230a40ac8e61182d33866ce8a71194a386482b4a51991a29446708f55151533766468c27183e33746678d2521ce29447aa8a8a99bb30ac72f9065167233746d78b6b07de381c87b8b1d184e307c5c88c2f172a38745f58b1120962eec6058a8b21ce30e484784350012375c67a8ed313e6) (ReplayFast.packedGroup 4 0x3be472850e7a1ce3fac5628d6f1caa372c6a18d1b031a37a47528d3518513fae72f8b8d17e62e1482a8a4b1c32415a714cc2917de2fcc5c28b8d17222e547148e5f16723cbc7f58bef191a2fcc5b583ef1c0e2e145c6905514962bcc2e28b91172a2b448328bef170a2e347e28b491b8643bc70c4ad1a0ae438c6fa8df920a6370c63d8ad11bba2a1470190dd18e6361c5d78dcb031a37545db904b0316440a6ead0f7163a30bc70e8e5f191a2e145c6905514962fcc82b8df9172a2e44871905318f613bc6838bbf178a3752714ce291dea414c87190ef1c3137765f78bf3171a2e1420884771b0e31ca6eac2f1032e375437a8ddd1b52378c2278c6513a21a7c7ac4befa0ca3fac72f8c8d17e62e145c6905514962bcc5f78e0d1bf2410c82b8eb920022afc5dc8b491b6230a4745905ea00330bc58e90f720023872745ce8b210e4202800cb8d170a32345f790011e8a397c59c8ccd20ca2e146468bef1bf22e346178b1d21ee39dc5ec8ded19ea2d24787904b16162e545c88d9120a631ec57990551496410c75c8bf320ae38345b583ef1c0e309c60f8ac91852434c1cb8e03208e173c8738db109ba42b48268d25178213046be8b59001142b65bc90ad0bd22c0267ace5f20ca2e145c6905514962fcc6468bef1bf2415c706905f072e))) (q (q (ReplayFast.packedGroup 3 0x380e70190d318513f766ce90d31c32380c7ee8f3b09ba30ac5bc8e551b9e13045438d2916c22d3a7e7cfcf18f63d648298c0b2096441444c89691b8137e66fc8fdd1e762de472a8faf20360c9c8258d7118162ef46818a8d0602375c7dd8d0d1a2a38746ec84c11fd9340e87b8b1d185e10d470e4dbb981636ea615ce5f185638a41248bb521ee2c746178d03108e38725f9ce5f1e5e38a45b98bef191a2fcc5c28b8d20aa292c57985c5184e307c5c88b9520ae438c6fa8df920a6341c5da8c7b0492439c72f8b9517222e345f98b8521c6414c63d8e29191a415452590571bf22ed46838b73177e2f1454390610dea) (ReplayFast.packedGroup 2 0x2e545e28d07176a3f3c8328b391e5e38a45da8bef17e6336c5b98c8d16d60fbc7038c2f163a43dc73b8c27183e27cc1248fdd167241944f98bf316d60fbc7038e031e5e38a41248bb517de2fcc66d8b73185e2c7487b8e77184e307c26e8c2b1d62373c6a18b6121ea39547d78d7121962a1c8258dbb16f1)) (q (ReplayFast.packedGroup 1 0x36745f58e1914e13cbe7978bef17e6336c7148b73191a30bc58e90f71cee309c60f8bbf178a37e472f8f2f17de2fcc66d8e2916e6309c60f8b91177e) (ReplayFast.packedGroup 0 0xdb1163a43dc5f78f2f158a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80040000000000000000040000000000000000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80040000000000000000040000000000000000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have c0 := RecoveredU60.link hp orient incl fit
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j3.mpr trivial)
  exact peel_all [8,102,174,187] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b4,b51,b87,b93]) rfl
