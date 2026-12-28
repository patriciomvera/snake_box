import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 625)) (leaf 58006419)) (.fork (leaf 53205321) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 931005867666333557036501762104)) (leaf 4227357)) (.fork (leaf 48856629288) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1208304440598833875863278780520)) (leaf 55958169)) (.fork (leaf 45636067449) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4424185) (leaf 50735906884)) (.fork (leaf 767577834835439090877182820374) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4563499)) (leaf 58384685)) (.fork (leaf 4530727) (leaf 136904298930389))) (.fork (.fork (leaf 435992208065) (leaf 5218911)) (.fork (leaf 69827243729007) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4309347)) (leaf 70926889394241)) (.fork (leaf 118208171548823) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440533) (leaf 53746059)) (.fork (leaf 40134925950981) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4366867)) (leaf 123705863954577)) (.fork (leaf 444985893593) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 585)) (leaf 55433817)) (.fork (leaf 51132727140365) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66524279119897)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332555767837) (leaf 43354087511))) (.fork (.fork (leaf 138003407790235) (leaf 698225385127853240133640929290)) (.fork (leaf 53331750395977) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 97318389293101)) (leaf 4342043)) (.fork (leaf 4522451) (leaf 51272843340))) (.fork (.fork (leaf 96214717030447) (leaf 472369652513)) (.fork (leaf 56531679) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 112713163448397)) (leaf 118209782210711)) (.fork (leaf 11545476112387) (leaf 467671458581))) (.fork (.fork (leaf 4489697) (leaf 4440517)) (.fork (leaf 140204578857083) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 16084304263614980227)) (leaf 1084509830362490931464203714614)) (.fork (leaf 141304224751841) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 53598585) (leaf 657)) (leaf 54680061)) (.fork (leaf 140204713140347) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53331750412305)) (leaf 52231030431771)) (.fork (leaf 53823291506) (leaf 62127843418185))) (.fork (.fork (leaf 4292987) (leaf 4227441)) (.fork (leaf 35737416605737) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 990414902064898750246649167888)) (leaf 4210999)) (.fork (leaf 137997233119323) (leaf 734096635537178628))) (.fork (.fork (leaf 16079800114231795843) (leaf 136904835915977)) (.fork (leaf 397601252055) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58384705)) (leaf 4505997)) (.fork (leaf 4227417) (leaf 116008879808643))) (.fork (.fork (leaf 57465681) (leaf 4276579)) (.fork (leaf 464718308107) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 85221748859011)) (leaf 4440557)) (.fork (leaf 647) (leaf 4456873))) (.fork (.fork (.fork (leaf 4374829) (leaf 140204577906811)) (leaf 57269049)) (.fork (leaf 665) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4588033)) (leaf 452368769771)) (.fork (leaf 464449839883) (leaf 51132995575837))) (.fork (.fork (leaf 136901614280873) (leaf 475322802985)) (.fork (leaf 4407703) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 130306155323589)) (leaf 405252596461)) (.fork (leaf 53008689) (leaf 53188935))) (.fork (.fork (leaf 52228882915343) (leaf 990414902064898750246649135120)) (.fork (leaf 4227373) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56515293)) (leaf 106113677910169)) (.fork (leaf 112711552868493) (leaf 460154348287))) (.fork (.fork (leaf 4243837) (leaf 141303956119745)) (.fork (leaf 911196408632676376074215096368) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 822053844696854088489839919116)) (leaf 127008023060679)) (.fork (leaf 105014032031895) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85218258296859)) (leaf 125909315919971)) (.fork (leaf 4424105) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 46173003905)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4235779) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4571561) (leaf 5021748)) (.fork (leaf 822053845287203943693542785036) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 56875785)) (leaf 4358525)) (.fork (leaf 48051224604) (leaf 62129856700463))) (.fork (.fork (leaf 122606218076303) (leaf 62128917192781)) (.fork (leaf 35737953558581) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 737863646672391243276268879882)) (leaf 136901614280857)) (.fork (leaf 437334549187) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 42682916941) (leaf 99513654485043)) (.fork (leaf 4497955) (leaf 5218508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 70927023808609)) (leaf 136904298930377)) (.fork (leaf 96214716899367) (leaf 4456897))) (.fork (.fork (.fork (leaf 4227393) (leaf 4276581)) (leaf 35736342700049)) (.fork (leaf 85214231748619) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 138005287166179)) (leaf 95115071070253)) (.fork (leaf 4374813) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 96217938927759)) (.fork (leaf 141304358985975) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 69825364418639)) (leaf 1188499817268446144018875940960)) (.fork (leaf 117111747322053) (leaf 4555189))) (.fork (.fork (leaf 43756789853) (leaf 4489627)) (.fork (leaf 4424161) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4571567)) (leaf 31339772813337)) (.fork (leaf 16079734143533146123) (leaf 51337317))) (.fork (.fork (leaf 4276601) (leaf 53401953)) (.fork (leaf 40669405231) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC false 24 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4260159)) (leaf 439079592649)) (.fork (leaf 461496689413) (leaf 442032743119))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 1030033818471898054197563752480)) (leaf 4407803)) (.fork (leaf 101716973494325) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4555261)) (leaf 48588161060)) (.fork (leaf 128106594902153) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4538769) (leaf 8246941245443)) (.fork (leaf 139100905971885) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1049843277800703140339202981928)) (leaf 469282267927)) (.fork (leaf 44) (leaf 58384657))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 440690401997)) (.fork (leaf 123709622493385) (leaf 84122774184073)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70927023824991)) (leaf 473980461859)) (.fork (leaf 105015642808479) (leaf 432904823479))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384695)) (.fork (leaf 48934106603603) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 827006209981051255601953849414)) (leaf 4260161)) (.fork (leaf 57662313) (leaf 64328208916533))) (.fork (.fork (leaf 4571541) (leaf 119311441764553)) (.fork (leaf 473846227747) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 4506057)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384693) (leaf 47782756376))) (.fork (.fork (leaf 4588021) (leaf 53957525620)) (.fork (leaf 53778831) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 12644987756547)) (leaf 105015105904687)) (.fork (leaf 141304358969569) (leaf 87421577519247))) (.fork (.fork (leaf 129207851573347) (leaf 1049843277800734667185996234792)) (.fork (leaf 4309317) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 1188490447982663666200514658400)) (leaf 67626341195803)) (.fork (leaf 52615425) (leaf 4465183))) (.fork (.fork (leaf 453979579121) (leaf 140200551833775)) (.fork (leaf 4588031) (leaf 51675545682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53221707)) (leaf 4440573)) (.fork (leaf 4358513) (leaf 4522487))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287348761)) (leaf 87421577486363)) (.fork (leaf 935920755438411884356153589818) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 106115557138605)) (leaf 653)) (.fork (leaf 124805644050563) (leaf 120406925860891))) (.fork (.fork (leaf 58384741) (leaf 14844413698051)) (.fork (leaf 35736342732817) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 112706183602251)) (leaf 4522491)) (.fork (leaf 4440475) (leaf 51878055))) (.fork (.fork (leaf 395990442709) (leaf 54335955)) (.fork (leaf 455456154355) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4374849)) (leaf 56138415)) (.fork (leaf 631) (leaf 226))) (.fork (.fork (leaf 53017886822) (leaf 40133315338245)) (.fork (leaf 569) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩,⟨⟨(incC false 8 17 2 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140204578889967)) (leaf 106114751766673)) (.fork (leaf 58203051) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 112705378295877)) (leaf 41877512257)) (.fork (leaf 4432411) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4440525)) (leaf 841863303177095435342177665044)) (.fork (leaf 136904298930329) (leaf 29140078338053))) (.fork (.fork (leaf 112706183635021) (leaf 1010224360840251973481186525208)) (.fork (leaf 58186665) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 23641312026627)) (leaf 4473241)) (.fork (leaf 411561599739) (leaf 55417431))) (.fork (.fork (leaf 50976825) (leaf 68725718491165)) (.fork (leaf 80814775779332) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4292941)) (leaf 25839664226311)) (.fork (leaf 70927023611969) (leaf 26941189365801))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4522461)) (.fork (leaf 70926889607285) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 461630923525)) (leaf 35737953542169)) (.fork (leaf 4210971) (leaf 44025258081))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 980510172086854270676569718796)) (leaf 58384669)) (.fork (leaf 4506001) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58039191)) (leaf 56892171)) (.fork (leaf 641) (leaf 476665144109))) (.fork (.fork (leaf 4391269) (leaf 88521357615255)) (.fork (leaf 1010224360840251973481320841240) (leaf 802244385921482852506127581188))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4358443)) (leaf 53330676293649)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456929))) (.fork (.fork (leaf 4456857) (leaf 43488321625)) (.fork (leaf 57449295) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 34637770743847)) (leaf 53331750412365)) (.fork (leaf 18143888236565) (leaf 134702322327605))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 54876693) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 69826975031351)) (leaf 45631544647683)) (.fork (leaf 55528894341157) (leaf 437737251523))) (.fork (.fork (.fork (leaf 50419701) (leaf 4473257)) (leaf 141304224751809)) (.fork (leaf 4440461) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4465183)) (leaf 599)) (.fork (leaf 4325697) (leaf 99513654517813))) (.fork (.fork (leaf 4489613) (leaf 4235779)) (.fork (leaf 668530540958600925356459376646) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 112707257475149)) (leaf 4407799)) (.fork (leaf 911196409186092210184164016208) (leaf 130306960662733))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4309291)) (.fork (leaf 1119166712108040132263515553860) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 140200551833759)) (leaf 40133315338247)) (.fork (leaf 583) (leaf 54155709))) (.fork (.fork (leaf 51407077454) (leaf 56498907)) (.fork (leaf 105015105675311) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 469148033815)) (leaf 1005271996146377638875499642902)) (.fork (leaf 1064685864255900868649226977326) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 106115288703129)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 48715557)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4260135)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 5014111))) (.fork (.fork (leaf 95111044505613) (leaf 53002939)) (.fork (leaf 1064700371365736244199323451438) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 46734412161093)) (leaf 51944013910)) (.fork (leaf 990414902064898750246514917392) (leaf 463107498759))) (.fork (.fork (leaf 4407727) (leaf 70927023808625)) (.fork (leaf 121509793341517) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 408339981045)) (leaf 671)) (.fork (leaf 4407711) (leaf 50467438656))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 4391279) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 4571575)) (leaf 136904835801289)) (.fork (leaf 457201197817) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 54696447) (leaf 4456849)) (leaf 822053845287149898848545570828)) (.fork (leaf 48933703852101) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 22541666164741)) (leaf 4596271)) (.fork (leaf 4506093) (leaf 472235418401))) (.fork (.fork (leaf 119307280507017) (leaf 62128917192783)) (.fork (leaf 62129453998121) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53025075)) (leaf 114912858317001)) (.fork (leaf 14844279480323) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139104664330421) (leaf 48185458718)) (.fork (leaf 72019286728707) (leaf 70926084202577)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 51129505521691)) (leaf 53582199)) (.fork (leaf 458543538941) (leaf 62129722662957))) (.fork (.fork (leaf 58384665) (leaf 66528306044981)) (.fork (leaf 52822711) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53331750395921)) (leaf 1138976170883411369896697167948)) (.fork (leaf 42686259806) (leaf 4440565))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 44535120011273)) (leaf 4268551)) (.fork (leaf 593) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 43433863536647)) (leaf 55056939)) (.fork (leaf 123709890896077) (leaf 55810695))) (.fork (.fork (leaf 134702591025205) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018481422339)) (leaf 141304224555201)) (.fork (leaf 140204578660475) (leaf 4260119))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 136905641074869)) (.fork (leaf 1129071441495703231432567619656) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 110512261243017)) (leaf 139105067180253)) (.fork (leaf 62127843385361) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1158778375661147563935220793428)) (.fork (leaf 58384717) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 577)) (leaf 114908697059469)) (.fork (leaf 68725718556701) (leaf 13745036271623))) (.fork (.fork (leaf 42145980485) (leaf 123709622067353)) (.fork (leaf 61026049810471) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 464584073995)) (leaf 4456943)) (.fork (leaf 1158785629363652716749034520660) (leaf 4243755))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 43085619283)) (.fork (leaf 4506061) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 62125695688749)) (leaf 70927023743073)) (.fork (leaf 68727060930605) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 450892194535) (leaf 742796666782183246296282071052)) (.fork (leaf 4522421) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 54499815)) (leaf 136903762026697)) (.fork (leaf 4424129) (leaf 66527500738633))) (.fork (.fork (leaf 4571573) (leaf 1188499817268455153417690808416)) (.fork (leaf 45501833335) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1178586625400023222798062420060)) (leaf 4555181)) (.fork (leaf 53330676293661) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 414648984323) (leaf 7129)) (leaf 139104127393965)) (.fork (leaf 133605897822307) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1010224360840251973481320742936)) (leaf 101717107974313)) (.fork (leaf 136905775308983) (leaf 51517563))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 117110136316053)) (.fork (leaf 434515632827) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 34636696870927)) (leaf 130304007577645)) (.fork (leaf 52254933) (leaf 89619526868995))) (.fork (.fork (leaf 53330676293657) (leaf 113811198828687)) (.fork (leaf 52883652708) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 47380054034)) (leaf 85218258313243)) (.fork (leaf 95117218521101) (leaf 58384719))) (.fork (.fork (leaf 4587973) (leaf 138005152948451)) (.fork (leaf 68725718556749) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287348821)) (leaf 40134925950983)) (.fork (leaf 100617059377319) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4292893) (leaf 138003542139035)) (leaf 24740957888517)) (.fork (leaf 1223161534459014884902752075886) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53762445)) (leaf 250)) (.fork (leaf 99509359501333) (leaf 440556167885))) (.fork (.fork (leaf 52617515) (leaf 62129722466349)) (.fork (leaf 99517413531813) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 50870140998)) (leaf 138004616012003)) (.fork (leaf 70926889607261) (leaf 4440469))) (.fork (.fork (leaf 70927023808577) (leaf 40134926016521)) (.fork (leaf 4309265) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 66528305913909)) (leaf 455590388467)) (.fork (leaf 140204578824383) (leaf 131404458745903))) (.fork (.fork (leaf 54663675) (leaf 42414448713)) (.fork (leaf 4440531) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4424089)) (leaf 639)) (.fork (leaf 62125695672361) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 33538661785629)) (leaf 4301323)) (.fork (leaf 4555201) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 124806046703747)) (leaf 4571547)) (.fork (leaf 1005271995260933923337441165334) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4571585) (leaf 48142047)) (.fork (leaf 68726792233005) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55040553)) (leaf 436126442177)) (.fork (leaf 1247920940039705221736103870584) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 62129454063689) (leaf 4522391)) (.fork (leaf 4342093) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 141304224768237)) (leaf 54122937)) (.fork (leaf 76425118900227) (leaf 452637237995))) (.fork (.fork (leaf 22541129293831) (leaf 47245819920)) (.fork (leaf 129208120270947) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 30239724216359)) (leaf 120407194820635)) (.fork (leaf 53795217) (leaf 58384765))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 841863304062557166928214392852)) (leaf 1064700371882249584611865968782)) (.fork (leaf 35738356211759) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 99509896421429)) (leaf 103915996749877)) (.fork (leaf 29138736029701) (leaf 38521659407))) (.fork (.fork (leaf 44964896879) (leaf 4522493)) (.fork (leaf 457066963705) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4260209)) (leaf 62128917192777)) (.fork (leaf 53330676293663) (leaf 53328528777233))) (.fork (.fork (leaf 4538779) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4260113)) (leaf 470758843163)) (.fork (leaf 53959077) (leaf 679))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 80823165411331)) (.fork (leaf 57088803) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 105014032031887)) (leaf 62129454227497)) (.fork (leaf 469013799703) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 42817151055) (leaf 458677773053)) (leaf 46440415236)) (.fork (leaf 58384761) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 113810124972175)) (leaf 99513654485013)) (.fork (leaf 96214716899371) (leaf 56335047))) (.fork (.fork (leaf 139105067229307) (leaf 139103053717709)) (.fork (leaf 122606352326811) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1109271653573455062323789299776)) (leaf 121510330736837)) (.fork (leaf 127008828317795) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 57285435) (leaf 476799378221)) (.fork (leaf 437603017411) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 137997098901595)) (leaf 871577492225609516479488393296)) (.fork (leaf 68727597867061) (leaf 124808731320451))) (.fork (.fork (leaf 31339772813353) (leaf 136903761928345)) (.fork (leaf 4587977) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 15971647750865510403)) (leaf 4325661)) (.fork (leaf 4473239) (leaf 4424081))) (.fork (.fork (.fork (leaf 4563499) (leaf 55531042086981)) (leaf 4391281)) (.fork (leaf 4506055) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 57629541)) (leaf 4325755)) (.fork (leaf 4456905) (leaf 139104933028021))) (.fork (.fork (leaf 70926889525313) (leaf 49272681)) (.fork (leaf 50796579) (leaf 88520954912905))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 5021876)) (leaf 985462536780692576485103419406)) (.fork (leaf 50601672770) (leaf 41743278143))) (.fork (.fork (leaf 131406606508239) (leaf 1109271653573446052925511303232)) (.fork (leaf 114912858284177) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 89619258433539)) (leaf 123710025162911)) (.fork (leaf 119307280507029) (leaf 85218258280459))) (.fork (.fork (leaf 136905775554777) (leaf 130305886822477)) (.fork (leaf 139103322218701) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC false 13 4 (by decide))⟩,⟨(monoC false 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 445120127705)) (leaf 4342049)) (.fork (leaf 106115691372719) (leaf 4260175))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 473711993635)) (leaf 4309293)) (.fork (leaf 4325725) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4260167)) (leaf 129207851311203)) (.fork (leaf 439213826761) (leaf 54628696190))) (.fork (.fork (leaf 55220799) (leaf 66526963769417)) (.fork (leaf 5014110) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 58384737)) (leaf 4456879)) (.fork (leaf 4276565) (leaf 4243757))) (.fork (.fork (leaf 62127843418129) (leaf 827006209390692394298373619726)) (.fork (leaf 80823433846787) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 633)) (leaf 4440493)) (.fork (leaf 1188499817268455153417153937504) (leaf 53328528793617))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 103915459813421)) (.fork (leaf 1247920940039705215139034103928) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123708011454617)) (leaf 4588001)) (.fork (leaf 40133852274697) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 4506089)) (.fork (leaf 1059748007188411278803332268172) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 120406926254107)) (leaf 112707257376845)) (.fork (leaf 4588027) (leaf 133606166782051))) (.fork (.fork (leaf 4424109) (leaf 55777923)) (.fork (leaf 29140078370853) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332287234073)) (leaf 96214716899343)) (.fork (leaf 35737416622125) (leaf 57252663))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 172)) (.fork (leaf 55401045) (leaf 48722395174)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4407695)) (leaf 1267728283084220674327277207680)) (.fork (leaf 56908557) (leaf 96210421899279))) (.fork (.fork (leaf 42334217707533) (leaf 133)) (.fork (leaf 56171187) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 130306155323469)) (leaf 69827243532351)) (.fork (leaf 822053845287203943693542834188) (leaf 478410187567))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1262776220732490710621275799678)) (leaf 14844816416771)) (.fork (leaf 4497955) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4366867)) (leaf 53942691)) (.fork (leaf 58022805) (leaf 4456937))) (.fork (.fork (leaf 122) (leaf 69825498701855)) (.fork (leaf 4309361) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4522395)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99515801968661) (leaf 51129237069837))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4506063)) (.fork (leaf 635) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54843921)) (leaf 26939175854089)) (.fork (leaf 110511187435657) (leaf 140204578791547))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 68725987057741)) (.fork (leaf 99509627953173) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 96211495673871)) (leaf 53332555767885)) (.fork (leaf 4334095) (leaf 466194883345))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4489665)) (leaf 435857973953)) (.fork (leaf 70926889525345) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 69827109511223)) (leaf 139105067163771)) (.fork (leaf 4432411) (leaf 66528440148023))) (.fork (.fork (leaf 4407791) (leaf 681)) (.fork (leaf 4301323) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4440501)) (leaf 140200686117039)) (.fork (leaf 688339998553290462583100424198) (leaf 24740957921293))) (.fork (.fork (leaf 106115288719541) (leaf 38655893521)) (.fork (leaf 792339658304644129070137081888) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 4489631)) (leaf 5218380)) (.fork (leaf 85214097530891) (leaf 70926084087873))) (.fork (.fork (leaf 123709085573265) (leaf 110512261177481)) (.fork (leaf 124808194449539) (leaf 792320313167227029817276104736))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 673482905652448238364382052364)) (leaf 140202833862815)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53975463)) (leaf 72018749874179)) (.fork (leaf 57729259741193) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4268551)) (leaf 1109271653573455062324326301760)) (.fork (leaf 31339638497305) (leaf 141304358985967))) (.fork (.fork (leaf 49796268086) (leaf 467805692693)) (.fork (leaf 44533509398537) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1247920940039705221737177874552)) (leaf 822024830477183337389646970892)) (.fork (leaf 58384725) (leaf 49649559))) (.fork (.fork (leaf 106115691307167) (leaf 85221614641283)) (.fork (leaf 106114751783085) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1158785629363652716749034913876)) (leaf 4456865)) (.fork (leaf 128107132035209) (leaf 4972590))) (.fork (.fork (leaf 123709622493337) (leaf 4374825)) (.fork (leaf 4210987) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC false 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 400688636641)) (leaf 46843117578)) (.fork (leaf 106113677861009) (leaf 70925010083873))) (.fork (.fork (leaf 51809779796) (leaf 35737416605713)) (.fork (leaf 141302345244833) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 426595820325)) (leaf 123709890928845)) (.fork (leaf 123709085556881) (leaf 4407707))) (.fork (.fork (leaf 44535523156041) (leaf 57731139051561)) (.fork (leaf 645) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 88521357615247)) (leaf 58383297)) (.fork (leaf 131403384741935) (leaf 4334095))) (.fork (.fork (leaf 55530505183301) (leaf 4276563)) (.fork (leaf 51138609226) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 1105924)) (leaf 106114751766697)) (.fork (leaf 101716972740661) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4473237) (leaf 4227345)) (.fork (leaf 66526426865737) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 62126769446957)) (leaf 43432789811215)) (.fork (leaf 851768033450251791294590943256) (leaf 55990941))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 871577492225609516479219892256)) (leaf 4522465)) (.fork (leaf 4555177) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123710025113807)) (leaf 52435179)) (.fork (leaf 66527500738601) (leaf 54319569))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 18143888220177)) (.fork (leaf 141304358772929) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 133606435217507)) (leaf 629)) (.fork (leaf 4292907) (leaf 4342033))) (.fork (.fork (leaf 62125695672337) (leaf 15976151900248694787)) (.fork (leaf 68727329169461) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 836910939368709853920291733522)) (leaf 69823350956087)) (.fork (leaf 4506031) (leaf 128108474425541))) (.fork (.fork (leaf 88521357598865) (leaf 46732801155093)) (.fork (leaf 1015176725534081272640691126410) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 649)) (leaf 906244044492244896076461097006)) (.fork (leaf 4522423) (leaf 4522489))) (.fork (.fork (.fork (leaf 58384681) (leaf 95115071037483)) (leaf 122606218076311)) (.fork (leaf 101716973658265) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53332555702301)) (leaf 4571537)) (.fork (leaf 120406926319643) (leaf 22541666230281))) (.fork (.fork (leaf 18143082831881) (leaf 124805778268291)) (.fork (leaf 54494462076) (leaf 44531361898505))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732825)) (leaf 931005867666333555936184696888)) (.fork (leaf 1079557465668652625655670014100) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 123708011454609) (leaf 127008828055651)) (.fork (leaf 138004481663099) (leaf 47596229)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 1129071441495734758279226654792)) (leaf 1138976170883411369896696709196)) (.fork (leaf 136901614297269) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243789)) (.fork (leaf 35736342749201) (leaf 70926084087889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 58219437)) (leaf 4530727)) (.fork (leaf 70927023349823) (leaf 57826173))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 103916265447477)) (leaf 4522389)) (.fork (leaf 138003407855771) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 643)) (leaf 4456953)) (.fork (leaf 22541129293829) (leaf 4473271))) (.fork (.fork (leaf 40132468775) (leaf 26941189365777)) (.fork (leaf 4407759) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 138005018534011)) (leaf 4358529)) (.fork (leaf 95115071037453) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 476933612333) (leaf 123705863905425)) (.fork (leaf 69826572574767) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 437468783299)) (leaf 4473301)) (.fork (leaf 58399683) (leaf 112706183602245))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 70927023825007)) (.fork (leaf 98) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 141303956119769)) (leaf 114912724066449)) (.fork (leaf 575) (leaf 97318524526737))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 56351433)) (.fork (leaf 4424149) (leaf 51697809)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 29139004465157)) (leaf 53332287332425)) (.fork (leaf 52212482138) (leaf 4211027))) (.fork (.fork (leaf 96210421899303) (leaf 66524279119913)) (.fork (leaf 57645927) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 68726792429613)) (leaf 85214231765019)) (.fork (leaf 1208302022488926717672722595944) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 4374827) (leaf 68727732084845)) (.fork (leaf 615) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 123709085573321)) (leaf 89620063739907)) (.fork (leaf 4227429) (leaf 53689057392))) (.fork (.fork (leaf 623) (leaf 54483429)) (.fork (leaf 69823350956063) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aba58fc349155d2c765588625155d2c6e55882f7155d2c663b58aae962f2abc2458ab0962b2abc35a8ab096272ac41e38aae96232abc0568ab0961f2abc4598ab0961b2abc2e48ab096172abc1518ab096132abc11a8258960f2abc35282589327264c5574b05955e091c5584b0381622aba580c8bf155d2bfe2e78aae95fb0acc5574afb8e3a2aba57cc89f0b7a030257bc5bb0902131434582190f5a04dc3ad87d915eb0ecc0324af395760442578c30708c92a8655084d905212ace3738aaf136e26cc5594acd959a2b1c24387611146028427688df15552afe1a18abf03892bbe54e890302be0a1c19c83bf09e62bac24a871b117a212415f8aed150a18ec34d88ab0c0e246c2a5840095db06a4530820b03892bae5308ae98f4e20340e24ae7953a240c4ea89d3044a057c3038aa495cb2b1c4bd897912e62b944bc897315b60922572c8c3141209242b6861901412b8e4518ae189da237a56fc91712e615641244add92a2079256dcac705e60284351861909da15b446f8a0b15b308045684ad78a6213cc1df802f067208e4148811714ba2b5622c81c495a720f42b3824c95a321b4568893712721f9421b806d07d92b4654d879f01ae1b6403687e5127a10da567ca9d120608940af860715512b362e08ac7839a2b2e39c820110da2b245658939127a2b1a565cacb04e219c439c82c90402230c03689f5086d2b2e06b83ed0f3e2a6c49b87e513de27c421b88c30b1a0b243384ac9927624fc563c8f715361f94562c6d90f3d2b0e4ca88c895830a1c19c83be957f11643704abd83be1b3255dc3b905e603b434788fd0a2202ec42980d10f252ae61dc8a0d15712ad63d38531101a1b8455a4ab9922e00ac2ac856d12da092255bc383086d2ad61a18a5703892ace1018054956321ac5564aaf8b122ab6346839a95572aac4b68248955715b4504824912de230a554ca7b15022a9e1d789d10d352a961d78a790d352a8e1488a630f8d2a8644a8a9f903e2a7648182de953717ec2854a9985c6128a54bc75109452a5641284a295271a5c2514a918752128a547c4dd09452a3646984a2951707bc2514a8989460dbc0c34a878946217c0c34a85894609740c34a8389461b1c0c34a8189460f840c34a7f89461e340c34a7d8946129c0c34a7b8946062c0c34a7989460c440c34a77894602943624a75894622a43624a738946170c3624a718a0615ea537c6c50e82128a536c6c508c6128a535c6cf0d8929a6362830307bd299e362849b07bd2996362817907bd298e362884f07bd2986362856f07bd297e362824b07bd297636286bb07bd296e36283d307bd296636280b707bd295e362872307bd295625181a10189294e251831f0189294625180170189293e25189230189293636286cb0619292e36283e70619292636280cb0619291e362879106192916442857a948710942bd4a418faa15ea51fc4f70af528f631f857a94770d5c2bd4a39809215ea51bc33b0af528d62bd803104b128ce2bd85db04b128c62bd844304b128be2bd87f304b128b618680890d8928ae18688930d8928a618685af0d89289e18682850d8928960a480c49447202c0624a218a5e031250fc2090189287633c80c494370e2c0624a1980e2031250bc877018928562ca80c494270f3c0624a11818a22ec3c44a0f818a0abc3c44a0d818a10cc3c44a0b818a1f843c44a09818a14143c44a07818a1b441864a05818a033c1864a03818a1e5c1864a0185e215ea4ffc30d106203124fec30d0aae03124fdc30d024200024fcc30d09fe00024fbc30d0c8600024fac30d06b600024f9c30d11d600024f8c30d0be600024f7c30d05a600024f6c407030d27ae080818693d30d040c349e791b2061a4f2c5df030d278e030818693c315fc0c349df84c6061a4eec3e5030d276e0c38931094527660c3862d0945275e182818693ab061c12884a293a7061c46584a293a3061c39384a2939f0e4c12c49cd80f209624e5c87f04b127262d18258938f09f412c49c58dda09624e1c3df0a121b124e0c1dd07bd26fe0c3811b0f1126f60c387d70f1126ee0c384f90f1126e60c381d50f1126de4898258936b053c12c49b3901e09624d8c53704b126be1098258935b0e4412c49ab90fa09624d4c59f04b1269e13d8258934b1b9412c49a384b2017c2bd49a184b221842bd499f8afa09624cec25904be15ea4cdc259095215ea4ccc259031a15ea4cbc259125e15ea4cac259017a15ea4c9c3bb04b126462488788931f05c43c4498d90861e224c5c0af0f1126263238788930f23b43c4498585aa1e224c1c7890d0a03124c0c78900ee03124bfc5a10f1125f63c486eb018925ee3c480e5018925e63c484c3018925de3c48329018925d63c48021018925ce3c48909018925c63c482e7018925be3c48755018925b63c4847f018925ae3c48435000125a63c481250001259e3c487e3000125963c485070001258e12c82c30af5258609d825892bf1ffc12c495d8a4609624adc1fb04b12566333825892af0004432878892ab00042c2878892a70004136878892a301cc000494f90f200024a6c5990001252e00d800092931824000494785c200024a2c74f0001250e00087bb061925060008729061924fe00087f1061924f60008517061924ee000836d061924e6000805d061924de000885d0619) (ReplayFast.packedGroup 6 0x311629f83fa986f1d6c24a87ad0b9a1a2c1b088f10a7e205438d83fb026e1dd43078035149708b41ac8064982308b40324a4d86722a7c04a4b4d917a189c01a4c438a7e20541fd81370c1e3104116826900c92e2614f87af0aca1bec36b8aad0f92211449c899511921af444b888d0c3615d411384ab126e2dfc4b6875d076a2e0c32e871112761b245c4826700c62e8c5cd824f074e15dc04683d705120b4409486b1115e26dc4b981af098e171462185650df624e44ca88c90d7a225c2ba8227095624dc5bf896d0eba0ed45c1865d0e2224ec364897310d2275a621c839175a2be44eb86f713d601344f28ba50cfe2c943f38a290aca1dec37f8c43147228ec18086cd169a2b3411088fd0a2202ec429819b03f225cc27180990eb61eb434588f1149a2a841488561185229da5a6c9fb04d5310e5668939132a232412783a70ba22c1c4a389b7115e1ac449b86bd112e19745c1896d1276099c36480631382270c4cb894907ae0a2417f8ba3011a15dc4b98af90dee0b445d2867f16721de45d5856503460be424782430dae2ab43e48845174e2df4007838d029a116c15388b506120cfc1f18a070ff2310c5a58b4d169e2d440668499182202cc2dc82bd04421dbc45b813711fa0064322851101b61cfc05d85930d06214c0a286e903360d4400f837b0e1a059441b83ab005a040c2d5813508e2195c525826b068a16ec24084c5043223c45268aa1052215846148a7698872b340a682a70e320c244b985650dae2ab43e486b116fa15e4180822111fa144405d8853188630dc4788a4d15420a442b08c2914ed310e33280d10f25310646b8b570bb930fe369849d07a930f61ea812d00b130ee192814c987329fc54483af15831f1c54e8ac109e530de01b85bb0902131434582190f5a04dc3ad80990766138c032826b04d229241ae4a778e3621245338aed0f8e18ec57586ad092a0ce445e8287057e2a7453f83ae949b29745438acf057e0a1c45e802f092a15846148ae8940f281c5268a5314ee063a61ac0df109130ce4298c318d1e02ec28888fc985f125445e4c2d8dc21252551c1d1022e2a8c1df4c2b837628da525ca471492292c2c0886306ee2334132800a98530d542798aa30d5929be5378322971324dc5c480ee984f1f2427389b70fb6196c612c1d910ea267a611c5731843231c0f185ff073a2b3260fc8f70fc930761488c1b94c61f1a60cc7ad0eb5305e246818897bb1f2455686d7172229140da87bd124e2d0c5ee4c1586ce1b32609cb49030530460c18300981f19a409580fe981b086c605c793032e1b4c3bf4c0993b20dca56dc7a3133609d2563cac715b618644618a090ad9301e4db8b01115e0762602cbc71185300e347879311fa3006068851110a602ea4f7c9ef086d2ffe27686a304912ff64298bfb81a21e4a5e9cbd312692fe65d383eb049200d44db8b010ce607625fbc30f17e205ea5f7c9b1170225c41c28bef0ca12fd6189812b0fd12b265b48784956f250455b8ac895570bcc2f4834b09da228c351861915552f9e5c88a3d022a2f9a5f9c7c915592fc6420819897df253440b4bed860e24d25f5c6f911492fa63668b6517cf055c3bb4be58e2a180c01a4be396de0e1433986cd0ad6117401a4be18f7e2ddc04a4bdf864a0e7a5eec77708f228da5edc84106252f6624684ae97af1b5c5564bd58df207025e9c30700212f4618a841f00192f3e49a8307124d2f361a289fb04d52b8e4b6896f0ada230c30c8ae29797228c2764bc981da0bcc56386a30c3213b42b6897513e6230c5688bc791be0802566c4d3159a08045e2c9f313ee2b425e1c343038a203406f4aa38f8e298c53e8a8315462ed434d89d117812a8e112828706722a8a5e0c3af05222a745dfc28706712ef65da869a977708941438339077e0d5427988ab0f8e246c53e8bb98802152c1d74bb792de25b45068a0f142215b44618ad10f26080446f84ed11461864076868f11fa27ec288826b0176138c429866501a12ed64818606953b2a740af4a9f953e022a563c0a1158d2b2e3e78aca955b08745564bb3810222225d8c5a705012ebe37983fc975b13340d94bab8662009a5d4c9110c292e9e2428168974b20bc2aa4ba384621a825d0c3b7013d2e7e44f85bc973b0a543824b9b8826042a5ccc34700712e5e46d85e2972b0b143994b93889e04f25c8c8010a492e3e0ff866a971b0dfc0354b8b81aa1e6a5c4c4b5033d2e1e18e8014970b24843114b8385ea1da25c0c83d0acd2dfe11f86b296fb0f140554b7b82da2ac25bcc55d15612dde3558ab096eb17ec0f94b738bf6197a5b8c5fb06e92dbe55883990af529165228ab096db13245584b6b83622ac25b4c32f15612d9e0118ab096cb24345584b638c222ac25b0c2ef15612d7e3af8ab096bb120c5584b5b82ce2ac25acc26f15612d5e55886d5155d2d565588799155d2d4e55884b3155d2d46558819d155d2d3e5588319155d2d365588013155d2d2e558891f155d2d2655883a30af52d1e2fd8066968b160c5584b438bf624525a0c639155d2cfe1a78aae967b010c5574b3b91c62aba59cc5ed155d2cde1658aae966b2abc0148258936f26dc5574b33955e185c12c4b3191422aba597c5bf155d2cb614b8aae96571c1c5574b29882a2aba593c10d155d2c963e58aae964713a45574b218396)) (q (ReplayFast.packedGroup 6 0x251c26381af132e1c4414f8b7f16fa07242a08c2707d2225c21c8c5698cf1f245568c670dae1ac43808c65139a316424a8abf954629645308abe98df1d6c1d94c3781d207d2636c2fb0c4e0f4401a836103ae205409b4c5998b2308c4b987110b8a24ec271866515762edc15f88bd11e227cc4fb89f915a2230c10088df08321ae457b834506f612c43c94c5993f609aa62bc9fb1456315c1354c25984a319c3588c250f922ab436b870118a62c1c4a28947098e06bc4cb8c5912e61ebc2e28c6718ca22bc4e689c918da30dc61c8ab498db0afc52583f30a6230a437f4c37986e0262612cc53098e06bc4cb85c5160e25144a38c2505121c7c5d289b7129231b45838945128e3094144871f18b226dc6378973128a146c220822708ee10ac1128c07050e2b5c04c875b0f5a1a2c478871b109229fc5438a89075e0a443e3854b0802246c455863b15d92b5e15f8a4b07e614c456b8bbb183931be4cf89cd138131b65d086b103b2048c1d3825b12662d044e04c698d361d3434a4c67835e1ebc6334c53932e06bc3d784c70e220a7c5bf8c5318d22c1c4a2894716fa07242a08c2707d2225c21c8c6d1456315a636c9fb04d531a63e48aad0dae1c0463289a318d227ec1354c698e220a7c5c0894516fa24ec2718665176e2aec4f989f713f2289c5148a2b15a2230c10088df08321ae45fe830114722da456483090c62000c15388b504821adc19a84db0e862d0c51b8b5318d2284a635c3d106c131a62d28a1500f531265cf8a0695f30fa42a081c898a72c1c4a28947098e06bc4cb8c5318b326dc4e7856513cf267c0ec851b0cee10aa629c99712e61ebc2638c530e020fa42a081c918ca27344e489e701321d6c3d6868b11e225cc5438c39052229dc37f49e7857e279c61486fe98a7265c0d784c7160e25144a389b718a62c1c4a286d7155a1f244db8875133e110423b897318b20afc57c80990eb61eb434588f1117a2bac24a4c5383b214042158289044e1c7c28d899f139a2702633c7c918ce2ab438086d697471004552c3a50a961d345524c63821e1f4447c49e781321d6c3d6868b11e222f455a849498cf26dc4b989471292251449c81d90a0210ac14482270fba01144048b999732192a4fec9fd168531964db8949128a2c1c4cf8c650fee2e6441083530a5931964db8973129225145838939133e0dc43fb828910421f741a9864b0a5930964db850106e2309256acbbb052229ec56a8c1a95f32eec1488c1d14f62b562798ad5075d2e2635686fe98b302643ad87ad0d1623c438d884914fe2a1c54483af05221f1c2a58401123622ac31d8aec932f27ec5bf829f0e22131c0d789950df624e446483d7051204a44cb8947128a26dc28081d90d62159460385c515462df41358c5712e6316461c82bf14960fcc22c8a610389316604c875b0f5a1a2c478871b18b22bac24a4c598b9a0d8429f881507f604dc307822d00ca0d6401a8aeb0ee9315e5148c5698732a1c61c8290932f27ec5148939132a1bec464893716fe25b435e88970eba0ed436b8aad0f92251c0d78945136e0f5c144850103b2211435885650aea089c255824f074e15dc046861b0b2204a44cb87af098e31645ca8b8916fa0a7c388826b18ae2e544b985c512762be44eb8c65172a25cc04c875b0f5a1a2c4788c67172a279c63186fe98cf0afc45e849513ce1bfc614853115d20fcc17d83d118cd31661358a291272265437d88c916fe06bc1eb82890252131c388829f16fa316449c89950df6232412783a7132e0f5c14485910d7a225c30d85770aea089c2558945035e1404603893716fe25b43ae83b5128e26dc0ec8ba70aca1ac436b8aad0f9221144b989d712762be42e284c70f5e226c5be8ba30df61b5c55687c914a62a1c1488c3915d6314a5d1c2bf174602643ad87ad0d1623c445e849518522baa5d1c6ff13ce071c5d1804d1891316656684e318b2199451c8301044223f428880bb10a603443c94c57959a138c3328bb718ae28e4180822111fa144405d885301a21e4a62bc665157624ec62b4c6786c2193429f844d07f610246084c6597362e8c43481bd13d220e2631c0990eb61eb434588f1185225cc5438a77052130463078c1098c3206c1804c5f848222e256ac54b077e100430f4c499546265c1f88bab18920fcc5308ad498a702643ad87ad0d1623c438d84950eea173401a83610a7e205462183fb026e070430788b5045a0aac032826918a5317631d867a98b70efc2794c599276138c3328abb176e315e4f989f713f22b444618c5704020a9c46f830908321ae45fe8ac906012ff6566822111fa14445fe80ba976f27cc5db4bfb97f6214a62bcc231842199435b814d041a1e4c50984b101a20b640fc817d189e065a62acb6f0f7d2b265a48ac893cf2e6c02689e701b130a655085611851314e3f681da98a304b402c881a955f2e3455749e793ce20e2558c8bd11e12abe1c0866d155e04745584acf82962a8e5518239154300bc5508acf050d313e4db8b8f1426055c3668c4d963e1432625c4190d71312604c875b0f5a1a2c47888bd05f6189c1e8803506c214fc1fd860f045a01943f6804b0e320aac15388b5018e07045038c4381321d6c62187ac988f183c34e4a4b81321d6c3d6868b11e222f417d862707a200d41b0853f102a0fec09b860f1495) (q (ReplayFast.packedGroup 6 0x138c33289f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a24d41e4892706120a9c28c809b029a1adc0fc8a69145a28ac4cb8b8112ba0a4448d840118f2205c6318c9b17c214cc57788f10b7612045338a69145a28a44fc89f70d1603a40fa8773192e03ac3668a451926284a54cc6d7041a0e345568bad1532139c3e4879314262a2c068815705b2286450f8b6f14e230843668197042e28dc4d88c4f16ae0d3415a88d10f7e089c6328bb3070e27240ad80d897af139c5eb4bc3850e1a6c5da822494ef03f44cf4c6595523192577c9f913ee25cc15f88bd092a2bac56a8bb515de03ac3668a451926284a64bc9730f26056450980d116de324c61086cd0666325a631cb9d12e62edc15f8c5906f62f342dd8481098a01f42fa82b1053e24ec4f989fb04d6138c33289f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a24d41e481e106120a9c35b85c512ba2c044db843911a2225c23b8aa918f61f6c56a88f103b22bac3458ba70eea1eb40748a130eb607d41d9806518ca180c01a871518c52f864b982bf14d2299c5168a2b145227e44fb8c9b193a14cc1d78a9d050e0ce41df84f315d6125445e88f10d1603a40fa8773151531e61b18659044e11dc55282b50a96326c1d78b6f193a284c0758c930d99265e4cb84e7155a1b5c41386fb08f606bc3d784c70e220a7c2e28b7d12ba2c044db8b0718f206bc4ae8b01136e2f8453b89cb13c6076428082890e3e270253bc0990eb625cc3d6868b11e229dc4e28bc318720afc45e8abf09292f0e04c875b0f5a1a2c478871b1786212253bc0990eb61eb434588f114d20a4453b8c290dfd2f8604c875b0f5a1a2c478871b1092265c2738aad0dae1bec263895d136e25cc583899f0882314a63ccc7913a22f844ae8b01136e272c4f181d90a020a2438f89c097c3267c32d851b0882225c1138c1b087210ac0ec80a9047a277c6504c7998f2257458089b7160e267c1b8865b0a3611041448897044e0024439842b03b22e9c23b822512e62edc15f893b1552275c4f989f713f227ec5138a2914ce29a462c8c7b15a2230c13587c705220dec478820109c62f3434588df0cca16ec3d68abb09020bb420c84c50cc22ff435c807d06022da42fa8a390f0a0ac43188849116a2bb4202863b11561ab448d84010b62152c1d78b6f14e21bfc06c8bb30a9a2f82650c973176e0afc4db893b13e627dc4fc89fb144e28a462c8aeb15a2230c135837b092a08042718bcd117a237c33281f90b7623c455d8c15090210642628bfd0d7201f410c830115ee17d409b82b1168a1dd45dd803498cb25cc5db82bf14ce31643e3837b179a16ec24084c500fa17d415888490dfe2bb4356863a993f29146494c7998f22edc4ae8b01127627cc4fb89f913f6289c5148c5915a2230c135837b0402138c5e688df0cca07e42dd8abb08322ff435c830116d228e43c283090c6224d415388b507921adc202892714d20a4453387c712e60afc24084c500fa17d41588849138a327c4b982bf0902131403e85f50562212451c8b6913f227dc4e289a3136e145446881d9174e319419c83bf09e62f0a64fc47715aa2f0a64ecc991937313c3c98a1301a20b646108196993326dc5b78793142603446498c210d9a143458f8c97832e3256398870298cb26dc1438a9f044a2a746324c79934625cc5db82bf12ba2c044db893b13e627dc4fc89fb144e28a45338a6918b22b44461826b0f8e0a441bd820109c62f3446f866503f216ec55d8481083213145fe86b900fa0c045b485f514721e1415883090c6224d442482a7116a0f2457686b7080a249c31d86ff0d5a2aa419c851511a20a1c54f81d9044a2a745d38c65976a0ebc53c8b6f0d36284c6328b9102ae31e2632cb6f182a31945d98be099272e4463cc4f10eed306e55483bf06aa13cc4558c1b0f8e31e41484a7792e629dc37f4c9194c20fcc55181c4991f2e844994c8d9382275c2e885130321322e246819299132ebc3494c878a7e1bc40fa4c5b98b61f1a642c7930da61272641c095075e2a742d84c8180ae0cdc47c4aef8d3629e45408a83075e0a4457787c698ff19a45ac4c2f8a7e0fec307822d00ca026448586610eb61eb440a8c43026e137c13483c9014631ca629ca6715da1f1c63d89d11552314c1df82bf09e630ba63ecaeb092931ee38d884915da11dc6128ad5057e30be5758c2e987f0164083812d0a4230fa629ca85150e2a2434d82910f8e1d3431d83a518a531e648d8a8318ef100434d874d07492aa623b8225050e187c19c840105220e942a5874d155131d656a853107e60bec2e683d1092a0afc3d38c250cf531ce20e8a350225308e2588c22984305f46104aa195421582566c22115992b3e567859695472a8c22c4af58fa2220a636c62718da00d43d687150eb62bd25e1ca5914c22f0a552c477154931a663487b898e322ac48d829098af315c4774c1d84d6138c3324bbb96d220ec51f85a50f0a1d0c56bc41f0005316661184b10f253196366816306cd2e664db8973128e25244a28939139e15940ec850108560a2411387dd008a2e6422b4c578796305c42c4c67976613ea612ca7f150e2a241d782910f8e152c31d8c538802246c45549978f5e131c4cb8c53184a319c6128b07128a) (ReplayFast.packedGroup 6 0x31ec4d489b10d9a29145cc820d192611aa63dc973176e0afc53387c7153231641bd8bcd0b761204262807d0bea0ac44248aed0c760a7c4fd826b09c619943888b7d03f228ac4cb85c5170225745808b07127231ec61b829f127627cc4fd826b09c619944fc88c313ee2b4410088df17fa0c043888abb08321ae45b48a3916fa28a4513878506120a9c35b8c5903f22edc4cb895d160226dc58385150882234463281d919362ab44f18bc314ee1b5a61bcaa90d5a30dc04386fe986f205c2fb88f3186e27444ae8b01136e2c1c47983630cb2225c1138c1b0fb6196c15a81d913c602a411e89df133e03f46504c7b92e60afc53387c718f6100462c837b179a16ec24084c500fa17d4158884915da18ec14f893b13e627e446189f715a2080446f8bfd06021c4455d84190d722da451c8b7d1452289c3c289350792249c18482a701361adc5168a2b132e2e044ae8b01160e24e463c8b9b053e24ec4f989f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a000c1208743126a0f240f0892706120a9c0d3809b029a1adc47d8a2d1456265c2e28b8112ba2c044db86590a2a2344632881703b2326c5568b9d010e224436b8be1174e27dc4fc8c9b14ce1f1c62c837b179a32744b982bf0b761204262807d0bea0ac45338a3916d229a45308a2d145227e44fb8aef11e21a2c3d6875b076601946518715192e2eb44ed8322992f325c5498a9700ad328e01a877515d630a437f4c9d93ee27e451c8b6918b20dec5e685bb14d228b45148973057e32741d78291153a0a1c24084c500fa17d4158884915da18ec19c86ad0dfd2f86299846b142e28743c9821701a22d4c6108c9317d2313464c4c7995521ab463c80870dfd31e640b85f711e631e461b4b9982ae284a61bc289112e1b5c1eb8aad1192309a63dcc5906f62f342dd8481098a01f42fa82b110922bb431d88ab14d2246c1484c4d8666313264cc703032d2a6614f893b13e627ec13584e30cca27e446189f715a2080446f8bfd06021c4455d84190d722da451c8b7d1452289c3c28309054e1adc62c837b179a16ec2408973176e0afc4cb895d16022a6464c86d7155a139c63d8c3717320e5c6324c7b99321b5c5568a99176e31641bd8bcd0b76120414f893b13e627ec13584e30cca27e446189f715a2080446f8bfd06021c4455d84190d722da451c8b7d1452289c3c289350792249c18482a70d6e07e44cb895d160231ec63289b10d9a29145098a23192531ee4fc89f712e631ec478868b17c131963e484e7170226dc32c851518c7205c0d281d899332a6414f893b13e627ec13584e30cca27e446189f715a2080446f8bfd06021c4455d84190d722da451c8b7d1452289c3c28309054e1adc62c837b179a16ec2408973176e0afc4ae8b01136e2c1c4d483f5193230dc28a84411786076407e89e3133d326654c83f5176e31641bd8bcd0b76120414f893b13e627ec13584e30cca27e446189f715a2080446f8bfd06021c4455d84190d722da451c8b7d1452289c3c289350792249c18482a70d6e07e464c8aef11e21a2c07481f50a86284a64cca9907ea26a44b98bb7057e31641bd8bcd0b761204262807d0bea0ac44248aed14ce1f1c31d88ab053e24ec4f989fb04d6138c33289f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a24d41e4892706120a9c04d86b703f229a4516899717022574148891b080231e440b8c9913522edc4fb89f9145228b44fd826b09c6199462c81f90e2224ec46189f315a2080446f8abb08321ae414f8bfd06022da451c8b7d144e1e1418482a70d6e026c49a83c9124e25cc15f837b179a16ec2408a670f8e2a644688c9d075e2a741438339077e13cc5758495117a23c434580e903ea150c5094c9988ee152c1d78c63193130de4e889f913ee306c5758495117a284c47885430d1630da5e1c93b13e627ec13584e30cca27e446189f715a2080446f8bfd06022aec20c86b916d228a45138785126a0f244938309054e1adc62c81f9176e257458089b70a2a23440ec89df182a29146498a1297c303a4509854303e92a6653387c7053e24ec4f989fb04d6138c33289f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a0c24153814d0d6e31641bd8bcd0b7612044b98bb7057e257458089b7153227445f0851503b215945eb8b0112ba26dc28a81d913c61104388829f0b8a2df458389a914ee29a414889d1127627cc4fd826b09c619944fc88c313ee2b4410088df17fa0c0455d84190d722da451c8a29144e1e1449a83c9124e0c24153814d0d6e31640fc8a2b176e257458089b70a2a23440ec8c9b015208f44ef8533194230542798a4517220efc24b833915262f0a5f0c4c500fa17d4158884915da299c3e3863b115629a4148891b08020e945158a2913f227dc60d874d15d61a6c24a88bd142623c4028868b0a6603a43b981f495330a7c49d89f313f609ac271866513f2230c4fb8ad10402237c5fe83010e222aec20c86b916d228e45be8a29144e1e1400182410e8618c445a840509b60c241538519029a1adc62c81f914d2299c5158bb7153226a44b98bb7057e31641bd8bcd0b761204262807d0bea0ac44248aed14ce1f1c31d88ab053e24ec4f989fb04d6)))) (q (q (ReplayFast.packedGroup 6 0x26a440b86030dfd31665808973153202643ad87ad0d1623c4629851512ba26dc5c381d9174e2bac32c8c9114d2299c5158a2913f227dc4cb85c517021f1c27983bf18b227442b2823d01520a44273803506722ab414386d7044a26a45da88170d362e7454282bf1426292c50d8a171432015c549853298b32e1c5758973153202643ad87ad0d1623c462988d119220bec4fd826b145a28a44cb89b7187232843c982bf142a28641e883610a7e0fec307869d020e14843fe86d30efe326462c8973153202643ad87ad0d1623c45f08c5298b300d438786cd193b26c46268c26957325cc2e688bd06c20afc29f8ab907f61e4c37a860f0a8a1a7461f4bc397862bac64e800304821d0c49a83c903c2249c31888b509b60cd418482a70d6e25cc54c80990eb61eb434588f118a6095c62c837b179a324417d8a6914ce27e44fb89970e2217144a48b7d12ba2c043e384f3077e278c1c289870ce601fc54e89d105220ce41438225176a1a6c54282bf142622f41e8862706c2193401a853f102a0fec307822d00ca30bc561813705822d3254eca670f8e2bac27983bf12e62a6404c875b0f5a1a2c4788c5307ba145464882fb13f609ac5348a2b144e27dc4f987110b8a25245be8b8112ba25b449d8c3919421e4c15f88bd07a2189c1b080350a7e0fec307890b0d3a08b408380650e2a2b0c2d28a1f14422d4c64f82910d9a0ce43fe828701a22a7442983af0176144447e868f01da2b1c5fc8c6293c7299c3e38aeb09e60efc00182410e8624d41e481e106120a9c35b897301321d6c3d6868b11e2314c28a8659192229a44fc89f7170226dc0ec8ba713c627442b2823d01520a442738339155a0a1c36b822513522ed440b869b173a2a1415f8a13117a292c57a8627144223e401a49e3974e2bac00182410e8624d41e481e106120a9c35b8c9105f602643ad87ad0d1623c44b98c3919420afc45e83d10c4e0d8429f881507f6183c485822d00ca30bc09b86b10542198401a87ed0e2a2b0c51088f8969b2cfc226800507b224ca5fcc0350fda2fe447c4c2f968a1f642d24c799872274434d8291176a2f7619c8225050d2f0e64e8935079207844b98a9901321d6c3d6868b11e2314c1ee851513ee27cc568820113f609ac51389f90e361c442e2894916fa2e044ae84950eea173445e8361057e14fc5068a4f14a20fec57187930c1e242c076869d045a1a3c083806511fa144405d885301a21ff45e18385130e19cc03f86cd006a1c5447c87ed0cc22f744d18388978712542e683610a7e0fec307822d00ca026448589730eb61eb434588f1117a0afc5288a4f102a000c1208743126a0f240f08631116a07044ae8b01136e07645e18ba90e2a169447c8b450fda04dc3588660993b18c445a81c106120a9c35b8973153202643ad87ad0d1623c462988d10882145432c89970b8a2e044ae8b01136e2c1c5c38c9d03b22e444d88817184e2e7463c8be1185e2d344ef89e314ee0d9a617cb0112ba26dc5c381d9174e02643ad87ad0d1623c44b984951786173445e853d06c20afc5298a551872159411e8c2e98f32c044b980990eb61eb434588f118a614544ae89b7170e07645d38b91126a0f240f08631116a070446884410e3621245768b0715d612545e18c79117a2ea429e82bf14a22a1402b8bb3182a03f4075899f0d36278c5da8c24993b2c045c3895d136e14540ec800304821d0c31888b503820c2415386b718b20dec5e68c9114d2299c4fc89f7153202643ad87ad0d1623c438885c516fa25cc3e38c9d14ce1f1c5808b8712ba26dc0ec8631116a070418482a70d6e324453480990eb61eb434588f112e620ec2788bc315d613cc1df8ca113a202a414880350672189c14388bd044a0afc5da8a850d3532763668c7915d613cc1df8be1169a27441488339050e08945da869b150a0afc50988bd142a2bd2629c71b18a621225a6caeb192225cc61c8ca1057e1f445a64be198522e1c4ae85150cb2265c5c08c0709ce2ab436b89a9102e180c37f4c79970e27dc4f98ad1040227ec13589f9092a2f0c2e687d106c22b8c29f80ed07f61e4c347860f11fa1a74288810701761ff4068885299432bac4fc89f71872284a5e1cb0112ba26dc0ec8ba701321d6c3d6868b11e21c6c4b984950eea173445e803506c20afc60382a10a7e2054529813707f6183c485822d0cc201944f3c7d918852ede59f893295330a7c5be871115322e1c1c28bb709c627ec1354c638cc22d0c1c489a3146d2ede5db893b0cca2aec4f989f713f2289c5148c5915a2230c0fc82010d9a237c5228a3b08321ae45fe8b6506021e141848935054e0f2435b892717321dda553c401074a152c3a68aa695871f4438a888298db2a542994af58c4e02a411e803518da2bd2613cb8112ba2c044db8b0712721b5c55684e70f92309c56183d7051217dc2808c62984f1f242738b81136e309c44b88f3102e069425d89e6993718ec1054c658d1603a261bc9b70f26284c3698c9f0efe065c626cc4d0d99313e627879314261b4c16c877f032d2ad655a849499270a2400489d698f71e9c24a4a99853e24ec4f989fb04d6138c33289f9118627dc568820111be2ff418087111576106435c8b6914722df45148a270f0a24d41e4892706120a9c0a686b711f631640fc8a2b176e265c5c08a991736) (q (ReplayFast.packedGroup 6 0x299c3e384f3077e31e415f83d106c214fc1fd860f0d3a041c6038bfd0ffa0e143668a3b0e2224ec4fc88c313ee27cc568820111be0a7c5e18301153202643ad87ad0d1623c44fd826b187e1254575879319220bec4b98a6914ce1f1c27983bf18f20afc1e883610a7e0fec307869d020e1484369849d07aa04b402c881b01da0bcc1dc84190d72171411680650c4e301c33980350e2a2ff43fe83850d9a261c5718c9916fa2f8c314892706262fe445a83c9108229e420b838f18992fe6388893b13f2230c4fb89f315a2080446f829f17860c0454c80990eb61eb434588f113f609ac61f849515d61e4c64882fb12e629a453387c709e60efc63c82bf07a20d8429f83fb0c1e1a7408385210da612741ea812d00b2206c07682f30772106435c85c5045a01943138c070ce600d438a8bfd0ffa0e143668a4515c625b45638c9918a614545158a2716fa2e044ae82fd0c52249c18982a7116a0f244208519066a136c23287e915162b0c22e8a2117f217f45a18a8f146d313639a84650fd21d1c2fe8c2f0fda19ba5f1c9730f8e13cc1df8c79057e0f441b0853f07f6183c34e81070ffa0e143668be3193e146450f82a71026220a603c711127627e446189f713e62b4410088df053e2f0c1808a9901321d6c3d6868b11e227ec1358c3f092a2bac3c98c9105f625cc5348a670f8e13cc1df8c79057e0f441b0853f07f6183c34e81070a421b4c24e83d5025a016440d80ed05e60ee420c86b915c62b3447e851101761dfc5fe87fd0b8a08b40328c991852189c62988d10cb2265c5be8b8112ba26dc60389a1102e309c51d8c4d0dfe2f945f04c07953202643ad87ad0d1623c44fc89f713e62b44100829f17860c044fd826b187e12545758c29180e26d437f4c078e2224ec4fc88c313ee27cc568820111be0a7c5e18301153202643ad87ad0d1623c44fd826b187e1254575879319220bec4b98a6914ce1f1c27983bf18f20afc1e883610a7e0fec307869d020e1484369849d07aa04b402c881b01da0bcc1dc84190d72171411680650c4e301c01a87151602314c28a895d136e07645d38ae3159a23f428880bb0efe2ff43fe8c9911a219644cb8b7d1702205c6138b9d17c231345228b9117d2313c189841710821fa46404c4f94d2299c3668a4517d20bf418982a7108214643f48c4f15152f865168a29032e0b64398870317c2220a627c45d08d1301e5808973153202643ad87ad0d1623c4629851512ba26dc0ec8711127627e446189f713e62b4410088df053e2f0c18089fb04d630fc24a8aeb0f26324417d8a6914ce1f1c27983bf18f20afc1e883610a7e0fec307869d020e1484369849d07aa04b402c881b01da0bcc1dc84190d722b8c5fe87fd0b8a08b40328c99102a2b3447e8511017623445168a2916fa301c15084e7026e2ab461786d7102611944d482a707921adc04d8927189e30dc64acb8d192932664fd826b0f2614fc64c83fb1495326649d89f313f2230c4fb8ad10402237c14f8bc306022ff44fd826b0a7e0fec307869d020e1ff42e28a99045a019404c875b0f5a205458089730d1623c4629851512ba26dc5c381d9187e32443138acd11fa144405d88d1145a28a44cb871116fa12743bf83d5025a016440d80ed05e62b8c1dc8a151432106435c87d109e200d436682a1136204dc6138b450fb2313403d8be11931292e369860f0a421a740834be1902630e6192809a987f25cc2e688bd06c20afc29f8a0d07f62b8c3c9860f01da1a7461f881a978728e45e14c79950a31e262cc9730b9a22f41b082bf0a7e28341fd8ae30f26183c076869d0d1e041c47e87fd18012f0e49d89f9118627dc4f98ad10402237c64882fb13f609ac5348a671452289c54c80990eb61eb434588f10e220a7c5be89730f0a0c2449a82a707921adc0a6809b0a32249c0f08bc30d7210641dc8abb05e603b434788fd0a2202ec55c84950c4e2bac3e38c5909e60efc61c83850ce600d45f189d105220ce41438225176a1a6c54282bf07a20d8429f83fb0c1e1a7408387fd17c21b3261cca9901321d6c3d6868b11e227ec135893b13f2230c4fb89f315a2080446f8711053e2df45148a270f0a2f0c35c8419157212545758a670f8e13cc1df8309054e1adc0a6809b126a0f240f08abb07720bcc076868f11fa144405d8c910c4e31644b98c530a2a196453489970b8a2e044ae8b01136e07645d38c3913a2159411e80a90522139c01a8339155a0a1c36b822513522ed440b869b173a2a1415f8a131496105c47c4c39960225cc54c80990eb61eb434588f118a614544ae89b703b22e9c14f8b7d1452289c3c28309054e1adc0a6809b126a0f2449381e1127627e446189f713e62b4410088df0e222f0c35c841915760ee417980ed0d1e23f428880bb13f609ac55c84951922189c62c8aeb185211d4468865905f629a45308a2d1456265c5c08c3919421e4c15f83d106c214fc1fd860f0d3a041c29087fd0da61dfc50d803517322e444d88817184e2e746268197189e1c0c2088097143a28845d7853311f20b6c54a883f02b92e663668a670f8e13cc1df8a69148a15ac3bb812718f21adc4fc89f717312f8e3398035070a25cc61c82bf07a20d8429f83fb0c1e1a7408387fd17c61b345458be1948a0e3c2b54a1b8a2a19644cb8b8112ba301c2738aad0dae) (ReplayFast.packedGroup 6 0x4b407684e30d9a016404c8b330a8a206c3ad86f506021eb448b8adf164e1a2c2ac82bf00aa23c445e849515d6092461484f3130e0efc54f809515822cdc6134c5393f609ac4f989f715a227e45528c5315da2a144ed8c0118362baa600c49513ee27ec13589f91802230c4f98ad10402237c2768c1518a623c434587ad0eb602644fd826b09c619945fe8c9706012bb647885d30d162bd43d681110eb60264271866515752a96540829113f609ac4f98a83195a2a94332840109c6246c04c88ab0eb62bb43d688490d162bbe38d88f0983332c42908a3b1472268454282b911a21e1c60c8aef0f0e26845418a8113b62bac61487c70dfe13cc0ad83bf09ce2ab436b8a9f012a32a46308aeb18521bfc6548a3b147226840b08229157e2c2456a8b35194e2ba457589d313aa2b52630c6dd138a2afa577c49513f609ac2e683610a7e0fec307869d020e148454289f713f2300446189f315a2080446f84ed182a234451d8a3913421e4c369849d07aa04b402c8aef1036325c1804aef81da2bba60cc7930da612741ea812d00b230644f98ae5195a03b46308cab132627ec13589f715062a045998b27195e3004659849515d62b043e389e1184a13ca659c96512d22c62655c6cd0ffa2ba44bd8cae98330afc60c849515062a045758c2915821f1c37f84f3138e309260cc9fb04d630646554cb193f609ac574810713a61a74560860f15d6318a612cc25077d32be5418a81195e12545758c290f8e1bfc27983bf184a271c5604caf93e627dc568820113f2230c46f84ed13f609ac5428c15192d32ae4f989f715a208044fc89fb04d6300446188df09da2a143c98cab13f609ac4f98aee995b2b943c98cab986603b2577cae5057e22f4478868b0f5a1d6c04c84e3179a19943668bfd15de0c02652c68b0f592af64c981e4994f23440978ca703ca0c046528abc99531f1455f4ca7965e2cac18086cd194b1ff45fe4a9f953e0ce41484c9783a60a7c3284ca388162afa577cb33164e015450dc385143530965758c290dfe12e455f87c5149b29341484c1592fa29dc15f8c198cca22f427188f101321a2c60c4c01950a25bc4bd8ab70f260afc40288bd0bd223c4276868b14361eb4076875b0d1e02646004aed95da18ec3e34aa593a627545524b4397162d0a53bc971143603b434788fd0a2202ec42980d10f252bd601e845302822adc1a588c298c70fec24a853f0b9a0d8249bc0d707da1e7c3f2893715352b5656a8b4d95822ef254ec9ab0f0e04bc584840b03ca08a41f84ae993f62984648826b05f6041c34e860f07f614fc1b085cd07a2125415f8a8915d1278e33b8362979b27ec61b826b1733138c0fc4c3d987a151250dc2f30d460922600c4e311fa19946004ca1938e0c9c06c4bbf948a2e443bb4ae795ce2efc1484ae1948a2e4408a884a941f28445078a0d05e62aac571880504922adc3518ae11185292e02d8b150e9530ce0688c32986f308c3c94c4f987618aa563c41f06292f260768aab100a27cc4fb89f9156e2f244c08ac697d301442d4820c97cb2e045148a270ae22f865e9878496871cdc5644bf987b62d4442b4c4d97222ccc3d08b290a192ed65a4878517a62b4a5f8c31317e22b4a5f1cb85129e0a325f9c6d717e5301e3fe86cc984f2ecc60489c70dfd30fe11285b0993329142b581270eed31ae5c88a450eee0cdc24b4c59860e1e0a560ca7915022a0c1d78ac105212ae633b82b4993b28ec0ab8c9e981f303c5ac4c7995e2249a543cc1b13a22b52544ca890f8e2a1c2798c79077d2f0e54c80990eb61eb434588f10e220a7c4b9893b13e627dc4fc89fb14ce29a46488ad1118609ac17d820111be2f0c64e83850f8e2ae453387c713f227dc4f98ad10402324417d8a6912e62d945b486cd060231645fe84950ffa2bac08384f30d3a0efc3078c7907f60afc635853e95731ae420c83b915762ae4179849501da2bac2798793077e31e415f83d106c214fc1fd860f0d3a041c29087fd0da61b3424e8c98993b2f0c4b98a9901321d6c3d6868b11e2314c468893b13f2230c4fb89f315a2080446f8c9105f627ec1358a6914ce265c388829f136e32745e18b1b12e62a6404c875b0f5a1a2c4788c5311a227e44fb89f315a2080464882fb13f609ac5348a67132e0a7c4db8b6516be2da41808acd17fa30fc47e84950a222bac05d87c70f2613cc1df8c79057e0f441b0853f07f6183c34e81070a421ff436986cd0efe26c428681970666309a64ec6b908320ee455d8ab905e612540768aeb0d1e1f1c47e879309e614441df80bb18f20afc1e883610a7e0fec307869d020e14843fe86d3093a1dfc1ea812d00b2206c1808b6316ba1b3464e819699332d8c628c3d518a20c025e1c93b13f2230c4fb89f315a2080446f8c9105f627ec1358a6914ce2a6404c875b0f5a1a2c4788711053e17145be897317860c045fe8c3f092a189c57587c709e60efc3c98c79057e0f441b0853f19320fec307869d045a041c03285210ffa1b4c24e83d5025a016440d80ed05e62b8c1dc84190d72301c1c289870ce61b3401a8a450e2a2f8c4e889d905220ce41438225176a1a6c20b8745071e05d43148927062622d41e4884118992f8e4fc89f713e62b44100829f17860c0454c80990eb61eb434588f113f609ac61f849515d6324417d897314d2))) (q (ReplayFast.packedGroup 6 0x8cc14d4d3b8d720ee420c4aab9186174c1a5814093df230c2e98aab13dd34e637c87f5151534de37c886716b134d637c84db146d34ce37c8245142534c637c87349a5f1be41f14d2d8df21782695c72f181134a63198c0893af03244eb4b1985722c62693c441133d349638b8cb49a47140465a4d218a2a32d268fc46112fd32e61fc8cb89a3b0aec5454d1b888a2a2a68cc37d16b1345e3de8a369a2b239c6774d13808e33ba688c1731425343e2b48a129a1b211c5094d0b8eca22aa684c1a91091341e3ad80989a0b03b41794d0387720442566c8fd15992b162298ac4981f2014562c38315892e865d08c0f02652b0e5c28ac2955b2cec5564c8197523202617cb85185d2ede5d08bb69a032e840024cff9752015a67ecba905b533ee5c0885099f32e042b84cf797021df267ac9a30fbd33ce5d5827e99e32e941074cef93021cea676cb87091133ae5d8846e99d32e842234ce797621b02672cba10e59338e5d0813299c32e8415e4cdf975217f266ecba90e8d336e5c2839499b32e1403d4cd7975211a266acba911f1334e5cb835c99a32e142d24ccf976224025c6cb8d027d33365d880c299972e1c48c4cc99752243a663cb85051933165d484ca99872c743b14cc19752184a65fcba90049270e4e18778997b2e0440b4b9b97361aa265dcb8102f532e64ed8906982b2ccc60a4cb7949e2e9c4014bfd948a2ff2571cb9115c52b865218ae0996b26dc0ec4abd97162af264fcb65193d32665c88c9895932e2c5644ab397222aca620cba118812fe65d88bf895cb2e145724b4794062d1a604cb351811292e5d88a4a984b2e843c58b1709492f9e5228be6968729045a14c9d96ca327254fca9f06c927865228b6517f932ce5cd889d0ff606dc2ad4caf826e20543d64cab8d623182653c41f0a8d31864e4884d0d220e22654cb850ae2004418a8307083e1194287888314421d1a556cba1109a0fdc4994c159722015410f850c95d72e343814c19971a1042619cc330cca138c60c4c9199220bec2e683d1092a0afc5448aea926f0c1c34f4c4d8f62269c6264c1f889a1eb4326868a927b2e6c07849ef8b1a09c41f689ef127a24e460f49ef93de24da611cc230f25306e17d83d098671e4c6198a10980317d4576c07d128713145e3c481186f16ec54dca9b06f630da54dc34513f609aa562cac5153529de6518a7709d9328e6518bc7128624e450d4ca392822a7c4614a1b91ee2b4260cc9fb04d52a7e54f8c19018a20441864c1998321e243ab80c498330004415830c953f2a7c60c80010a9e0c3260cc78905d2031254fc0c502a20c3256fcbab054a1c543774a839762094a613cbab11012ff65c8856a97c32e2c5a48b8117c21df255dc9f313ee2b4410089f91186237c5148abb17fa10641808ac90d71283e4ea89d315a92b665d9868098972e1410b4ae3966603ac4d381de979303b417983b902222f2412489f713e62b4410089f912de230c46f82f315c60ee42788c4a942303b417983b9022228444f98a0f15b12bd63e988ad0ca1318e1af83f09573269c599875306be1b740ef8ab9070d2ba64fd826b15d2041c4e989d50d3a318c56a8aea98c7318c3074c2181a230825e6c9fb04d627dc4f98ad113f2138c5e686650d9a2aec521811115ea174a503cb9f0f1e281a614ca4f14aa1c2a572c689169e220a658cb87007d2aae46f8526957f056c4e4820698a728e451e8c53157e32c45554ab78fa21cc41ca4aab947a27e44fb89f315a22bd42e9820114721e4c5fe80d10602214c05d851111fa1a3c0768aab100a2adc46188df09da29dc64b4cb1947a27e44fb89f315a22afc57a85d31962148451c8a850f261b4c24e83d5025a016457289fb04d6199427180990eb61eb434588f1147632c43fe86cd117a12545758c290dfe309c0d589fb04d6199427180990eb61eb434588f1117a12545758c290dfe309c4e38c9105f60f441b0853f0de2268451c8a3b11a228f44fc89f713e62b445d48abf15ea174c5418cb10a4227ec135866509c602643ad87ad0d1623c43c986d3093a0f5409680590a8a1bd448b87fd0d9a2ccc54283b915be156417982bf01da2a7c40d8301164e01541c28248950732c429087930da612741ea812d00b21ff43668b330c661e1c5418201145a28a460c8bb114362bac61486ff16662c9c02a807f194612e250dc301159a206c47e80ed0a222aac05d88050efe2adc46188df09da106450d836700aa2e3c58a8b1b16522c7c60486b9032e2e9c15280f50822026c153836903022fe45d584b9173a021c02b87cd03e92b9615f897b12fa2b94076881b192e0c02613caeb13b62b5255fccb10a4227ec1358a3b150a044455d866509c602643ad87ad0d1623c43c986d3093a0f5409680590a8a1bd456f82bf153e04441dc82f301da2344658852113f609ac51d8a391342276c3c98abb0da619943fe849d09c61b341ea8099166604b43ad80590f5a151440d868b0dea0c044788917164e22f42ac8055092a2bac124898715aa1a2c47888bd092a2bac61486ff0c66271c6048b3d157d2a7e65889db117a2aec24a87fd15d61b3461486ff03562b52541ca830f8e32c429089fb04d627cc4fb8ad113f228ec51c8a3d13422a145408bb304f2314c46886331832174c3c98af50da6044424e83b915760f5417986650ffa) (q (ReplayFast.packedGroup 6 0x383653b8c3313f22f2c70688d1056a10e455489e317f630c46828dd31c0630045148a671bca316c63e8ab1194a383c4b7896d12b236347048b9d1c2237940ad8b889c232f5c7088a9b17f630c45e5896d1b1a25bc57989f31c06341453b8b0516162c0457d8b03181e34ec64b8df516fa25444a7891d14722da455d8d0b15ee2b5c61087430e623362708cd41174e325c6fa8e07123a34ec6378e0b1afe180c5c44e0f97f630c46828bfe9c1b38345e58bfb186234147018dab16362c7c5938b29184237d469d8e0f145a28a45c7873115d608bc56b8a2914722df46ce4e0f9b1a25b45ff4e0d9b52380c5fd8c309c171f4438a8a3916d223746ce8c1715ae10ec3a18cd514422b0a704ca9917dd381e31e87110ca1381615288f501ea09e46f78c391026060455b8b571505380e682838517fd38061f783851bff362c5ff4dfd9912339a6fdcd03122e362c4b68c229bf324ec49f88f71b2930065778c01194a341c6194df78f8a36fa604c565181137d65fd8acc9be72d046df4c918b9a32445078c7c9be3021467d4def945a28a407a8c189bdb0c9c6944aa788ee2a9a6f5cd83186937a66348d7f1bce283c5584de794c237565518d80994727cc6518dd5127624fc6ca4d7f9afe29846c14ac194d2299c5608c5b003a29326f2cd0914c2299c64d4c6993e62bbc6008ca5195a341c5024aa594d2298453388d1154a30046848c6918e2326a634c8d108ee358c5dc8c3f003a2cdc6954ca994c2299c6848ca91935342e58f8cf5066604a46a28b8c995332a44ea89d31a1631c453d8a8118d1373e4df89b91b9e36126f1c97b1ba63752502c9fb183927d64fa8bc0940725cc6ed897b12f2362c5ff8dd493ff376c4bc8973130618c45f68ad700221d0c67c89ff0b52362c6998acb140628146254de193aa274c6efcc3f190627d653c8bbc9bab27e46ea49ef9ba630c45fd8ae9180d37766ed897b12f225cc6ee89ef1412073c6eb49ef846e362c5ff89f09bbb376c4bc89731bba376c48b897b12e6282408a8d8f13dd27c64f789f10ba617a40a049f193e227d45684ddd9b162b2a6edc6f5187a376657485211909375e4bd897315d22f142908aab190a308c61e86f5122d37566028bc49ba725cc6828bfe9ba32d8c6ce4dcf828e26744044dcd96c628e4111821b1b3a2f3c5df4b4992fa25ec3284ca993aa274c23b8ba297532ea43e88ca898af2e5c5a48c56958b014c21b87e51186174c11987090c6a2b125ddcb8b16922eea5f2ca4117162f925daca4117162ed2607c053086e1f94461834b181d372e02984370fca174c01e8ac4956f2e145af8ab699eb2ccc5c883330a192fbe4ac896f17dd270e58485131252270a62ac9d90256226462a4a6d94da107c1568cf4932b265405a817f119137264ca888710aa23226e3c9950b6a0f5c4644dc5932a147435e88c89987276437c840518a929ce53986f90c3a330a6e1ca6d0df210c467a4dc1961206544e14dbf961206144e14dbd93b203ec62a4dbb93b2023c62a4db993b216cc62a4db794e606e46614bf794822e2c5b58a0116922e042f3843f0f522fdc12a4a75940a2e0c1494c8994ea3222524ca75175e05725cacb9514921a626dacbad085d2b764c98b8b15b936ce5c987949b6326e45d387669b5f2e3c0414dad96662e443294dab96662e4402a4da996662e441b34da796662e440ef4da596662e442864da3940a2e0c2064da19722291424b4d9f972229144254a6f975a29ba6cecb4917161e12609cb8b1825366e5a48b8b10b136665c58b49094125ae5278ba70cdd2e7e5cf896b119d27f64b1841f09a227f25a3cb05060e07dc5a34d97960a12b409c8b469b2b014c21b87e50bd2303a6c9cb050df2198c5a34d9192c61be419a89fc948f2c1428f8b4696e72e4c5238b7296e32e4c5238b7096eb2e4c5238b7498431e4c6108196959b0c0456680bb0a21363e12486b90ab21062565c2490d721a8c5654c23849215640884bdd97ba0a4260dc343006a1b843ba4acf86860afc5678c1a985b30b41a14c35986a0d0a576c2bf089a2bb445e804e98cb0afc1f98c1a95632ac415f4c0198020ac415f49439286086409b4bc783ea31945e34b9984d61b345cc8c22988f09ac62381069b1b15b407686189b1700ac2b64c6998d20eba61fcc3f01293626326844c9b0f19840328a9b12160eca6c2c6611216026261bcc3705da1982637c06518de2a6a64dc7c719360712550c7c70dfe2a842794c5d98ba1f1a6c1c80d03892a8e55181c49b0300d41f986269aff00d43d38774938319dc46089c0933f19dc28d899e9afb19dc1bc4d7b8cee0e1a6bcc6770e4935de28981e8951704ac3958a8a98ff04ac63f4a378256100c51b4d75883e03e451b4d73883e03726b8c41f0a7535be20f832a9adb107c0194d6b883e0b3a6b4c41f07792d66183806916b1359e183822a9acb02d4098899e996b02d41548cb49ac702d44624d61816a175a6afc8870fee267a604c887089230226aec88708bd356e44382049ab3221c2ea4d57895a07f45ac4a13895a124c5094d55895a20b26a9c4ad11d135461928519151533be19282cd19dd353e19281a69a9b0c940634d4b864a0ec26a4c5b50e3e27024bfc5b5042a25fa6a3c5b50d7d35162da84509a8714740f88c089a8314743ed8cb49a7f14742f74d3d8d72) (ReplayFast.packedGroup 6 0x28b45148c9495ef0fac6dd4cf799ba0a7466f4ec19bf230744f88ec117f630c46828c1b19ee307475981cf0b52280451e82b719f62f6421d801115e218ac61d892d17f62bdc6198eb514ee28ac5148a6714d239ac4f9896f13f20f042118c0e9cd731bc163871515ca39ac5108a1f19aa14cc1f58ebe99ef073c7598a010b5228f460e8c3317ae29645158a2914c2289c5168e8b19ee28f42d48a01039e28a47458df51d6a30046f28a6914ce2ac45938c41147a16a450081cf14523a2c6fa8b27134a25bc75a8c0114ee3af41018d491a293106637843f058e33ec315801118722bc47308c4111a204a415a84390e4211dc5548d7718b635fc6388c051582351475a8b830e620b046108aed10662e345578b0d106a324c4e080a91396350a560cae5174a2a6c2e58c3f167633ac14789c09883073c2d48a01147a10fc67d862b187239840088c5915e20b1c5148e8b1bea2c9c4d28a6914ce3ad46008d151b4e080c5d98d7f18b631042e58ac098832aa42ec812f134a3ad45728b830e620b046108aed10662abc55e8baf0d4e2eac5fc8a4c99ef2e645228b65193a055c752800d0c52249c17e8601087e2b1c6b58d711ae635d46978bd518b233cc67b853310e219d45388a6f152e2a4c54a8cef058206b43ac8c4918822fe45394ec19d723ac46184c1b9a76328a539ca731a6d2b065338c5b14d22f745268ac102c62ef268aca3d0b5228040e78a291d1637d459389a514c228ac6d28cf5171e3984610822f126e1cc45638d6b1ae6345467d853302d62a5c5374ebd94c2299c52c8d7f18b62aa40978c1b1d793afe5498d389a9304a415a8d791a923af656e83c10ca139865168a29171e0ccc610873116be2baa735c5a9140228f415b8cfb17b210ec7358e6119ad3aee6c78ca29d7334145ff8ca29d172da47454eb78c6e369a6a4c5b71a9137e660e8af293e327e44fb89f112de2aac4f98ad093e3307453b89f117fe34147588c3093e337e44f84eb59806378a759c5cd06c2311461b8d85194a30cc5588de3186230745fd4eb1983a2fea757cddb122e25cc6c74cb780762d5c5a28cb71b753ab637e8eab939a36fa754c84d139e0f0c1c44ea785423482752ca430b5232745e88cfa98f30b1c5b28c9d18f230ba751c8af12c227245818e811a4621cc74c80d89d4327346f94e9f9cba37aa5f8ca4313c20b1c5f84e9d820a37aa5adccaf1a0d39d65ad8e749d373a0c55e4e9988fa0c9c6494e9788fa0d7c06c4e958b3620a46644e9387d636f2748ca1f15853a3e3058bc0961f2c445878d269d1b2c9c6d54e8b8e6e2f82744c0d9133a32f25cdc7010c922e6a65ac961134e36ac6d48b15162603ac65a8d23192634ae4e78d2a9d0f35646924c099812349273ecd5f162239f26adcba313662ccc6ac8d5b1cfa36a406c8b110f82357a742cb291b493a0e2058dea9d031ac45818d4097a72f4c6ce4e7f8e6e2ed25d1c47703561d4c5d14e19939e386273ec477136636ac60a81ab174539ee3248e5d1bd539665f98b330cb2234465e88270df6396273ccbdd05ca13044fa4e77935a2c9c60a4c1b954616dc60d4e7584362efa716cbdd0b3a14d47164e73967e37b2738cafb1a4139be5bb8cc29cdb33bc17e4e679cce2f72731cb371cc539ae51e85a9082e33ec66e8e6997b210ea733c279042238b2724c9611c9139966138d9894cb1f145324e638c1634a25dbc84d176d39861f58d1c9cbf31143f6823b182139764e2810507e1396e51d8bfc9c7f38fc6684e599b4a2c446934e5796c62ff272ac0a9138e34a2729ca791781393e72885491c9d394623e83271c41393e6648cc10b0e171c7104e4d934e2ca46d54e4b98d6332a724cb030d623482723cafb133532864d58ca092cf259c6074e45822a280a721c7531c8306ac7104e3f96ae333271eca0f15122ac271dcd071562329271cc64901b138de53f8a85154d38d64d380eb1b5138a62b28e2893330f0c59f8d289c532bec4b08d209323234471189911b162ffc7148da91b5a26645898d209c6736ac4d68c8518a127b64688a8514fe388c4f64e31950a29fc717cbdd1c5b38b45e04c83990630fc716c9d1177938ae48b8d8f1a7625b46c5499b92c222bc69049ed9c5236a46d68999134e2c4c69088af17ad38a671188d11c52388c42d88d112c222bc6908cbf162e2c4c4f68dab177a266c70c8bb89c532f5c4d380eb1b562ef458a8b131772389e0548d21133a34a2712c9a70f6236a24c8ce2310b6234465f858713222ef46d48dad1772266c58a8d289c4713041728e21977a2ee270fc64907e138762e28e1b89ea303a602c47709820b945d14a1b9986127c6664a09955624ec49f89411b95326e5518c1a94cb2a8c6164a5f9352042465e4d099a12297c5328c9a9417378c6188c0b15d21482565cddb122e25ec4bc89731596362c5058a091436363c6024e198b8e13046944e1796d6366270ac5a919ed384e2338da099b329745514b018666369a708ca93152e33f2707ca0d1aa12bde5668b690e6e28a45da4b9f96de2fcc50082b714e228f42d48cfb146f28dc0cc4d479a0a328c69d886f17fd2d363a981ab169931be6378ca50b9a2ac41b08c33188a3042678cc8f1a0233c41ec82d11a8e2e7a678cc8f1a020f646784a9b95ee2a6a706cc1d173238346514dd385b22baa4f1cc7118b9))))) (q (q (q (ReplayFast.packedGroup 6 0x321c60889ab0c923a7a53acb8715d229a45338a29145633d47058a75180d2e6e5ce846d17122e6c6434ebf87d639ba705ca3911ba2bb438a86310612305c56b8c3b08761d0c5018ae51c16288450f8a1d07d633dc75f853294eb11546bf4cf59476386c5f68927193a280a762c83315792b2e2e68361173a180421f8c8718de19241d68ada97772d145c281d7177524e67608d07194a2bbc7598bd7160e29a45748ca31bca148463889391596283453f8a8514222a9c6188c8511a230f437a8e2b155e31447628ae90a422f5c49c8acb190a28445068c3d0dea328c7158aaf18a228e453f8d07194a2bbc6f28a6918e22a1455388d118622df45168a2913e62c1c6ce830919ea28a4574852117ae24e45658c851422283461e86f5194638ac5578c5114722df46ce8bed124e00441848bdf182e18c46fd8a7f1a0e32945778de514d238f46388a85154e1e1c0f68659186238c44c18a5514a2293c5168a27145627cc2e68361148a29d45918e4b14022b0468b8c6f13462e244d58aab135632945778de514d231c45538787173a0adc3008d7f1d92321a555ccbb010a0fd46438da10c922ecc5554e4b948a249c3db843b17d627cc4fb8ad1145a27e45138a591a0e2f5c6228a091c96188431e823b07ea1b8c6088cc71cbe31cc64082690852364c6db4cc797ae27cc4fb8ad113f228244d48ca515de37946bf8ccb17fa2ecc7448c73127a09a46438caf0e02224457f80e1197a331c4a9896699eb301c59489a7189a362c5ff886f19ea3a146058b8f1a953b267288e389b6f36dc69b4e8993522e742368b89190e1c043248e88955f328c5578d8b17fe25bc4b88af4955f25d44bb8af494eb302c6068d4b9a9630e453a4acb96fa341c6528aef1bca29a46388ae90a422c1c2e68361188a2ac44bd897d1bc632a45658b4915ce321457a8e071862234408c8c511bae304451c8aaf180e2ca44d38ec716ba2dac6058de10666369c0718b889d8f10fc5008a2917a62ed450b8a029d8b2d745b18c0b180e0ccc4d38ec49583179c5604ec5989a3a144ebcd8b10de2ffa552ca2714562dbc5388d349a9329a45738de5084235fc3738b889557268c5c486dd02a60362557ca0115d214846428de30fa631445148c451c8a351408c8c1098db28b45148a2b187630e46e98c19143a31b249ccd07194a2bbc6f28a691c7a31c4574852113e627dc5688ca313f22c1c5eb85cd06c2311449c8aaf141a29fc5428a111c622a9c64288d10f0e30f437a8e2b15fa37ec5be80a7128a1c444568c11155631445608c071652269c6268d8b17fe21bc6908c151c9a2ef44ef8bb89583280451e843f194a2bbc6f28a27145228ac5228b631ba22b045e9863117da05bc04283f51a6a249c6bf8c87134635246d04aaf9a0e32945778de514d231c45748521194628a458385cd06c231145588de319523abc5738c85186223445be80a70e2222b46088dd718a210fc5008aaf180e2ca44d38aa5134e28f44688de318622e1c7358c0b16ba2f4c50b8a02954b2ed45ae8b6b181637846bbc3331aed276e1418a82955f29a46838ca515de32a43c38ae71bca289c5338a29145639145018b63148a280451c85a902ae2f9c557800d19f62b5c6b58d75173a366429989a317122eac5d689ab07e1375e4fc8dd69d6f0ccc75b8cf49cdb1c3c7368c6a960f3ad45588c031421303e4d58b889c971edc4938e4a9a932e245d98649135627c62d680d89c97392c5df4b8d8c0229ba760cec1186627e47598bd7171a25cc4b789711802307475e8bfb15e627cc5158a2914ce289c5348de516fa2bd47038acd13e228e42d48a011a922e6443789a7181e269c4378a0117f625bc4b88af5159a28e45be8973180237945348a2714ce28a451589b7160e25740538c6f087e2fdc5e98cbb16962d7449680111a6a30845f689a314e239ac6098d3911a20ad46b18bab13b62a945548d7b133e275c5c4828b13be1b72607cc0f023231bc21f8bf717a632ec5a58b5d0c5624b40088d35184230ec5f689a314e239ac6098d3911a20ad46b18bab13b601445528aa91af6275c2998b8913be2eb436e4ec396de350e5388d7497a7280421f85e717a632ea4e0c927177d2c365148ad716fa37425c1cb6317052abe51d8a450c5624b40cc8ac7187634d45ed853314e2367c5498d1a9a9304546a44a8788ee2a1a5c6cc1d12a12e0e5c18dd09ba728b45148dd295db36745c1c2991b31351621f8ac196c6179c5da4a7598322bac04b8a749aef2e2468ac0e31b4d35265b18be09d833b046a48c1d1d79352660e89509d7b25b45fd8ca3186236345e54d4194020adc2af8ad29617280411b8e0d158e2d940068bbe9a172ee400e8c3e9b97108c1e08c0e95572aac49d893f1b95383621f8ad2983725c44b78e1c92a3300c75c4ec19bf23074760895117f630c46828c1b12de307453b89f91c1a327451d800d15ae2df454c88f7181e074c55d49519d723ac46184e1b91ba37424a7cb4503ae3342706cc1d17f625644b78bd713523ad46008a7713f23acc5cc8e0d070a253c60e896f14ee27e44f98bc31c35253e6378b7d153223dc60781d3129e25445668b69147228a455d8309187231046108e6b1a16234421c8b0b180a35043f68ba71c15310616c8c94980b37945348a671552316c6bf8c0518e139ae58f8cf4992b) (q (ReplayFast.packedGroup 6 0x356c5068ab1194a341c60e8a7712a2381c6404d5b99fe30f437a897f994638ac388863d18cd2afe4ad8abe9cfb37945548b889ab3356459989c91cf926064a8895b14ee26046008de514d219642fb864f155225fc6388385171227240ad8d5a97771cc41848ad718721d0c64a8a1919b53a465b28aed11ba2fb456b89270e863a4464f495192de254267acc011bca056c5c44c679946319c6c58bff12de33c64b8865098cf25d44bb865099ff2ba42908c849c6f30046f28a6918e238dc5588ca51a0e307475ecebd12a139ce4a38d7e97eb2fd467e4c819a76300c6824e1b96ca386c46e8ad70e8630ba5b9cb1f1d6d36967438da497532e0405f8715175130964d38e6a94e70bac5394a0799062cac6d58c15140d26f64dc89bd174a1f646128cae9c7327244d58e3898e713f474ccb7919c138ce5c58b271c6535863f58d611d3214ac06c4e5d9392152406c4beb8a9212e24a3c7ed0e2a20ec66a4c8d8e2a33524f3cd07195e31144f38c109abb28e46ce4ce982520ad46e3899e99c7338c6748539189124e6079840f19792d360d58b4d1771281e00e8e209a9b24b45ea862b1a9a33a45038ce29933290408a8b6319313b0630f8c5a9d673acc7608d07194a2bbc49c89f313ee27e45348ae91bca2b442908d5d141a293c52a8a7f150a260c5088e31190a30f437a8dfb191a2ba42908d07194a35746428c3d0dea29fc5778de514d238f45428e31130629545298a51149e28345148a59160e2f5c2e68361128e28e45be8ac90c62305c6968beb17aa10ec4588e5d18e62dcc51c8a2916fa2b243188beb18e62e4c60b88b108762f5c6528aef1bca09a46578b89172e26a46f28a6918e22a9c12b88d119462ba45c28c8113522a9c3c38659194629d43018a5f133a3a5c5de8bb90e2639ca640cd7f0e2a320466a8cff180e2e1c5d98c671b5636a47128bb1162a2c4c0758d8b19e22ef45ff823d17712dce6378b7317122d146f28a6918e229845148a591d3a33d46bf8bbb03ae33fc6708b7918cd251e5eb89a915d214846838ca51aba321453f8aef1bca29a471e8c71150a2a9c0978a111862298452c8b070b9a0d84628894716da2d7c6418d011815251e5eb8d0714fe2a145348ca515de38c462285631822251c6f28a111862260c5288a4f171226a46f28a6918e22a9c0978ae90a42298452c8e831d8a33d46bf8e4b1d0626a4468812f164e2af40488d831b4a30d403f89c51539392e6038a3b181932365048b8914022ba42908ca5190a30c45778de514d238f46388a61145229645838bd70b9a0d846468bd7135632945778de514d231c455388d1025e30c4574852114c22964725843f058e280451e8ca515de37945348c71154e1e1c5748a2917ae2da45a18ac117a62ed43188c07010a2e1c5f58c8709de268c72189ab154e1e1c4688e511b5205844f84e438abe35fa725cc511d063b147258c07164e2af40488e431b4d32366378e9d191a35fc2af8bc3194a2bbc71e8bd71bca29a46388c6f14b2298474e8c8d1afe157c4d58a3d154e04bc57485211d8a302c5af8acb16fa350449680111a5a2fac5788c73129e2dca5e1c2b712ab31445b48e7e991b26ac55387871ca211cc6464acb994a2bbc6f28a691c7a31c45538787056e2b2c7288d7e94bf26a46518a5f197a362c4a68bff1786255272ecae90a4232946428c3d0dea2bbc6f28e3d0b9a0d8472e8ca515de37945348c71154e1e1c32c8ca30fda35fc5c48a751ca23a2272ecc6f17122e744d48ca515de37945348c71154e1e1c5308a591d3a33d46bf8749190e192472e8d831869387e70f8c869a0337ac7624a758db619cc6ff49559352328c65e8a5f12aa362c328896f17fd37ae1478dea981b303453a4cf593522a9c3c386031ca2323625c8adb138e27141af8c8c9d8b2c847624947994a2bbc6f28a6918e22a9c3c38a6114b22e743f6846d1afe2e246438e831ca2192456d4a758e2a31ac5fa8c809abb341c6528e3d15de37945348a61145229645c28b0717ae17341b08c45156232a457387871aba378c5748521190a25f44bd8a7516d2325c6284a7597ae26a45348d07194a2bbc65486c311a22ba42908c8515ce378c4df89bb1bca28a41b08c4514ea2f5c4d48a691a0e32945778ca904ae1b0c4688de318622ba42908c8515ce26fc4dc89bd137637946388a67145228ac1b08c45128e2ba42908c851bc628a4622829f0b8a314467a8c10928f301c5be8949128e0a7c2e28c51182228e45648309182e2b5c61c80070e862e6c68089a9195223446f18c3115d214845c38e6b181631045014d019c1630bc6bf8caf08aa34046128e6b162a2c7459d8ba51046302c6d58de11b122ecc4ed4a7596922df40e984f518a2304451c8ac919ea2e6c53a8309180e30e47358a0b1882280a6aecdd7147a3a7c56c8d5d16d22d0c39b89fe9abb2ba42908d07194a32146f18aef18a235745748521190a375c5be8ad91bc631444d28a69195204bc6188ae71bca298452c8ddd164e3a945af8e9b18153a964d28a01147a29a4654812f1bc630c45738ae90a4237945308a591c1a18ac61c8a0318823a6c6054ddd94022e146038ddd1d4a280a6aecc110782108c5a44ad9839e280a74dc8331d362e22658ccb115b2357420d4e4b858e28f46068b0a9d3f341c6528aef188a2e74300843f1712) (ReplayFast.packedGroup 6 0x2ca46f28a6917be342c4d38ca319022ca456a4d0b9afe050c6d58e790dce2e22743cca319022ca45148be7148230046f28a6915522fec6388c311d72351c7438a41194628a45008a8d125a00445528bed1a162dac5764e8797e616a47438421017e2f7c67c8b5d16d600446108c3f1a162fb4199812913b2304c6498bab1712272455c4e8795f625845438d7f180a22bc7438e4c9d7b31bc08c80a70ca12f7e21080bf17c92abe67f8c3d0dea328c7158cff187a1bd45578119014e319a557caaf1c7633fc61e86f5180237946518ae914d22f7c58d8b631d7a30746038d07194a2ac453f8a851c6231c471b88d11712275c7204bdf98de2b445578e3b14822df467f8c3d0dea30046f28ca315d229a45148eb30b9a0d84576830917be30cc60e8d07194a38f45588a4f14a2294c52a8a7f150a38c46388e370f0e313442d88d114d237946388a4114522bb45f680110c622f5461e86f515d228047068b8713822e1c5348de518e2328c0b78d7f1712394462185491c9e302466049c1980e2ca47208b88989b2fcc6268c07138235fc49e8b8898672b445578e3b148228a4576863113f227dc5838ca51a0e30cc6994c099b1622bc5ff4aaf99fe30f437a8aae987f269c7358c20989f313c1064d0b990211dc5dc8d0b187e2fec4e78b3718623ae46a3896115f615946044e1d856a35ec25c4e0f822a29145008a0d1a72383c496862918562efc4038a2319f52f3e5b18a611452296455286310c521a1c6cc8bfd0a6a309a5f3ca4116c62e0c5e78be6951b10fc5008e0d142e32ea74ecbf30f0e2e244e486911d3a26ac63184b9177a360c5dc8c3513ba05dc6df49c1945229045c18bed124e2d8c2f3816f017e31ac1fa8be4927b26ac2a48e511cba38e45d68c8706d6021449e4e41936630547208daa989b2ca446889a7189a362c5ff886f1c5230547104c43974a038462149d78f42275a73dcb9d03ce2f1c73d8b889a8b2d8c52085e71a8a2e0c5f08bf317da0fd44e04a938b5228f45f98a01148a055c570820d100e30ec6154ad591a22fec6188eb91a8e38a460a8ad495c316a40ab8115148629145068cfb0c5624b40cc8c3b1a6a2f6c2998ae115262a3469c4a9d99462a745e54e3b99fe31446fa8a111c7630726ebcc1d1d792b465748521194629a44fc8a67145228ac4f98eb30b9a0d846228b7d15a2260c4dd897312f625f44dc8a0f1bb6378c6568ae7140a31a448b8d071bca32a4652885b190a375c64b8e0718a23abc5b48a03184638746088de913de382c6f18ae90a4232144bd897d192e314451c8ca316fa260c4dd89b913e632b45028d07194a29a46348ca910b6378c5748521190a25ec4be8c9718a2381c7578a03188a27e46ed891712e6308c70e8c111bd227bc36183dd11a237946188ae7141e26fc55f8a2915922b5c3a18c17087626c45b48de515d214845cd8cbf1afe1f4438a8ac314421cc466e8c0b17662c0255fcabf1711382e5f98cbf1afe1f443f68e0a95a32df44fb89f315a227e47598d011412356c5c28ac1141a2ac46528d07183a29dc4a88c971c3a37d473e89f9158228345588ca51a0e307453b8d0113e627dc5688a0912a238746378c971bea356c7598b7d15322a6c5148a3f17062fb44938c9c95372e6451c8df516d225445c28abb11a226a46518bfb18623ae47018e491cd6250c54d8c21168a2eea54cc9a913f228345588ca51a0e307453b8d0113e6254470e8c6f192e37d46ad8eb3180237945148aa9150e2fec6188eb9153219444a68939141a2ac46528d07183a3acc4ad8c01145223cc4c08b9909e228fc70d8e91128635fc3398e809273392c6bf893917322fbc0ad8b889cfb28e455d8bed15ae249c3a18c9d173239f47048bfb1861382632c8a7712a2325c6fa8b6918de28345588ca51a0e30045be8ca31d72380c7248e0912862074617898f0fa235fa73ec9b114ee28345588ca51a0e256c6008de5194629a45fd8c7118623ae47018e7d155217dc3278dc71ab22e2273ece0902b639f2580cb1f160132fe40e8455197e1b9c5c44de9945213c451f8b8312722fb456b8de9124e1d0c40e8c9f13c2287c5d98ae5174a33124c7ca6715422fec0ad8c311d722a645f74939947e3a42725c95b103a19cc65e4ac193ee27cc56889f91a0228246ad8eb312b633fc61e86f5180237945be8ca315d229a45138a29145617341b08ac11a0e32945838ab1149e294c53f8a85142238c46388e370cb223446fc8c5116d2392c6378939194a2ac45348c011bca38c453f895b16fa328c5748a29131e32945588e4b18de29a471e8e3114a2293c6008de512b6328c5748e0112b630046518a29147e2e0c67a8c1714be10ec53a8e729c03301c7008a5f02b62e224c7ca39159218c46c8898f144e28ac52c8a451b8634d24c7cc071c02297c0ad8b8892732fcc51c8ac90c62305c5ea800713ce24e45148ac9182e10ec42d865914d230046f28e3d18e22ac47188a8514fe2944527895b194633d44a38d7f14ea109c7248bff1b16263c5c44939980e26c47008a071c92172c3d48bff1b1624e4643846d18ae17ac4708d3517122d540ad8ccd197a2ecc4c68da89583307475e4a9d9b1a25b475c498f936a394465e898f197d392e2e284f518cd37e614f81d318cd34066808a0d1c7637e2680ccff187a1bd46fd4d5b9946))) (q (ReplayFast.packedGroup 6 0x23d464a4b9f964e23445718bbd17b928de5388b6f140228dc5464b0b948628045068a6914ce0b1c5858a8d0e8a24b45528d38985f33fc5068ab1194a341c60e8aaf15a2073c6008de51a0229a45308a2914b23acc23b8aa9150e2fec6388c311d7225846178c6f173e2fcc51e85a9154e269c602895114ee27e44f98dca980b37d45b48b430e6e3a2c5f2830915ae28cc61c87431cc231046108b1f180a2fcc4b08e7b129e21cc5c489431a7e32aa602cc051afe2c846b18961150e28b45138d7f164222bc10184391b4a3a04582894316f634626b1c8af0406358c5dc8da5162e34aa553cad119fe30bc6378a0d156232946838c1d17f6254453b8aaf1a0227e451489f3173232740068ad71686372c5664b9f985e31bc67f8a0d156232946838c1d155e2b440e78d01144e28a45158eb31402312c4a88a7713f227cc6e54c4b9bea29045b48b430e6e3a2c5da863115ae28744038d350e862d4e5a98c4a9c0b2d7c7024b21950e30146bf82031b552f361018d7e9a17342c6fa4c2f99fe28345588ca51a0e30745fd8c311d7230045438aa912a22abc56881cf170a379475982c7185e2b4455782c719fe28345588ca51a0e30740e78c0114523acc500843f179a2c841638a691bca31c45fd8a77039e28a45158b9f154e313c5fd8a691bca31c423b81cf14ee0b1c5cf8bb9139e2aa44db8b88989f28f42d48051189e2a32590cba31be92f365688a01155e0b1c5348c011bca31c467f8a0d156232946838b8117322f345858a8d0e8a24b45528aa6985f2fcc51e85a9185e16a451e82c717f630045438aa9039e37945308a29145629645b28be702ae3274566800d124e26945638d6b126e33e42998c95173a02fc5d68c211afe2e24590883313923a0c6b08abc985f2e644d38c2f058e29a46008de518e22aa423b8c77180237945438aa914c2296455c4c7798ee29e45dc89cf136e2e22617cdf515762da456b8bdf17ca1d0c6bf8b9d06d630bc1018bc71712250c3248ea297472da45da49b7935a2c9c4c98bfb18623ae44b089b714d237945438c7114c229645d18e831af22acc2a48e1c9af335fc5618da7056a35e46bd899f157a0cf436e4ac39cc20ccc61c8c2110261cc45af8ac2973f26b4593899318623ae44b089b714d237945438c711552289c5308a2b14b229e463b8b89157227245cf8ce9156635fa55cc0eb164e2e445c489c91d062ae267fcaaf19fe30f437a8c011bca2b445748a6914c2296475985cd06c22c1c60e8d07194a38f45588a4f14a229fc5428a111c6231c471b88d10f0e2d2c6038e9d15d22c1c5a58c07183a341c6528ab11c6e216c5348c011bca38f46388a8514fe294c5278aaf19fe30f437a8ad1194628a475985cd06c2319c5688a0115d22c1c5a58c07183a341c6528ab11c6e29a46008de51c7a31c45428a7f14a6293c5578cff187a1bd46518a291d6617341b08b97058e10fc71d843f058e2e5c50088d114d237946388e3114222a1453f8a53149e30f437a8a6114b22d446a28d7f191a143c32a8ac71ad22f5470689e714622e2461489c91d062e4c6f98d83186938ee71d8a4116d22d0c5da8bd30c622e1c2af8bd51afe279c213899109aa02146434c6798de319c71d8a4116861cdc3188bed17aa00446a08d7f0742388c6ff89ed13222ffc21385c71b1632bc5dc8b45177a161c6648e95174a3a646414e9d97e63a7451e89a7166623445348c011bca31c45308a59164e2d446a28c671afe31bc38a82c7017e33542878ac715a6258c7438b889d3b38ec74e8a291686305c21d863117aa34b439b8bf3134e29a46f28c711c622a1453f8a53149e328c6078a0716d228a452c85cb0f52315c5b88b4518e5281e5038b871bfe32346bf4e9d9d3a31ba6a2cae90a42328c7118dff1c6532365288a4f19192d465348de518e22ba42908b870abe38cc7118d7e96972c1c60e8d07194a2ac471b8787025e29a46008de51c7a31c47188a8514fe2abc67f8c3d0dea2b445308a2914b23acc2e68361046e290c5b28b4b155e2d945688a43046e291467f8a27145228ac7598a0116a22b445008a43155e08dc5228b07183a341c6528ab11c6e1e1c5348c011c7a38c45288a4f1bca289c5308a291456296475982c71a8a10fc7068e3b17e224b45ec8bb31a6a10ec4d18947171235fc4d78e8317d52d465a88c6f187a1bd46334b519a1638ea5a5cbf3169632945588e3d180217341b08b5117e626945088c3114d237947188a8514fe29545288a4f1ca22e244d28b65148608dc5348de518e22ba42908a6114b23a0c7628c0b181a39d46bf800d194e24f25a8cc6718dd2d2e71d8b430e6e2fb40088927177e0fd467c8c0f1d3a31ba607cde5181e39465348de518e202fc1b58d7f190e2e2472886491cb9342e5a18737176a18c44038d3498cf108c1e08c66960f2c1c6528d071bad37fe13982031bfd26664e789989d0f264c09789c91d06349c0df8abc9d7b27e44f98dca955f328c5578a0d156232946838c1d14ee32044a88ebd155e28345588ca51a0e30746518c8114ee254457a8df516fa30045688a291d662f9c5cc8e8711a2342c5208a27145228ac5008a8d125a00445f68aed16962d3c5a88d350bd601046a689431d622fec6184eb19d72351c7244d0b97e6342c5ae8c3f1a8e3ac46184d0b8b52269c4688ca31902) (q (ReplayFast.packedGroup 6 0x31761aa8c5d14b62bbc6848eb31b0631ea62ecaef1a123acc62e8c7a9bb3245c61ec6f51bb230f2577caef194a341c6008a051d6924fe49f893b11ee25046ca4d0198fa299c62d4c7d93f631f47594d7d9afa0c6a568cbfb188e301a52bca5715453ace2e683611d6628a45348ae9194614845688d01130626e44df8de315ce31a46f28ca907ba32145018cab1d5e2b645b48c45194632ac7578ad91bb6245c4b98a0318462ba42908c8514d2260c4f98cad140a378c4be897b144e299c5148a2b140230146518ae90a4232146558eaf1402311456c8ddb122e25cc6118a69130631a465487871bca27cc6568a0515ce378c507897d12f629845148a591d3e3af452c89f3195a28144c18c691bca29a46548787141e2b9c5308e9f1402328c6558eaf15b22ba42908c851bc628a41638ba3194632ac75782c715d214846428a031cfe27bc4d38ad914d2260c6348ca904ae23440978de513e632b45028d071bc630c45738a0f13aa274c4bc8973170228b45138a6114b22c9c6588c0b0e622d7c7068a2f171227247418add169225246c189bd186a2b946df8df3163a0552706c2c7140229a45138a671456383451b862b1aa230e464a4ba39746314275ecc111d7a2552602ca3d0b523a2c6288ebd18220b1c6028e0c96d32fcc51e85a916d2328c7578deb13de269c5998a69130631a46548de515ce298452c8b2712be2e225b4cc5116d21cdc7458be512c62e7410389c9171134065688a6914c2299c5148a2b14b23acc6008d011bca2abc67f8a0d039e2ac46528d07183a30bc09788d107ba095c3c38e6b185e33fc5068ab1194a341c60e8aaf15a2073c6808a27145228ac7598a01189628040e78a27145228ac5228a4316ca2c2c6378d0b12a229dc4fc89f31b95312e5cc8c4b12a229dc60089f913e635b454682c7144e28ac51e8a36951b28f416381cf141a29a45338a2914562a343158bd9187630e46a8843b17d2325461089ad164e234475b89ad164e23445338ec11cc2369c5a68aa09d6f0ccc75b8da71afe2ecc38a8aa69adb372c6374e6b97e628f42d48e6b0b5228f45f9895114ee073c51689f9144e29845148a2b13e629645228b6502ae32740068629124e0bf45638ad71ad635b46b78c5f1ae624dc5a18533188237d461089a51d8a2df46e58bab19f231bc1b58c7914de2dc453c8a9719de0b045ca8cd30b9629ca735cb99134e39ac4a88a77180227e44f98e7b164e269c59985a9147a23446f28a6914c229641638ab3173e29e41638b27134e2ccc2d48a3d11a237945348a6114b234fc4b08bcd1d0e2ecc5c48bdd1cf22ef46bf816315852ace5598d3f12c22f347438bb317122f0473c801d158635fa73dcdcb18dd39ae6fa8b6916861cdc7458be506122b5c4b18b9d187630e46a787431882308458f83331d6e39ac6d38e7b176628a45a18ad70e86305c0038b690e6e073c5f28b9d134e299c5ef836b1afe2f1c5508ec10c9227243a980e303560fc46ef8bab1c7d39ee6378e7b0e86073c7608bfb18623ae44c38aa10356318273dcd7f1cf6079c4a7894317f63aa46188bc11d7229e44c2898714de2ab42998a4d143e326a6f5cae90a423214534898318d232a40978de51bc630c45738a0f14c228a452c8b65193a00344938ad7126e2d0c6208c51181626947628e8317112c7658e8caf168a34da658cb27134e0ccc7628eb71cd6369c7418deb196139fe5008c4515b2376c48b8973184629a44c18c6919521e1c6f289f3195a28145738de3141e289c5308a67145228ac52c8a9316ca2c2c74f8c111cfe25f44bd89f913e6372a73fce7f18a132ae5018ae90a423214534898318d232a41ee8de513e632b45028ae71bc625f44bd8ca314c229646228cab13de2ca46e78ca315d214846428a03195627bc4f98cad140a31146a48ae90a4232146f1898314d2289c5338a29145634545948ae90a423214534898318d232a44688de518e2378c6188ae712fa25ec4d38af518a229042f38ec716ba2dac6058d771bc1345651e85a91a2a25f44bd8af49a2b31442f38c051519352660880a702322d226e7cbf315ea16a46288dcf134e260c6348ca911a2283c5c38d491b55373e6e7898318d237945348ae70bce2e2451e8bf314d2260c6348ca907ba23446f28c71137e26e457485211452272468a8be517c22e744b182069b9f30446e78b889a2b269c6f18c3116ba2dac6058de106663452602ca370c5630ec6028d50995729a44c18c6919520f746f289f3195a28145738de312fa25ec5308a2914b2311457a8c511956378c4bd897d141e260c6348a69195228ac5148a67144e2a4c57a8c5116c6290c6228e450f0e1b0c6f289f3195a28146838ae7137e26ec5308a59140232cc5148be715ea3142659cc11014e2d2474f8cb3190e2f3c4458e0f19f62f4464c4cab97ce30446e78b8892bf04bc5078e831d0e2b744af8b489b9f283c3488dcf1b0605dc61a4c9b854a2b92630c75301c631846ef8943023e2d146684e3f8b9638fa561cba916da29325cfca7914d2299c62d8aa1173e1d4c5de8bdc979b26b45938da71b562b0c5e64d3f9d722fec6184ab3935a2c9c4c98b3311a204bc5338ec115422fec4e48c311d7225845598d271a7e26b45938a6114b22b0c46a8abd0816326a69fcb4d1b4d3016028820c954f105c67b4c9596be) (ReplayFast.packedGroup 6 0x30746938bfb131230c475c4db38f020cb404e8db31afa36c257bcd011552298452c86df1bee2a8c6164d9f96723752709ca6913f2299c4fb8a3b1c26367c6888a13151629c45bb8af69283250451d8d9f12fe28c2512cb671476291453489f9144e299c4fb8a2b13e629640068629124e0bf45ed8c8b1a6234cc6b387e90e1e055c5128b7716f23474536896b18da105c6ba8cdf19fa364439e843d1cd928964938c590c5228b45138d37199a19045a34cb596d62bd45664d659aca234473c8cb4994b12fc5db4a8994d234045ee8a79177a2aa43c389a31b06152474b4dd5954630b2531cd0115521e1c52c8a6318c6360a601cbff15d234146038c029b5f20646d7498b931636aa502c9b31b55262e4c58da696b72d6c60e49b9947626e24efcd6511a2269c594886f1a42277c6d54afd95fa02a4037895d1a4137066428d65025e30c46288ec5181530966b288d118492a4658489c9135612e454883210ee23702548c9ab13920a2c36e4ce7999a2a446734cb5840632d2759cb671c2524ee4d5893a99872dec3ce8cc29baf2b445664bc9970a2f224fdc9fb1bad2b464fd8ad09bcf379c7594c2d985a3aca60ec9fb18392e664fd8b989b3f055c3878d9e9acb2aa46804dc19aca370262dc2731c4929f638787451b3d29ee53d8a7914fa316c5ee8a0514992b9e5d98bab14f629e45b78a7d16ee15443d4842d18b62f745de89e508fa1d4c5738dd5151202fc5b3816f148625046528629124e2f6c3ce87e913ee289c4fc8a2d19ba34cc69b8a2517522d1a544c9fb14fa316c5448361188a2aa43c3812f16ee27245b78ad118622b344d78b99188e0fc46838c07173a1ecc6438d8117e628f40428ec518422d847348dbb0f3a2a740878ba919ba10ec3f48d97144e28b463f4dbb9b7628d46f84dbb96ee36ea734c421153937c666b8e691be136065bb8a7107d636ee7378dbb0caa335c4fb89f90842284a6eacdd51d652b9e4fd855114fa316c5448361188a2aa43c387a917562b9c6238bc495cf15443068a7d18b62a241b08a7914f62f745de8aa90f0e10b44e48bab15ce183453e855118b610b45d58a7b173a056c2a48d8113b229e453e8aa90f0e274c5d58b1918ea2ef45518acf0aa2273462e8c7b1bee15344928bf313563ad26c0c3611b012b9e63183f117e62b9c75987ed1bcd2b9e4da8d8194fa316c5548aa31d6630b46c08ea1141227ec5798c1d1a0e32bc3ce8ca50e1e37ea4eac9fd1456289c6ba4a319bf62822652cb7719ae10ec32a8c8b198628c46524bc593f627245688c07159a2bcc4d783f102b628264f989f914122f124e9c61f13a627545738a7b15023882544c61f15462c645738a7b15022a2262ecc5d1b2a2b9c58c4b2b9b522cac4688aa91a012cae4f583ff1666305458d8b1116522cac52e8e5d12e2357c6c14e5d8f0e27545f98bd71cba2fcc5eb899d0f4a03646c14e5d9b06272472e86dd1a4e255c5d58dc91a3e286c66c4a639d6627244e68c2d18ba298c6ca4a1b9d6627445348d011bce2f0452683eb1cce0a945388b771435298e4e88a7d14c62f026c1ca6714c2360a6afcbd713922c4c5f989611abe371c2c889e31a45357e5eb896113922c4c5888bf31abe3594692852b13c7069406c4a5d9552340252dc06f13352a2654489d313aa3882671c7c304c2338a63dcc7b14b629744f18a4d1bc23762581c6b11606323a631c9ab18c52a7e54f88f715893ab659c81771d59260e4ac898296e7269c5b94d8398f62a846c14c5b98f6316c6c14d95954214c2543c9c90d2221341c488e51d660f745438d95156a2d044e14a9395262f5a5d4c2c7175131b616c8c6c9cb326c472c4be194822f8270aca3d1c2937c651e8df09d1729047454e9793563a5a4c1cb031305250652189409d4f2c0c7534b0d947e2c32620cb5f188139561938e549bdb271c6f64def96c237ba580c9a71601395e51f8e56970728fc5c14e75947639d26e8ca3f1ba1336666c893e98fb3acc59b8b3518fa2a1c0978a6114b2264c5978965154630b44e5828f12ae36fc56e89490ca129ae13c82a516da01443e8841714f21d0c13087c30bca143c3178cf719ba337c4b58b45129e2de466d8ccd1506287416082d7152a31246728a6b16ea070c6a98a2b1452314c2994ceb92b202a43398d2094cb3acc63e8a870616298452c8a6519d52b3e58c8a57159d31ee63d8eb393f63aca717c2030286363a66cc96f1b1d2ede1e18bb698cb1a4425c4e1594023852736cda31cd9387e4d58b9d03ce387a4a9cb2b1b4d3afe69c8a711d7d255e4ab89531a4d2a265448c6519b22a8c52d8e2f15dd37665448aee9bff30f46ff497f987a25fa6fdcc3d1bf53aee6ec8eba9c5730f47154acf95122b3a62ecb8918b934f66ec8d3c958b37645624a139512284a686ca891a19343e5448d0e95172a245454d1b9512346a68eca891a3934e65448d389a232a246884c239bb2308a699ca891a652c665448c649b1f37646c7496592ca25a458c4ea192563a82544ca8918f9398e4e38e629373086c6d04ec5934a3b124c1c6731d4d25060b78bfc9b2b041455a493b8a9a3ad61af86dc940b15345de4eab82ee3aaa600c1431c9937de4e28b391bed38e63d98e38994b2d9c2f88bfc9a132ba42908ca3163e2ca46058d3b18623412709ca3b1c252bbe6328c5b0a61)))) (q (q (ReplayFast.packedGroup 6 0x2c7c0d58a049cef302c6128ad095eb316c6f38a7b149a27e44fb8a6b1a1938a66828a691a0229e45e08a4d1552328c4fc89f71a1a3ae45358e291a75316e53d8a691a0229e45e08c5b064e360a62dcd01132e29a40068a7b1d662ba45c38e331862316c6038a7717322bd453c8bc119220d846228e771b0a3ae46828d0314d2340453c8bc1170e29345548c9106c231146518bcb12de25b40548d8d142e360c72a8b171a4233ac4ae8a090ca2073c5fb8d3b0232304262dcd051a0629a46808a7917822e1c55488d119462f2c73c89b1162a2c4c6848e1917ae316c6c68eb9039e33ac5044e3394d234046488361188a2ba42908c0b15a22c7c73c89b095eb003453d8eb3170e2ba42908d0114d2321455488d119220d846228af51a0a30c46288ad11cf238ca57ac99714f600347598b8719220d846228ae915ea29a46808ae90a4239e44d88b1f164e3a3a57acad1180e30c45668a771a06328c5e58eb912de25b457a8c971b1a34ec0e78a089cef2e1c6808aa9139e171c6948b1713363ae2759ca4d1a0229a47168eb29363340455488d11b5626cc6c14af592de2bd253dc997170e29346488361188a29a46808bdd19462ba45de8a7b16362d9c5b68b6b1362379c73b8ad1180e30c45668a771a0a34ec6d8896f15e936c65268a7b16ce29a46808b87132e2f745de8b1b16d62db44d88de71cee29345b38c9106c231145688c311d7139de6808aa911a22ba42908e771b623a3e6058acc93632e1c4d88ae90a4234046428aa911a2340c5798d05180e39dc62849b193f227dc6868c9106c231146518ae913622b446038acd14ee254457a8c8094f729345348d0114ce346c5bb8b6f17ba2ef44cb800d19462ba451689f9144e27dc68c8b051a1a286453d8e8f1a0a3ae4681896f12e238d46038ced0fa210846408e07141133b6680899714d229340068a671a3627e44fb8a2716de28b45bb8d191a1a286453d8bdd177a2c147478eb91a0a340c71a8b991a0e285c5c380f7155232441b08c4514c228a45158de7133636146768d01155232441b081cf168a28244c18cae99db33b451e8a01154a24b422d84bd0a6629bc3008b7d197538d65c38d011552234453489b11bce266c73c8e3517ad26c65c38d01155223443e884211a1228244d88c149d1f29a46808bdd177a2e1c6488361188a2ba42908c3118163a3c61889f913ee34046868a6917ba2ef45c38aa911a232441b08c450e1e1f445688d09182a26cc6c14e8f9bce2b4458f8db094f714d451d8da09b63340455488d114d239e42678dac932f08bc52689f913ee2d846868a151ba5392e52685f91bdd2aee53b8b7d1c0e325c55d49a992de26a46808aa90cb2392c27289970ca12fd64b787110c7a1942738c58f1ce129f653e84170e1e2fd2526ca691a0229345308d831b6229ec7474db194d234045268d831b6226bc4f48d7d1a022aa43c38a6114b2272425c8925165d27a65eb89e9135e29a46808a4d1b0635f4554878711a2328c5308a591cc629a46808a4d1b0635f4554878717ba298452c8a79177a24ec4e28aa31859398e5e08b35138e398c36e8aa302c20a2c61689531612349c4c48c0293d3298452c89e91b6229a46808a4d1b0626bc5c88d07177e2be451d8d7d15d214846428aa906161e1c5ee8a2d14522c2459c8df7138a12e436e893b05162ef453c846717822cd47318c7d1a4e252c4c48db314ca292c58d8b25175e3ab46828c3118a2302c6138c189d5b2ffc65149e9954630b260cc22f18312efe6be8d0115521e1c5308a5917ae272425c815b13d22efa4d7cdb11b0629a46808a4d14c229644d589b5135e2e4468389e9154630b24d7c9ab17ae26bc4da89b3134235f46488361188a29a46808aa915d2289c5308a29145629645cc8ad1180e341c5668af3141228045518c2d1bee3ab47508b930dbe30446578e630bce2f045b78a71154a2dec2c58d750c62338c5a78d9c93d329145eb8d7d1a022aa4185878714d22f746488361194628b45138a67145228ac59c8df71d422e4c49286df195e2b6c7318bc114f22dec2c58bbd13d2292c6678ba516362cc45d08b451a7a38ac5498a089afb298452c8d7c965f37dc5dfcaa318592e466808a69183a2fec6188d0514ee2e445228db11b062934554812f1946289c5158a3b177e29a46808a4d165e2c945988b1b194629845148a59183a2e645fd8df5184228ec6188d051a762f2473a8dcd001a237456b8d711cc92efe5df8a3b1b0629a46808a4d16c6309c0068d9f18d6055c54e4d9f94c229646cf8a64977f2b3404989af157a2efc59b8d0115521e1c53489a314e21b745e082291cc62bdc5eb4b379aea2cdc5b28d3b15ea25bc75c4b3794d23404526809315522fec618830b17ba298452c822f001a181459b8bbd149230844538d9f199d2efe5798a77140228244a88c96966f28ec6808a6914f2119c5e08c6b166e2992635cd05194631ac5df8de7179201d469d4a49945a2984514821b149136c66c18a691a0229345308a591b6227145518c2c9b6329a46808bdd1b622f0453c8bbd17e62aa43c38a6114b235f449d4a4998322bac04b8a48984f2d8c5308a2914b22b5c6b88d991706309a6becaa30f8a30b26d8cbf313563404554878719220d846228a6114b22cd459b89c71cc62a8c6168b090f8a2a4436e8d850516) (q (ReplayFast.packedGroup 6 0x328c6828d3b1d7234146818af51bce265c1178d011552216c5348bdd19462f2c648896f12da01bc6c68dd31c9628742708bbd183e034c4828cc9173a2df47038be514112bf66008b99133630c46828d0315fa3ae43e98e3295fb3ae45668af51bce2bf457d806f12e225bc6808aa903da3a9c070895d17c6194257ecd011552391c51c897112de18bc5268c9106c231145348a671452341c6c28caf16f22bf45d2887b18221ea45768ce70c62346c5528a011c0e282257ecd01155228e457d806f12e225bc0f68a6914522f8c5be8e070ca235745048afd0c6228045528bc0993b34045348997001a29345b38e2d1cb5300675d8af51bce340455488d114d239e4600499b986229345b58acd0fa63ae4719c96f12e226c645686509d772bd46f38a4d1a022aa46518bd71d762d9c5b68b61136232441b08c4519462b447178e32936330c46828d3b1c8e3ae275dcebb144e28b452689b116ee2dbc68c8b0514d234045ee8a79177a2fcc5388bd715ea379c4cb8aa913f229844fb8a2914563434523899b13f227dc6808d0d17e62bd46f38997001a08bc574852114d2321455488d1145230c45fd8c9d1882301c6058e79099e2c7c6d68da7040611544d68c231412314450085a91d15266e6828eb91a06266c3398a09140228f42d48c2b154a30ec6a7892d071a2e3467d4ebb94d234045ee89b114f22ef45138a2d149a2ddc5b78d1917e629c45eb8af51bce2aa44688c9106c231142c58b451b7231245d98e2d1a0a360c6188ad113662cac0a182031d7526c65f98bd715ea379c4cb87c304c200341178743149a29a44fc8a6713ee346c4d88a691a02299c68d8bc117ae32441b08a8319122bac6184c8997ae29a46808a671a362f04541800d1d662bd46f38d051c923ae24d8c9b116f2343466d8c491a0a30c47258eb3191126c65eb8af51bce29a46808bc10b8e299c68d800d045e2aa464883611c963acc4d88d07195e2cfc6f68d82989334045548ca317fe391c69d4cdb968a336c1608c4919ca112c67049b194d2340460e8b9917f6308473c8c31163e26c41018eb895d72fec5758b5a9c9329346808aa904ae32441b08c451946391c69d85cb1c92080c4c28b991a0e30446528cae9c9325842e38d01155232441b08e491a4232bc58b8d071c322e62541c00d1d6608bc7258af51bce29346808aa91946047c6448c311a0a2a0a644cc9106c231146518e331c5e2b42541cd3b1d72391e0378e4695d72bd46f385c71a022aa459f8ded1b0529ae2e38d0115522cfc6f68d8295eb265c0068a4d1a0229a47338af516ce396a57aca4d1a0229a473389970c5e1814117874314c22bd45358a7916ee2bac5b68c41054a2a0c64482c116fa2b92575ca4d1a0229a47338a6b16ee29e45b78af5132e18bc302850f045e328c5168a2714c22bac5348d0117ba29ac53c8bbd176e2aa44688ae9180e39dc5948ae318b6360a73bcc1d149a29ac5bb8b6f15d214846428c9106c231146518a2d13f2289c4f98cd91b1e34ec69e89711a0a39dc3208429148e304468c8b6b1b96314273bcbb7149a29ac5bb8a691a022f7453c8bbd15d2301c5b78aa911a228b45138e770f3a291c68c8b1b15c6316c6c14e77949a34045348e6714d639dc6488361188a30746c28d0715d2301c5db89970a1e2aa43c38cdf19ae223c6c18c8718b638e2575c95119022bac5fd8a77196a2932575cd19148e19043ce8a8319be13ac5108dd3191129ae5db8af5149a34045348997045e154c6488361188a328c57489f914ce27cc5e08d1b082e29ac5758ba50c8210a439e8c3f1a0e30446578e4b00a2368c68985a91806301c6848c1b1a022aa40f68ae90a422bfc612896f12e221bc4ef8be312ba256454f4c259d72308c6188a09184a302a60dcd8f1a7a306a601cca314ee2bcc4a88c811c0e282261fcc1d187e2e62575ca4d132e34045348e6715ea299c68d8a6b082e2f045db862f0a1e154c554878719220d846228ca315d227cc5758cf719ba0144601850f149a34045348e67132e2bd45338d1b082e33dc5758a6b176e08bc55488d119220d846228ae90a4230fc60e8d85160630c46058b0118b6360a581ca4d14d62c0a601cad11732301c6018c311a0e36145798c811c52273c2c78d831412387c2d48bab1a262fe43da8da29837306c5044c258a52309261fcd0117f630c455488d11a8e392c61f4bb795ea29346808a691cce265c2878a6717ae2fcc73b8bc11a36105c67b8ba5054a19042148bb7183a2e645fd8c311607351c7144bb79a022aa412b8c9106c231146518d07182232bc4268bb7167e2c0c57f8d8e9cef2ddc53883eb1b712bd64fc89f71a19262e6808aa911a226cc4c58c5b94d234045ee81ab0ea627d2575c22f1c9537be5268d01155223445348bdd15d2148461289a71cf2302c6d48b8f01d637bc5de4a15949a2d845168a29143228545754a7b9bce25c44d44997970e00346808a69132e29ec53c8bc11d66316c6f38d8315ea28146188e2895eb003453d8eb3132e2e1c6488361188a2ba42908bd715ea39dc6184af597ae2bd46c18c5b1bce003453d8eb3132e2e1c6518ae91a0a39a46818a091caa29a46808a791782293455488d119462f2c0d589b11c4a34245358d8c9cab301c53b8d3b12a2381a502cd01155223446488361188a2ba42908c0b15a2) (ReplayFast.packedGroup 6 0x341475c8d031a7625bc4b88e07141127f65158a3b144e29144cb8d7517fa27f2738cd011552328c6828eb91a0634ec7388a0897fb29a45268d011c5a2d9c72d8bdb147629144cb8d6b158e27e451389f7145228ac5fe8a3f14762f5c5268b67132e2b5c6808aa90f0e32441b08c451452268c56982b71b0a30dc6c18c1d1c3e2eac6f68d991be92b4e51a8a3b132e2b1c5be8ad297fb35d468881570b5214cc5fe89f917b627dc6808d111402249c62c862914d2293471689971ae22b5c5308a2914b202e405f8bf91ba233cc5124bfd96fa33e251fca69149a34047168b6713f227dc51f8a4317fa18a46998a3f152625ac5ea8a3f14d229346808e2d16ce290c5fe86291526249c52289971ad62aa43c38a2d144e28a45158d83139226ac0ab85a915f214cc5128a7d132e35ac5218a2b1452055c2d485331ae629a45138a6114ce296451a8a6d15c229e45448a6f03ce379a53ecbad17560fc45ce8a7d1a622ddc6618b471a6d25ae6f38e971b0534c65ed87e90c5234c45268a6914ce34e44b58a970c82337253eca69149a34047168a671cde29f469c4bd594d229346808e2d16ce28fc5218bfd124e316431489971ad628a451581570b5214cc5498d8317aa2fe64cb8ad714522d0c5218a69149a34047168b671ae229845338a59054a2ea46798ccd17f22ddc54a8d38952729a45138a67145228ac5494a3f932e28fc5868ca31a7a341475c8d031a7625c45fa8a089a7b2ba42908c8518a2328c69e86af03a60a7c66c8cf11b1d34f65048d3d18461f4c456896f12e22a7a51fca3f153a28fc6828d03141226d457c8a69149a34047168b671cb62f6c3f4892715e218a46988a3b148a265c75c89d512e226a46f382a516fa2b944a78a2119be2a3c4b549b5947629a45268d011c5a2d9c72d899715ae2fcc54e8eb912de34bc6838c1d157528fe6c18a69149a34047168b671cb6249c49b8a3b132e35ac56b8aa90f0e2f745748521145228ac4e48a3f136a28fc5348a4d1a0238b45b38e5b124e24dc51d89971ae635ac554878714c228a45158e531bf62be451f89c91a0229a46188bfb183a28ec5268b67148a265c56b8aa90f0e32441b08c4517ba2ba42908a2914b231044ea8dc114da2bb453c8c11177a1a446314e5397e637ec0ab8ebf0cfa08346f38bad0a86152456d8a6f064e394a4daca0902b626d425c83f1175a27945de8e4b08ce19f44c18dc09c7f2ba42908d0114d232146288c3117f630745268e2d16ce32441b08c451b822eac5be83171c7e30424bbc9f913ee3104699498396fa37425eacde71d2f152474b4a3f932e2b5c5268ae90a4232145148bab1bda314451f8e169bdb298452c840b1ba93a5e4e48d0115521e1c5348bdd14c2296474b8bbd14f22f042e38ded167a3752697ca69149a34047168b67155232441b08629124e34bc5ea8af11d7e260c6f34ebf97b61fa43148a4d14d2299c1528cf7082e3afa4bac97512ee325a4cbca4d1a0229a4006899718022db46f78e2d1cb537be6f78ae916e62bd46f38c9d18623ae44578a691a02274c75d8d65180e2e644b8896f13f227dc6868e2f159a34146818a4d18022db44cb862f0c0a1d0c554812f19220d846228a6113e630847628b7d1b962eac60885cb15ca33441608b5719ce37f25b9cebb193a38bc56689a5186234146818a4d18022db457a8de7132e18bc3a18d01155204bc6488361188a29a457489f9144e299c4fb8a2b13e637bc5b98d851d1a32441b08c451bde2dcc6c28d07193a30c466d4e8d941228f46868eb912de25c47468c0718423b145be8dcb1756385460881990b9628dc5458cd116ae339a746cd01155223445348e7904063a32717cc9d186234146818c9106c231146f78e2f193a30c46828d0314f6282460b8a2918022d0c3188a410e6e29345b689970e8627e451389f7145628045da8be11a1a201c50e8b531a69305e5148c011686305c39b8a4d16da2bd46f389970e8634045348a2d13f2289c4fb8d0d1d7216a47458be5146a28cc68c8af51bce32746188eb9115e29a468089d31d7635945cc8d07173a27e44fb8d0d1802265c3a18aa910b62f746488361168a32bc60f8c9106c22bd46f388af14d234044e98ebb1aca2e646838caf12c230045268c450b9630445438d82983f2b941608c1f104632dc6838d051a022aa4648836119462c145358caf168a3ae452d8d3a996f2f0453c8cb7177a2ecc0698cc49a3334646688b7716f239245e04e2f96e6341c6c28e2f149a30045b6899713f227dc514873714022f842d48d0c9c5f282466dca4d18022db457a8de7132e1f0c13087431a022aa4648836113f227dc6868eb91307260c6578b79023e336a5b9cebb15ea379c6808aa911a230745cc8b73184129ee75c8ebb15ea29ea6f7cc01045e27e44fb8c411a19327675d8af51bce2ba42908d01155223446488361188a2b445b98c0b180208bc4fc89f718823432600cebb15ea379c1178c9106c231146518c01193a2b447178dee9803265c0068a4d1a02328c5348c311a0a340c69d8c0116ce38b45fe8e5714862b343578a089803328c6188d051a76300457a8de7045e29346488361188a29a46808aa915d228b45138a6713362e646038d0715fa2cb45918acd1842374c5d98eb91c8e36147258d1b16de2ddc5388d191b72162c5234dd394ee))) (q (ReplayFast.packedGroup 6 0x2cb469d8e0515392af65eb89a51a022aa45348bdd17162ef453c8bc1166a264c4e389571bda04bc55e8add12ca06fc32889451a4d2c9e36e828b0452349c55e8b15164e34a4568898918623ae25c5cb8b1a022aa40978bd71bda3b144688a6913a22f045bb8b2714552dde5268b7716de2e745228c9106c231145348d0115d22b445cc8c07186236145798c2114e2289c504860305ba379c6088e6707d610a46de8c5518721fa466b8a15153928ae62d8ae2944f265c5138a2b147a28046ba4b8b973a3404554812f17ae37b476289a517162914526878719220d846228a6917ba2ba45168a271d2e1a443d98de71cce2cf462d876d15a22e646038bc51862341c6088c211cd2321c2148b611b7629347348d0114d2399c3e68cdd087635547254dbb977a27445e08b6f16ee36ec573879d199a28f40428a9d000e127c5d48d931aad2cf64e48bd71a022aa43c38a6917ba298452c86dd06be2ef45518a79185a2f0459e8b35152234a25ebcd0115521e1c4688bd717e636745998d831392316c4d98be9132637b4593895709721b746d387a50f6627ac6938db5132a0f325f4cbe91ad636746c189b318b62f5c4e489e5132e2b5c5268ae90a4234046428aa90f0e32441b08c451452340c5798d05183a31445b58e1715da2eac6328c109ad728246ce8d831366316c5eb89c913ca265c6b58ad7149a2ba42908d01190a2aa43c38659194628a4515895b02b612e406c8bab175a385c1c68c5116fe380c65e4d9d9b0629146488361188a2b444f2899715ae29345148d9d17d234045228ae9180e2bcc5048bd719220d846228ad1186227944cb8d6b15521e1c6518bcb145228ac5c58ded12ea2f146c68bad071a288c33e4d9d959a2dac5be8d9c93cb2fa45eb8a451a022aa43c38c9106c231145348bdd15d226844f289a117ae2ba42908d0114d23214554878711a22f7473c8a391b0631444e48c5b1bda2c9c36e84b91b4e15244f589f69cf32ccc4d08be917ae340455488d10cb2328c6828d031412256c7018e7916222c7c6c189c902b6316c5878957197a2cac6d48dc5131a36ba73ccca317d234146818a091c0626846808a69155223445ee8dab182a39e45de8c531bcd27965688c0715e6360c51c8a0913922b340ad8ded07e212e44f289f513ef379c6298bbc97d3360c5228c9106c231145348d0117d22a746188ad115d214845ee8bf3140228f47618bc113a22ef44fb89f91a1e24dc7258c0b163e27ec6838a1308762f5c4cb8d6b155223446518a291456316c4d98a051332369c5c38dff195e2e3c6f384b70cfa0adc7084be994d234045ee8bf3140228f47618bc113a22ef44cb8d6b145228ac5f44ec3932e289c5158ec2948b265c53489f9144e299c4fb8a2b148a2ff47168115148634cc688862915163acc5fe8e2d02de379c74b8d829d673acc5f94a8b93f227dc5fe8e2d022a34cc31489fb1a22290c522899719220d846228a69144e299c5158d851d673acc5008d43151538b65fe8a69149a34047168b67132e32441b08c451552328c51d8a3114321c3c2788e071b42379c5868c1d0c5234f46828eb91792340c69d8afb19d63612518ca3117fa29a45268d011c5a2d9c522899715ae32441b08c4515d2148451689f9144e299c4fb8a291a6634444fd8a9d1a1e135c314849f1d6626e45458b7716b2384c4fc89f71a0234445338a691a6618a47598a8b147628c45fe8a4d1c5a2d9c522899715f227545448de710762502709cd851c26332c07387ab199a37445d58dc09463265c51d8b0d17fa265c6b58a29145628c450c8a17041928c65748521190a28c454e8c51187a37e25e4cbfd1a0a2f2454e8c490e1e379a5fecbfd1bce29a45268d011c5a2d9c51f8e5b0c5232441b08c451552328c62c8a3518b228fc4fc8a69149a34047168b671cb62f6c4fb8d1119220d846228ca314ee265c5638b7d1c2929de6c28c1d14ee254464089b1147e265c6b58a3b145628a40ab85a90a662eb45fe8de715ae29346808aa90f0e32441b08c4517ce385c6c38d83175611cc4fa8ada936337d43e989b0946b28d47038c1d1b0a34f46828eb91a0634ec57d8ceb941233ac4ac8bc11ce229c45d38e6e9c0f328c53b8af312a232047038a0898b328fc4fc8a69149a34047168b671cb62f6c4fb8d1102ae2ff46f3862914762f5c4cb8d6b158e2aa43c38c9106c231145148a2b18b216a42998bad12ee30746c28a01154a328467d497794d229346808e2d16ce28fc72d8927126e18a44bb8bd7132e2b5c5148b43155204bc6108df51d8a37b46c14c5994d229346808e2d16ce28fc72d8927126e18a44bb89f917b627dc6888c5915e228ec5eb899715ae28d471f8d051d72340c4b78a09157629a45268d011c5a2d9c51f8e5b19220d846228d071a5e361255dcc1d157532865e08b9d1942360a51ac99715ae28a45be8dd093fb12e44e28dd493eb29a46808bdd08fa0c9c4fa4bfd947e28ec4cb8ad719220d846228bfd13fa361460e8af31412254455d49fd94d229346808e2d16ce28fc72d8927126e299c3148a3b13fa28d45528d391c96119c5ed87e91ace322c17e8bd7148a28b44fc8a2713ee27cc6888ebf082e33dc320873d168e368c69b8cef03d609dc65c49fd97fa29a45268d011c5a2d9c72d8bdb132e328c4fc89f713fa344475f8b0d1a7a) (q (ReplayFast.packedGroup 5 0x265c56b8c9106c231146518a291baa2cf44fe8d8505ba30745cc8af317f637d45048c31168634145c28d3a9b0f361c59e8e97139238e45d58de71b3628e46288df51a0a2e1460e8d031a76341c6088c871c0623fc4cb8ac7147a39a404282c719f1380e5048e0312b6056c72c4d87934e37b45268c9106c231146c28d87183a37d43d48a38934f37b45228c9106c231144d38ad1159a29345b5899715ae28a45be8d5c934f269c62d8d82934f2f5c4d389a1175634045348aa90f0e23445ee8b011652369c5718161177a29e46c18bc1138e1b72580c99715ae29345148b0116d62df46ae4b019bda2ba42908c85194631446828d3b160225b45ff4b019a022aa44688bd716022ba42908a691bda2b346058c8518a226844cb8d71149a328c5e58a6114ce296475c8d8d188230e46aa88131b56379c7338adf1c0a2adc68e8b571d2527f66808aa90f0e298452c89fc9d2729c47494dab97ae269c6808aa911a229a45ee82031b5636a458a8b1301d62ef453c8e2717812e165eb8d01155223445c28d471c9926866c189a1147229a46808bdd1636262c4e88bbc934337b45eb8a45132e2b5c5268c9106c2311451489a1134e385c6eb4dd594c229640828dd497ff2ffc6514b1b96362c546f68bd7148a2ba42908d0114d2321455488d119220d846228bdd194628e46288acd1a0a2b445948d3b1b06316c5d88bbd14f22f044e38d29161e261c75c4b0f9b523ae407e8989161d2ec65eb8a4d1762340455488d101d6286c6d482031d71262e5228c9106c231146808ded159a2b445748521190a31445eb8aa911a2316c4c58dab16023ae45c582031bcd27466808a6913a230545e08a3d140128e64cb8ad7149a28a451c8e16940328047614c159bda291457485211a02321455488d119220d846228ca318a22b346828ad11a0630547018a08971737b45268ae90a4232146518bcb18a22b346c68d471c0a302a6cdcded148a265c56b8a4d19220d846228a2915a22b345b58b7d1b3527764ee8bc09bdb360c5eb8d0115521e1c5348bdd14c229646f68b8b18c62e2c6808aa9025e2f5c6f68ec5134a264c522878719220d846228a6917ba328c5748a6114b22cd44e889c7177a255c25c8c5b13ea27745688c071bce2a8c6188c21185a34146df8949165a29347028a9c965b34ec3e98b2d12ca1942631cbc114f22ef463189c5154630b25c5cded17ae26944c98a451a022aa43c3812f19220d846228a6917ba2e2c5de8a7917822cd44e38b2714d234045ee8b8b177a29e45e08aa9025e2f5c6f68ec5148a29346488361188a328c5748c5b0fde27745688c071bce30c46108d05157a) (ReplayFast.packedGroup 2 0x9ab15d2269c62d8d82934f26ac57489a71bda2f5c5228a4d1a022aa46488361188a29a45ee8a6114b22b445cc8d9b159a36145d587a91b0630443488aa314c630b45de8eab14f227724d5cbd71356360a574cd83134e37b45eb8ae90a4234046428aa90f0e32441b08c451946361c4d38ded148a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000040080081000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000040080081000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,114,156,163,175,186,240] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b81,b87,b93,b120]) rfl
