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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 478275953455)) (leaf 645)) (.fork (leaf 792339658304644129070137147440) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 58384737)) (leaf 129207851311203)) (.fork (leaf 110511187435657) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 67626072694811)) (leaf 123705863954577)) (.fork (leaf 1247920940039705221736103870584) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1228113899115955198962762645616)) (leaf 792339655980340863884071403552)) (.fork (leaf 141302345244833) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 50064736314)) (leaf 40669405231)) (.fork (leaf 444985893593) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4227393) (leaf 66524279119897)) (leaf 402299445987)) (.fork (leaf 583) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 58219437)) (leaf 4473241)) (.fork (leaf 1005271995260933923337441165334) (leaf 58384765))) (.fork (.fork (.fork (leaf 4489613) (leaf 473711993635)) (leaf 476799378221)) (.fork (leaf 4522421) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 4506059)) (leaf 54876693)) (.fork (leaf 623) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 53598585) (leaf 141304358904033)) (leaf 112707257376845)) (.fork (leaf 132505178595533) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 625)) (leaf 4358525)) (.fork (leaf 57105189) (leaf 49076049))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 931005867666333557036501762104)) (leaf 435857973953)) (.fork (leaf 106114751783085) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 35738356146207)) (leaf 4555181)) (.fork (leaf 40133852274697) (leaf 42414448713))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374849)) (leaf 1138976170883411369896696709196)) (.fork (leaf 49527799858) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 123708011454617)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 734096635537178628))) (.fork (.fork (leaf 53565813) (leaf 132507191861423)) (.fork (leaf 139100905971885) (leaf 4260151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC false 12 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 101717107974297)) (leaf 99509627953173)) (.fork (leaf 1252872095844639916863203786938) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 5021876)) (leaf 4325755)) (.fork (leaf 123709622509721) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123709085556937)) (leaf 4260161)) (.fork (leaf 70926889607261) (leaf 51140685))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1129071441495734758279226654792)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 131403384938543)) (leaf 4588031)) (.fork (leaf 457201197817) (leaf 4358465))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4588033)) (leaf 118211393167559)) (.fork (leaf 935920755438411884356153589818) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4571575)) (leaf 405252596461)) (.fork (leaf 22541129293829) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4440533) (leaf 55531042086981)) (leaf 400554402529)) (.fork (leaf 122606352326811) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 451026428647)) (leaf 140204578857083)) (.fork (leaf 141304224751841) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4424193) (leaf 53331750412305)) (leaf 56138415)) (.fork (leaf 85214097530891) (leaf 416125559561)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 128107668906181)) (leaf 53330676293649)) (.fork (leaf 136905775308983) (leaf 390084141765))) (.fork (.fork (.fork (leaf 52617515) (leaf 458677773053)) (leaf 119311441764553)) (.fork (leaf 4424161) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 5218508)) (leaf 639)) (.fork (leaf 4440475) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 141304224768237)) (leaf 89620063739907)) (.fork (leaf 4432411) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 1109271653573455062323789299776)) (leaf 52435179)) (.fork (leaf 4588027) (leaf 121510599237781))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4276563)) (.fork (leaf 4301323) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 20 false (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 16084238292916330507)) (leaf 57645927)) (.fork (leaf 4276601) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 125908377215173)) (leaf 250)) (.fork (leaf 4407711) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 87421577420827)) (leaf 136904298930377)) (.fork (leaf 4276565) (leaf 478410187567))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 119311441666201)) (leaf 4301323)) (.fork (leaf 69827243729007) (leaf 51337317))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 139103322218709)) (leaf 47978187)) (.fork (leaf 58203051) (leaf 56711925))) (.fork (.fork (.fork (leaf 58384681) (leaf 138005287166179)) (leaf 4440493)) (.fork (leaf 4424129) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 96211495673871)) (leaf 985462536780692576485103419406)) (.fork (leaf 439213826761) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4424109) (leaf 138003542139035)) (leaf 4522391)) (.fork (leaf 35736342732817) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1109252612881106658073752371264)) (leaf 48934106603603)) (.fork (leaf 822053845287203943693542834188) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4366867)) (leaf 1163737994057491022557568221270)) (.fork (leaf 58399683) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 822053844696854088489839919116)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4538769) (leaf 1262776220732490710621275799678)) (leaf 57269049)) (.fork (leaf 56531679) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4489645)) (leaf 62129454227497)) (.fork (leaf 52254933) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 137997098901595)) (leaf 40133315338247)) (.fork (leaf 101716973494325) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4407755)) (leaf 134705544077493)) (.fork (leaf 129207986053219) (leaf 132506252353743))) (.fork (.fork (leaf 57465681) (leaf 127008828055651)) (.fork (leaf 49305453) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC false 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1238016210762704572061983604852)) (leaf 132507192058031)) (.fork (leaf 51407077454) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 112707257475149)) (leaf 452368769771)) (.fork (leaf 128107132035209) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 51675545682)) (leaf 58384685)) (.fork (leaf 14844279480323) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 58384741) (leaf 1105924)) (leaf 4522389)) (.fork (leaf 397601252055) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 88520954912905)) (leaf 56171187)) (.fork (leaf 55528894341157) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 464584073995)) (leaf 5218380)) (.fork (leaf 58384761) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 50223069) (leaf 69826975031351)) (leaf 66526426882133)) (.fork (leaf 136904298930329) (leaf 51878055))) (.fork (.fork (.fork (leaf 53017886822) (leaf 50042823)) (leaf 40134926016521)) (.fork (leaf 35737416605737) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 841863304062557166928214507588)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4292893) (leaf 50780193)) (leaf 671)) (.fork (leaf 655) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 673482905652448238364382052364)) (leaf 469282267927)) (.fork (leaf 4489725) (leaf 451160662759))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 33538661785629)) (leaf 106115691372703)) (.fork (leaf 940910596906454227163330347068) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123705863954585)) (leaf 4342049)) (.fork (leaf 48051224604) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 476933612333) (leaf 110512261243017)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 990414902064898750246649167888)) (leaf 56892171)) (.fork (leaf 128108608643271) (leaf 4440549))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 117110136316053)) (.fork (leaf 4407703) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140204578824415)) (leaf 29140078370853)) (.fork (leaf 54663675) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 402433680099) (leaf 138005018534011)) (leaf 4456953)) (.fork (leaf 68727597867061) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4243741)) (leaf 106114751766673)) (.fork (leaf 58384725) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 400822870753) (leaf 141303419248833)) (leaf 54680061)) (.fork (leaf 1059748007188411278803332268172) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 134702859460661)) (leaf 52822711)) (.fork (leaf 1242966761957119472988094644342) (leaf 52074687))) (.fork (.fork (.fork (leaf 54696447) (leaf 4440525)) (leaf 4456865)) (.fork (leaf 52615425) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 53332287348821)) (leaf 140200686117039)) (.fork (leaf 31339638497305) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4588021) (leaf 103916265447477)) (leaf 1124119076506712518494186946630)) (.fork (leaf 767577834835439090877182820374) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 140203773255855)) (leaf 132505178546321)) (.fork (leaf 53330676293661) (leaf 4522493))) (.fork (.fork (.fork (leaf 4506097) (leaf 1010224360840251973481320742936)) (leaf 53332287332425)) (.fork (leaf 405386830573) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53221707)) (leaf 18143619768329)) (.fork (leaf 66526426865689) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4571585) (leaf 7129)) (leaf 822053845287149898848545570828)) (.fork (leaf 80823433846787) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 57990033)) (leaf 69827243532351)) (.fork (leaf 575) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 737863646672391243276268879882)) (leaf 106113677910169)) (.fork (leaf 4506001) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 141303956119769)) (leaf 111610833232003)) (.fork (leaf 29138736029701) (leaf 4456929))) (.fork (.fork (leaf 4424177) (leaf 1109271653573446052925511303232)) (.fork (leaf 54303183) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 43891023967)) (leaf 4587977)) (.fork (leaf 4243837) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53420589164) (leaf 35736342732825)) (leaf 49930502200)) (.fork (leaf 423508435741) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4440571)) (leaf 4276521)) (.fork (leaf 117111747322053) (leaf 55990941))) (.fork (.fork (.fork (leaf 4424185) (leaf 4260113)) (leaf 50403315)) (.fork (leaf 121509793341517) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4522495)) (leaf 70926620958785)) (.fork (leaf 647) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 435992208065) (leaf 426595820325)) (leaf 455590388467)) (.fork (leaf 4497955) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 85221748859011)) (leaf 58383297)) (.fork (leaf 53332555767837) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 50599947) (leaf 95115071037483)) (leaf 136905641074869)) (.fork (leaf 66526426767385) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1049828770395719859609753681960)) (leaf 70926889607285)) (.fork (leaf 4473321) (leaf 53746059))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 58039191)) (leaf 136901614280857)) (.fork (leaf 458543538941) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4424089)) (leaf 822024830477183337389646970892)) (.fork (leaf 58022805) (leaf 4456897))) (.fork (.fork (.fork (leaf 57056031) (leaf 871577492225609516479219892256)) (leaf 123709622067353)) (.fork (leaf 138004481663099) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 438945358537)) (leaf 140202833862815)) (.fork (leaf 99515801968661) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 70927023824991)) (leaf 4227357)) (.fork (leaf 136905372803273) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 46734412161093)) (leaf 47601309)) (.fork (leaf 70927023825015) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 123709622493337) (leaf 742796666782183246296282071052)) (.fork (leaf 54494462076) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 55974555)) (leaf 68725718556749)) (.fork (leaf 136905775554777) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 4506029) (leaf 4440501)) (leaf 139105067163771)) (.fork (leaf 4227417) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 46574649350)) (leaf 120407194820635)) (.fork (leaf 95115071037453) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 423642669853)) (leaf 72018749874179)) (.fork (leaf 455456154355) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 35736342749209)) (leaf 105015105675311)) (.fork (leaf 96214716899367) (leaf 4276579))) (.fork (.fork (.fork (leaf 51809779796) (leaf 22541666164741)) (leaf 4473301)) (.fork (leaf 48856629288) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 50960439)) (leaf 114912858317001)) (.fork (leaf 48731943) (leaf 470624609051))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 56924943)) (leaf 85221614641283)) (.fork (leaf 822053845287203943693542785036) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 48722395174)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4260135)) (leaf 85218258313243)) (.fork (leaf 140204578824383) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 469148033815)) (leaf 4210999)) (.fork (leaf 45636067449) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 40132468775) (leaf 70926889590881)) (leaf 141304224751809)) (.fork (leaf 80814775779332) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4522453)) (leaf 43432789811215)) (.fork (leaf 47421063) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56367819) (leaf 58384705)) (leaf 67626341195803)) (.fork (leaf 138003407855771) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4522395)) (leaf 99513654485013)) (.fork (leaf 4309329) (leaf 58384657))) (.fork (.fork (leaf 132503030849709) (leaf 55024167)) (.fork (leaf 99517413531813) (leaf 469416502039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC false 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 39058595863)) (leaf 464718308107)) (.fork (leaf 453979579121) (leaf 681))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 12644987756547)) (leaf 599)) (.fork (leaf 105015642808479) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 454113813233)) (leaf 4522491)) (.fork (leaf 53008689) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571561) (leaf 4407695)) (leaf 24740957888517)) (.fork (leaf 1228113899115955198964373258352) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 44531361898505)) (leaf 69823350956063)) (.fork (leaf 106113677861009) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4309347)) (leaf 123710025162911)) (.fork (leaf 140204713140347) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 827006209981051255601953849414)) (leaf 55958169)) (.fork (leaf 4374813) (leaf 463107498759))) (.fork (.fork (.fork (leaf 42682916941) (leaf 4473257)) (leaf 38655893521)) (.fork (leaf 1010224360840251973481320841240) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 119311441764563)) (leaf 134702322458677)) (.fork (leaf 42686259806) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 43433863536647)) (leaf 4505997)) (.fork (leaf 53959077) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53331750395921)) (leaf 141304224555201)) (.fork (leaf 66527500738601) (leaf 4522489))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53975463)) (leaf 113811198828687)) (.fork (leaf 51138609226) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 22541666164743)) (leaf 48699171)) (.fork (leaf 4292907) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 112713163448397)) (leaf 125909315919971)) (.fork (leaf 35738356211759) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 1247920940039705221737177874552)) (leaf 64328209031237)) (.fork (leaf 95117218521101) (leaf 55417431))) (.fork (.fork (leaf 56548065) (leaf 69825498701855)) (.fork (leaf 668530540958600925356459376646) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 7147429601283)) (leaf 53778831)) (.fork (leaf 4489697) (leaf 53002939))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 72018481422339)) (leaf 55056939)) (.fork (leaf 437334549187) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 119311307448473)) (leaf 40134925950983)) (.fork (leaf 1049843277800734667185862017064) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4571567)) (leaf 4522465)) (.fork (leaf 473846227747) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 85222151577731)) (leaf 139103322218701)) (.fork (leaf 44535388905489) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4563499) (leaf 53762445)) (leaf 53331750412365)) (.fork (leaf 101716972740661) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4366867)) (leaf 461765157637)) (.fork (leaf 641) (leaf 437737251523))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535120011273)) (leaf 141304358985919)) (.fork (leaf 615) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 47596229)) (leaf 4210987)) (.fork (leaf 53205321) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 68726792429613)) (leaf 96218475782191)) (.fork (leaf 931005867408065628105368862776) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 1178586625400023222798062420060)) (leaf 413038174977)) (.fork (leaf 131403384741935) (leaf 4260175))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 831958574674898568059785117712)) (leaf 35736342700049)) (.fork (leaf 123709622493385) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4489633)) (leaf 4440573)) (.fork (leaf 68725718556701) (leaf 4522461))) (.fork (.fork (.fork (leaf 4407727) (leaf 54843921)) (leaf 4456945)) (.fork (leaf 55530505150469) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 577)) (leaf 4456927)) (.fork (leaf 464449839883) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 397735486167) (leaf 4489627)) (.fork (leaf 5014110) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70925010280481)) (leaf 4497955)) (.fork (leaf 134704738771141) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4538837) (leaf 53025075)) (leaf 4596271)) (.fork (leaf 76425118900227) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 72019286745091)) (leaf 4588001)) (.fork (leaf 688339998553290462583100424198) (leaf 4407751))) (.fork (.fork (.fork (leaf 450892194535) (leaf 56515293)) (leaf 4268551)) (.fork (leaf 437603017411) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 66526963769429)) (leaf 123710025179351)) (.fork (leaf 4522423) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4465183)) (leaf 118209782210711)) (.fork (leaf 50026437) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 649)) (leaf 4407799)) (.fork (leaf 132503030833297) (leaf 4276531))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4456849)) (leaf 827006209390692394298373619726)) (.fork (leaf 1064700371365736244199323451438) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4473337)) (leaf 4440531)) (.fork (leaf 4210971) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 124806046703747)) (leaf 26939175854089)) (.fork (leaf 16079734143533146123) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 16084304263614980227)) (leaf 396124676821)) (.fork (leaf 124805644050563) (leaf 466194883345))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 106115288703129)) (leaf 4506089)) (.fork (leaf 72019286728707) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 66524279136309)) (leaf 35737953542169)) (.fork (leaf 464852542219) (leaf 4571545))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 1158785629363652716749034913876)) (leaf 51894441)) (.fork (leaf 85214231748619) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 64328745918563)) (leaf 52231030431771)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260119))) (.fork (.fork (leaf 4325683) (leaf 172)) (.fork (leaf 141304358985975) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506789388489)) (leaf 40134925950981)) (.fork (leaf 49665945) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4522401) (leaf 23641312026627)) (leaf 841863303177095435342177665044)) (.fork (leaf 4506031) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 14844950634499)) (leaf 4325661)) (.fork (leaf 140204578660475) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4538779) (leaf 89619258433539)) (leaf 58384669)) (.fork (leaf 52883652708) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 52642485)) (leaf 57088803)) (.fork (leaf 4334095) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57629541)) (leaf 139105067180253)) (.fork (leaf 4227429) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 70927023808609)) (leaf 57727112241161)) (.fork (leaf 123709890896077) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 114912724082765)) (leaf 43488321625)) (.fork (leaf 114912724033613) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC false 15 6 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 881482221023039860632889884708)) (leaf 1247920940039705215139034103928)) (.fork (leaf 105014032031895) (leaf 53957525620))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 46173003905)) (leaf 70926889394241)) (.fork (leaf 11545476112387) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 105014032031887)) (leaf 629)) (.fork (leaf 4407767) (leaf 39192829977))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 135804116066455)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4309265) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1257824460501553204927940493436)) (leaf 1005271996146377638875499642902)) (.fork (leaf 1134023806189555049689116655690) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4456857) (leaf 408339981045)) (leaf 106114751766697)) (.fork (leaf 593) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 112706183602251)) (leaf 1030033819615609697566438064160)) (.fork (leaf 123709085556881) (leaf 49649559))) (.fork (.fork (leaf 22541129293831) (leaf 990414902064898750246649135120)) (.fork (leaf 53331750395977) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57809787)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4473237) (leaf 460288582399))) (.fork (.fork (.fork (leaf 42817151055) (leaf 88521357615247)) (leaf 103915996749877)) (.fork (leaf 138004481728715) (leaf 51517563)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 43435608825863)) (leaf 130304007577645)) (.fork (leaf 1079557465668652625655670014100) (leaf 44025258081))) (.fork (.fork (.fork (leaf 122) (leaf 1188490447982663666200514658400)) (leaf 55433817)) (.fork (leaf 4342093) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 56154801)) (leaf 45501833335)) (.fork (leaf 4587981) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 395990442709) (leaf 29139004465157)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 400688636641)) (leaf 85214231765019)) (.fork (leaf 4432411) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 841863304062557166928214392852)) (leaf 68725718491165)) (.fork (leaf 68726792233005) (leaf 52078248024))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 139105067032699)) (leaf 55253571)) (.fork (leaf 106115691372719) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4260167)) (leaf 69823350956087)) (.fork (leaf 112711552868493) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 445120127705)) (leaf 4456879)) (.fork (leaf 693292364427837485998026178580) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 980510172086854270676569718796)) (leaf 5218911)) (.fork (leaf 1119166712108040132263515553860) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 57482067)) (leaf 1138976170883411369896697167948)) (.fork (leaf 990414902064898750246514917392) (leaf 133))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 437468783299)) (leaf 14844816416771)) (.fork (leaf 665) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 55040553)) (leaf 1109271653573455062324326301760)) (.fork (leaf 118208171548823) (leaf 4440469))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 14844413698051)) (.fork (leaf 457066963705) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 85214097530899)) (leaf 4506061)) (.fork (leaf 732911281978543932467369525284) (leaf 48142047))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 97318389293101)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1228113899115946189564484649072) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4211019)) (leaf 53332555767885)) (.fork (leaf 44) (leaf 4522487))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 99517815234611)) (leaf 132505178595473)) (.fork (leaf 4424149) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 40266702889)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 4473289))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 69827109511223)) (leaf 473980461859)) (.fork (leaf 56908557) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140204578889967)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128106594902153) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 4424097) (leaf 585)) (leaf 15976151900248694787)) (.fork (leaf 434515632827) (leaf 46977351692))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 466060649233)) (leaf 408474215157)) (.fork (leaf 48322293) (leaf 4235779))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106115557138605)) (leaf 4489727)) (.fork (leaf 4473335) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 130306155323469)) (leaf 121510330736837)) (.fork (leaf 141304358969569) (leaf 57826173))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53332287348761)) (leaf 122606218076311)) (.fork (leaf 132507057627309) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 76424849481731)) (leaf 127008023060679)) (.fork (leaf 4530727) (leaf 53401953))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 132506252353737)) (leaf 470758843163)) (.fork (leaf 57729259741193) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4563499)) (leaf 53942691)) (.fork (leaf 4325697) (leaf 4505999))) (.fork (.fork (leaf 88521357598865) (leaf 48185458718)) (.fork (leaf 4407759) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨(monoC false 8 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 441898509007)) (leaf 47235773)) (.fork (leaf 1119166711812874212685653246020) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48158433)) (leaf 4571537)) (.fork (leaf 18143888236565) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4358445)) (leaf 114912724066449)) (.fork (leaf 50601672770) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 140200551833759)) (leaf 51541311568)) (.fork (leaf 68727329169461) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 136904835670185)) (leaf 51320931)) (.fork (leaf 53795217) (leaf 58384695))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 120406926254107)) (leaf 25839664226311)) (.fork (leaf 4424105) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 30239724216359)) (leaf 105015105904687)) (.fork (leaf 99509359501333) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4587973) (leaf 140204577906811)) (leaf 123705863905425)) (.fork (leaf 141304358772929) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 26)) (leaf 411427365627)) (.fork (leaf 1010214688548219814063071363096) (leaf 4424141))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4268551)) (leaf 871577492225609516479488393296)) (.fork (leaf 136901614297269) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 461630923525)) (leaf 122608365592731)) (.fork (leaf 4235779) (leaf 4424081))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 657)) (leaf 56351433)) (.fork (leaf 4227373) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4489713)) (leaf 439079592649)) (.fork (leaf 64328477483107) (leaf 4227345))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 633)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 133606435217507)) (leaf 4571547)) (.fork (leaf 52212482138) (leaf 51272843340))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 50735906884)) (.fork (leaf 136905372803303) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4260111)) (leaf 569)) (.fork (leaf 58384665) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4424189) (leaf 69825364418639)) (leaf 95115071070253)) (.fork (leaf 141303956250817) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4538849)) (leaf 46843117578)) (.fork (leaf 4522451) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 51129505521691)) (leaf 4407803)) (.fork (leaf 635) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 57072417)) (leaf 66526426865737)) (.fork (leaf 4473239) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53332555702301)) (leaf 414514750211)) (.fork (leaf 133605897822307) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 15971647750865510403)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588017) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 4489665)) (leaf 440690401997)) (.fork (leaf 132507192074449) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 990405230067978467210733617168)) (leaf 98)) (.fork (leaf 1064685864255900868649226977326) (leaf 55777923))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 403641787113)) (leaf 132506789159081)) (.fork (leaf 70927023611969) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304224686305)) (leaf 436126442177)) (.fork (leaf 69823216672815) (leaf 4587993))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 85218258296859)) (leaf 35737416605713)) (.fork (leaf 792339658304644129070137081888) (leaf 48715557))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 53286355050)) (leaf 1084509830362490931464203714614)) (.fork (leaf 140203907735727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 130304812884013)) (leaf 136903762026697)) (.fork (leaf 47797941) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 56875785)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 4243757))) (.fork (.fork (leaf 67626206978075) (leaf 4309291)) (.fork (leaf 58186665) (leaf 4489647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 762606125262424593148619816980)) (leaf 129208120270947)) (.fork (leaf 42334217707533) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53332287234073)) (leaf 123709890928845)) (.fork (leaf 1188499817268455153417153937504) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 42334217674757)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53330676293663) (leaf 442032743119))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 54499815)) (leaf 41877512257)) (.fork (leaf 57449295) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 45099130993)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 4440517))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 47380054034)) (leaf 53582199)) (.fork (leaf 4555201) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 139104664461493)) (leaf 101717107974313)) (.fork (leaf 4456905) (leaf 4342033))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 58384767)) (leaf 1168690358751333830316596461656)) (.fork (leaf 44533509398537) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 124807791796355)) (leaf 53332690001951)) (.fork (leaf 70927023349823) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 643)) (leaf 54122937)) (.fork (leaf 1030033819615609698666218127392) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1242968575382764907675556167798)) (leaf 4358529)) (.fork (leaf 53823291506) (leaf 4456873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 1030033818471898054197563752480)) (leaf 54335955)) (.fork (leaf 55401045) (leaf 4309323))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 97318390276241)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 54483429))) (.fork (.fork (.fork (leaf 50976825) (leaf 66528305913909)) (leaf 46440415236)) (.fork (leaf 4440461) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 1049843277800703140339202981928)) (leaf 48588161060)) (.fork (leaf 631) (leaf 24740957921293))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 5021748)) (.fork (leaf 4456887) (leaf 49485699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1a519ca3316d12eee5b4827516d52ee60618b68976f256c5b44bb58c962da25d9c2e516d12ec63e18b68975f24fc31880d0975b18bc26e85310e4208e442d814d101a220c5d5c3fb00e12ea65ba8120974f2b2c5678ada974b0d542604b5b96b6151c15f4b85970a2dfc2738817128602d42af897b16c92dde1c58b7703b12e8e5ab89a502f20ad41c184090ace2e7c27c87c112b223bc17b8ba1166e1b3439a894b0d1227042e0845e974306d4587822d03b12e7e5878b9d909e22b40ec4b9b96ae26945398a71049205e43448b5e97332dfc5108a1f14322e6450f8a19172209e25ccc95f155609e42f3869f01692e5e4a18b958abe25ea5c9c9f9040d2e465bf833d016a1cf434f855f0bce25ec5568b8f84462e225c6c5a90ace1024019838304be0afc0948b0d097207625c5c8e30bba09ea5c4c913171227844f1888d091e01ec2224b8996aa212c073877d00f622344f3848e970f2d5c4d2824902f21a245b14b858c6a2dfe0f08b838fce088c4898b811706278c4f38b7e97072e0c14e87090fce0c0c111895f00f62a542474b8381ce11144258b5513c222345478a91091e257c30183030e112e064f289e916ff26645aa888d16fb1df44254b7b946a25925bcc2b5070610225bbc4b90f012dd6201833d01fe1c944cf8585019623ec070884096e7100c5578b7296df00cc12f887b16de21bc5828b0b16760e2c0ec82f70fda1074305834696df192427c8b030066097c094856716de10241a38383083a0afc59c82f69607213c2d488ad0f022c0a5b9c9bd005e173c2f38a1304f12dc61e3848e96df0584225860b09722c0e1c58b0303b12db6112805e96d724445b34b698bfe2d9e39183e296cb2d94509827896cb179c5558279142a257a5b1cb2d16662d861fa8a6f0e692d7e1fa8b2b0e692d7615f8b1110dd2d6e49a8b5991822d5e4d2832896ab19ec2bf4b538d1e14225a8c32d0a112d3e4028508969b05ec2844b4b918e14225a4c5c30a112d1e3968508968b0fcc2844b438a9614225a0c1cd0a112cfe4b88508967b08442844b3b8a120ed40cd4b398a1224140cd4b378a120a2c0cd4b358a121d940cd4b338a1210c40cd4b318a1220ec0cd4b2f8a1214340cd4b2d8a12067c0cd4b2b8a120d740cd4b298a1202e43b14b278a1225243b14b258a1218ec3b14b238aee17ca590c3a70be52c7e02b85f2963b1d8c18d850896371d8c3fa850896330be43b14b178ee21d8a58ac763069e10ba589c7630a0210ba588c76311ee10ba587c7630bd210ba586c7630eb210ba585c763083e10ba584c763019210ba583c7630ca610ba582c76305d210ba581c7630f9610ba580c509035e035257fc50906da035257ec509002a035257dc5091392035257cc7630eda0d6a57bc76308720d6a57ac76301b60d6a579c763107e0d6a578c9270be52bbe16985f295db1edc2f94aeb890a17ca574c12d0be52b9e43f85f295cb15ac2f94ae383da17ca570c6d10be52b7e1d085f295bb01442f94adb870a17ca56cc5f3006a0a1a56bc5f312de0a1a56ac5f30cb20a1a569c5f309360a1a568c35b013a1d8a567c35b12661d8a566c35b0c421d8a565c35b05661d8a564c4b701a92b1e0af80d4958b22ac06a4ac38b4e0352560c22b01a92afe38780d4957b0f4406a4abb8102035255cc91b01a92ade30480d4956b106c06a4ab381aa255c41b4ab181aa0b8441b4aaf81aa123441b4aad81aa222441b4aab81aa15e441b4aa981aa1dcc1ad4aa781aa037c1ad4aa581aa210c1ad4aa3867617ca550c35b09ca035254fc35b11aa035254ec35b0b9a035254dc35b026e000254cc35b0ae2000254bc35b0dae000254ac35b074a0002549c35b13160002548c35b0ce20002547c35b06260002546c46503352a2e0e9819a95130e240cd4a8792ea066a542c65d03352a0e17a819a950301b40cd4a7f8522066a53ec769033529ee21a819a94f3066c4eb850894ef066c35d850894eb0d440cd4a73833609fc2844a71833625a42844a6f83361f442844a6d87b60a1a535c08d050d29a6491828694cf185c1434a658f1a0a1a531c4fd085d2986479842e94bf09dc2174a5d8eaa10ba52dc42f0afa1d8a52cc1ff085d295e0cd812f106d29560cd8881106d294e0cd856d106d29460cd81ef106d293e4dc8286949b16bc1434a4b87b20a1a524c613050d291e1548286948b1e1c1434a43850e01ac2f94a41850e241c2f94a3f8bea0a1a51ec287051a17ca51dc2870a1e17ca51cc287034217ca51bc28713aa17ca51ac287019a17ca519c405050d28c62798836945f030441b4a2d931e20da515c317106d28a641b871d01a9289e41b808b01a9289630a8836944720dc3c580d4944320dc07980d4943f20dc29680d4943b20dc1b980d4943720dc01180d4943320dc4d780d4942f20dc19880d4942b20dc40380d4942720dc26d80d4942320dc09e8000941f20dc4458000941b20dc2bd800094170a1c17e85f29413053c1434a07913e0a1a502c59d050d280e10f828694031bfc14349ff8002242c41b49fd800217ec41b49fb80020a6441b49f9810600024fbc91d000127d6306800093e71a2c00049f1865600024f7c803000127b6000886706b527ae00087d306b527a6000889306b5279e000858d06b5279600083b306b5278e000806906b52786000890306b5) (q (ReplayFast.packedGroup 6 0x1acc20e803b075216dc45b8459029a1a546894d198d2a0ea468bc5b708b1345640684f910b6192439083a9132616dc45b87c108b2053441386950076344e12883a300e1344634a83751a1f09440384c0387062d640544d0192b21acc01d4a8591ce1ec2685c5b7116e11640a686951a16094414a8070988b0b4442e85db0f3a1dec5b3887111d6278c51a89650eb624dc49686a30bde092c28889e11876284c40783fd0f6a311462b8a190a6618f454285db0f3a278c51a89650eb624dc2f7824b0a22278461d8a13101e0ff461f86f30f6a27943b58a19121e29d2542c8dd18d629d402a8a85159a278c51a896504fa0fc43268bbd149e253c3a589e10eb624dc3798c3f14262794149876b00de296452d8a3713e6108c15b834b18be028c2f88a19175e1e641868c610e2a2fb44158c6917b231c42f7824b0a22176c53a8a7903620d1427882690ef62d9c43888eb13de20b43bd8b6710e228dc51a8ae3164200341e9811502c612ec16d8953039207940988433009a0e744e587cf02b20f2c1de87c70bee105c13684f5002e03ac3038227009211f42e886a1181a18ac4aa86d9062a022422b8691119a24e457c88990a9e165421b835312d61bac68080dd15b61344601892f0a29343627786729a1725cc607865a9a131dd428184209a0f10840a280629a0b0dc40b14d0396622cec1fa8b7990de2d5c5bc85669a03309c57881f095f32aa457c8aff1652068a606cc0b181a2b6a67fc0ed11dd33f60b1837103c933ee47d8cf98e4a032c2c2899e99ef13e44ac4cf58f0213e25aec1e902522d742044cf383922b6a678c7ff07d2208c00b80eb0c0e056c1cc87af11b615040828099030a0c9416680dd03c62b5425987c7122e105c224826d06de1ac2670c0731322338437c4c4593c231140804cef90e2156452788850dde33b60fb8919147d33ae2f68ce992c6081433f83e51709339e4cc888c99cb0afc588cb1110dd338e277819c99c31e6c16f4c9d90e22d9c3bd8c4d15e2070443489cf17ee327266fc3af0edd33761aa887699b711fc0924cd9809a2b640c84cb5954632d266bcbfd032d335638081430225334e11d8cd19082069c3ba8830999f29dc1dc4b9188761ae40d34b7f96fe2e4434f895f1556179a666ca4f176e253c0fb4ccb990e257a664c7251082267c663c0e10b0a23ec0654a8f951e123a662c55f0e7a09e2661c8fb198303844204c939926277265fcc63088609e401d8a4f176e1c2c0fb4cbd98ba0a544418bf9029532ee6568876995f293461e8a17079232bc3704cb986be050c4474cb798da22bc2f0898096e3308441a4b8193d62dc45c04b65867a199c1c9855f12861cf434f8b64994f31345708127194d32d632a8190996721c45b34cb191ce06a2657c9f5117132b61aa89dc99571e6c4a24ca98ede3074653c16f1051329661383c90e161dbc2f284bd0075328e4358c2f01513286092847f0b05327e1b883e6993b20a426b8ada9937239c1af4c9989de145a64bc77b16cd32563cd81d099270d540074c9186ca11fc0054c8f93ba0d544e74c8d871a2a6c14b4b97942628542f3895f0d3e2e5a645c9430abd322607f833d16fe1cf434f855f0bce286c549895f1712321e4bd8222970b14fc5c28223190b2a4c54b8b8899070e2c0ec88ad01d92d764378b11165e2cd45ae8c750e6a29bc6404b5d84920ad41c18b5c99030fd415f8b5718ff0ad41c14c7d98ea1cd263dc249056a0e0c204839f0ace252c43789c1165e31e622f85c107e931de50a8a13155e2ac455985e712be2e24420822312f6157c4a1869f01fe1c944cf8a9b0b0a0a5c065855511f61bf40704c75934a1a225abcb5702f12d665ac809e96ff02d45bf4b8390ea2e0a5b3c23d16cd31ce04a892a98e318741564c6f8f26116a636c0f910bd31ae29c81be98d30dec0144c67936e1a6a632c3391029318e270818298c3234c2e54c5f84aa1cea62ec4010161316e49f863098b30b0c3d34c5788e2046a62ac38f0079314e4bb866098a30bfc3ef4c4f89560542626c8a10b3d312e110870298930f0c03c4c4781ca211a622c51d0359310e1b580129883271c3554c3f8682207261ec8e30bb930ee132874c9873103c05f4c3789d22daa61ac18716d530ce46f8b6a986317545b54c2f8e8e2daa616c67b042d30ae33d86f4985319ec1dd4c2796d60f842f94af195e22daa612c53516d5308e0dd8b6a98430ddc5b54c1f804a2daa60ec9b316d5306e34b8b6a98330cdc5b54c1790222daa60ac4df16d5304e0c08b6a98230a6c5b54c0f96d61ddc5b44c0d96d610f45b44c0b96d621145b44c0996d6146c5b44c0796d606ac5b44c0596d60da45b44c0396d600445b44c0196d627145b44bff96d61ca42f94bfd96d60fb42f94bfb8cf601d25fcc5f916d52fde33d89ba97eb1b245b44bf3872e2da25f8c04716d12fbe4bf8b6897db19ac5b44beb860a2da25f4cb6900560a1a527ca4f16d12f9e5b4869d050d2f964a08b6897c718cc5b44be1858a2da25efc7a916d12f762398b6897b704745b44bd990e62da25ebc55b16d12f560ef8b6897a70e445b44bd196d61ab45b44bcf96d60d0c5b44bcd903e2da25e5cb6909da2daa5e4cb690e9e2daa5e3cb6b08222da25e2cb690c822daa5e1cb6905ae2daa5e0cb69130e2daa5dfcb6904b20a1a5decb690e7e) (ReplayFast.packedGroup 6 0x15d424582b704961f142c88a3f14d62962691c8711a322d9c3d1877a9a3f117c5afc3ef0b8220045af4cf1823e21e44cd4ce18dd22b8c58382bf07060ad45ab83f5184e32dc4578c331a4b049443582670c49349e056880d10b61c844c98959160613e258cca1916dd34665278a1913e227cc4f789e303ee15d424582b70496221c02588a91513315436d4c379a5a2d6c056880d10b61c844c9895900361acc20e860b07520e2c2db88b708b2053434a825100e201944848c36981b1ba45718c27196e22bc2b1895306fe1524231886b181a2a7654e8bf6975f34bc6968b5b04e607f4056880d0f2216dc1d4841d068e006c305803b175e0e2a622ca4f13e627bc5de8a3f188a225c62a88c3073616925d7c16d015a20343c8861b09861a540a6825100e224244b38c36988b293c50c89f313de2ef44f18a3f076e225c15b88c3110e0e6c36d85a499db293c2ba83b719d92c6e63d82bf165a2c6c5884d3f98f60afc6728b2d1637159c58d83f4946f02b4406885b0e42264c3e088ef16622ce459d83f5057e21bc2e0845f1382252c3668ba0946b2a6c61d82d10f6a14cc0dc8a350f3a278c4b28423056e050451b89f113de293c2ba81f70e96176c666863d16ba30e414b8d3b143234fc68182f71a26112c25c8b0f03b134fe056880d10b61c844c987c11a7e2e7c27c4d3f8c920ea42db88b708b2053434a825100e20e8c01d8b9f104d34ee5668d3a9a072ce468182be946f2a6c56689e3146a1e744b281b1068a13c413486450ae6278461d8a130eb624dc40783fd0ef62d9c43889f1037227bc5278423056e15d40fb88eb0e96176c6318ccd0bde092c288827d07e219342f886d301461a8c3f0892d06960c340a08a3710ba14cc69f8c51188a30e416887b5052e34ec6288a190c7a27944f08baf14ea2a240808a5902ca1f6c61c8d1918ae2ce415f8d0315fe2bf458c8d269a3302b4406885b0e42264c50c82f712b213e453c8c5118ae1dec5b3887113e62ef46368ae31642346408a85971a4a2634225871b068e1acc3c4841d007600841d486dd02fe16dc45b84a90e6211640a681d50d2a128c12880d900e227642338295173a17dc213820b19c22b8c006877b16ce21c4590882d149e27c44f78bbd13ca31945458a8d16d22b2c5688b13162a13fc337836110de0afc6788567018a10246078c0907060ad45ab8d1f07e9338646e8c6b07a6058c25d82db12a62c4c58a81e5112a26044578b3c9a7f278c51a879d12ca09f41f8864d146e108c15b81410eb624dc35185f10bde092c28889ef037215d466689e11876284c40783fd13e2293c0fb8c630bb61d2c3bd8b6710e223ac566863d05a21ed4299885d069624ec69f4c3797fe30dc4058ce09a772e142aa86fd18ee34ec56e834d0482267c2c280cb11f603844204d3b8dfa2dd44f28d3a9513315c62f890f03962a2446e4b1995c61dec5b3887108322c641e98d051a45343e34a8d0e9a7b14bc45d834c9a4f2bfc3bd8b6710e2349c16d83871a160ea43248b9d09f1349e056880d10b61c844c987c115fe2b8c628877b16ce21c40b1869307a62a4c5cf85c509f2209c0a3864900760ea445b8d0b029a074414a895305be1b944c8807f00c12c6e2e0840908be1a9a69fc29718722b8c69f8a1913ca2ebc53a8a5914f21dec5b3887116422b8c50c89f318722ef4056880d10b62c6c52d8ae30ef62d9c4388aff16622ce459d8d2707ea0afc43783a916ae340c32484f9109e2e7438884190d9a0f4c4a5816313820b6c3118d3d1a452c6e17b8d191a4a112c1a38b1b083a31ac1d483d30b6e349c45b816308b22aa4594814d05b61a5469c863704a22a745508071052a1eb26a0c4090acd34fe4f285550dfa2dd463b8d3b95262a5c54c8b8912be34ec11182db12f60d5c23b875719862dc41a64d2596ba296c3bd8b6710e22c845718c6d09720764585841910de0f4c5c6816316b20b6c0f28d3d00992c6e62b877b16ce21c44f08347083a0ea458d8d2718ca2ca446e8d2518be076a69ecc6907ee20ac5f680a899872e14120899f0b0a330c0654c77952631da660ccc111f534ee6758ce90dfa1d4c0b1822f10822ad428c80e1063a08740c98d2b034d34e61a3841d075216dc22c86950ef62d9c43880ad1a322c6c6928251101a01c442d8721116e264c0a68959052a1acc0fc803b0f7a157416d87531569346669687cf028e00ec038801b04a2107468c4d37984e21aa69ac79b0ac52dc65fe8b70963716dc22c869515c61dec5b38871015a349c128880d165201c442d81470e4222dc4c9814d12b20a5435981f900761ef432382db0826058c2c7820307a6018458d88af1679347e457806110d6347c3724d3386e20aaa692c0ad101a216c2db8d27116e116455481a3029a1a5406b825105b601c43de81471a4934c60a2806311752da66248b6896d725644c94b69878a1c145b4813316d534be4e68d2d85422d6e0b08b5d96ba097c0198b5b170e0ad2695ca4f18962ad40b7876f1a532f4c2c04d278b6e116434a80ad1a16094440681d100e2216c4a98147116e0b7c0a68d25852a07e2691c5a908962c845718c6d070e079468583a90c9213e43598b9d007610643e7804c9a4311dc3ab4d1f8f36118a685c0ad101a342c42d4d1d8d2a1cda68dc01b0075344e056880d10b61c844c98959068e))) (q (q (ReplayFast.packedGroup 6 0x51c29784191975356e0328d489617135458d880d10b61c844c98959173a13e265dccbb00992c465b18409073e159c4a58b1110de2c2c15f4d59917603fa6abc89d1985355655a811f00c134f654b8a931712088c54c8a19173e13e44ac8ae30bc20bdc5578afd16022e5c420810301fe1dd41f3850305b610840f28145009a018c69e4d539aa20d1c324841d09f20bdc6818b9e9aa32c3c2258b5d03b1353e62e89da9a9716c46a589b49a9b13bc0d24d47891215bc6a34d4b81c612a26a4cadd17fa17842978cbb0099351e0a682d5007534ee6378726965f16dc3c88218970f2d643118b57170e0fd415f8b2f1a7535066a0886e9a8b261447084c69a87131c69cccb90bc92ca642087750a052c3605483f516ae188a51bc0610702266a5d1c73516562ccc59a83f5057e2e8c4374b5b96ae2d6c1fa4ce5815a203442d88b7029a0a5432387670a9a07e46858551181534966138ae3115e349465b4cf78b6e116434a825100e202b44d886f7101a216c45b8d0b029a153414a8413016e34d2554cb13174221bc5c68a6f16c62aa420482f70ace33da63dcb9f09f12e363e088ef174213546768b1b05ee33de5cf8cf69a13018c08b81450b363422554cb3716722cec39a82bf10de200436683ef15512c2e4e08b35186f117c39a880107dd2d8e26a8249056a1a9c1c1845f057e0fbc2e0880116c5338658d85a908960d1c324841d09f20bdc4278ced0e2134d623d8ad9024533ae28c8cea99d3064c6744b8584822e125aecb5d097132ee65d8282975721e44924d2d8d6634b401d885b0f7220345d54c8396122c3c6414b5f89aa2d7a5d3cba710c9346e4a589c1057d348e69189909867034c001847f0d792ffe14b85550df932f66138b23186a21ac65e82b9160f0d542a64b03984223845728619106a1fdc68ac47f00052c166758519108134be6338699150e06f2622c76f02fa0eba544ca4f143227c44f989ef13c629b42ed8a8903ed34ee43783831a812a262ba848b056e092c443804b151212d2691c41519c623fa676cb3116722cec1fa82bf10de17043668aa988be27044a54a3590ba14cc51a8aa919da348c6768bbd13de27c429981b9146a1ed41688c3b187207742dd8cef088224dc2488d3a9a4721c45b38d230ef61d2c3d18c4514d634bc27c8b7796ba2c245878b7694cf20341fd4d2781ee0862696c3470d66107401d83a903ea22dc0a64b5b82ce337a697cd2f19d628643da863d13ca155437e8b7518ee0bdc4ac899315262a5c54c8b8912be088c4bd84770eae2eb41c683bf0a322102697ca9b052d34ee54d8acf1a760a5a676cced1a461d2c6978b5b1a5a33b44388b670ef61e8c056880d10b62aa45de89ef13e214cc0dc8a351a4e286442e863d1a463114631894f148629ac5338b051a2a340c5814b0585ee344c139844b0c1607f42d4838b160a2c1c5ff886f057e2b8c2b3840907060ad45ab83f51866346c34a825100e2202c69a8ce10746086461b814c9a6b00ec00d841d075216dc45b8791029a086448485e100ca01cc0268d350df130de26187909a3734bc696827303fa05b422c861b0b6e08641d48ce11a36107268acd15015933b65548533037228d431e8bbd13de27c467682b70f8a318452789f3186e2ef44f789f119da0adc3e28d27149e2c2c50c89ef0b22126412584d50916092466682b5171a02b4406885b0e42264c3e088ef16622ce459d83f5057e21bc2e0845f1382252c3668ba0971b0bdc689844b0b522e3463d8ce4961728fc5358a58986f31743a581f702720fc414489db17ea29625d3c73510021caa554cbbd13de27c429981b9146a293c554874b03ee15d424582b704961f142c88a3f14d62962691c1b910ba348a554ca350372217429987b505a230ec5548ba7177a27bc4f88c3903ba16ec6778441126e124461b8acf1a7530de54d8296974f21c45b3877b0f4631145218ba715360a5a5d3c7b505a230f44f78c3913ca155437e8c7716ea2a4c54b8a9915962b345678b8912be088c4bd84770eae330c1a68add18422dc41ab86bf00060b6c4a982670ea60dfc2a487f717ee2b6c6048ba715692ebe20e83a8974f186455b808e9817316c57c4b6f888216ec0ee4aa9977a27bc4f88533037228d46938aa896330d543234d27949e29b42ed8d19947e07dc2c8870d09152aa651a8a4f037214cc4f78bbd155233342ba848b056e092c3e28591147e29ac52c4aa996ba02b4406885b0e42264c51a8a1903722174299863d187a30ec4f78c3915521e8c22085bb03ba31145218a6b1a32318c6938a191662340c1fa8b57056a2c64056880d0f2216dc5b783a89633086458c80ad101a216c39089930f822c0c4134b1980762b8c2f08b0115fe2bf45598aaf015a203442d86e902060f9c16d802d038e07241c383b117ee01844cd898500622c641d488b7029a2fe41798c0b174d349e17b895909f2349c5d78219186e00ec5858b5b16ba1ba457180ad101a216c390899312b213e4670838b0c161e041a384b9083a0ea445b814d146e2d5c15a8383057e2c340ec4a3787ea309c65b88af186a3492585c4090ace21bc5828b0b07161e0425c81d8955328d40dc8533177a27bc4f88a4f15522ef44f7877b16ce21c45278919147e126426a8a19146e0bdc69f80ad101a216c390899312b22e7c27c4aa983ee) (ReplayFast.packedGroup 6 0x155437e8a9912be2a5c5c4822312f6330c1a687b516ea11dc3ab8c2115ba30e45668acb106a277420989cf06ae0b6c2c780af02c61d4c10e8b1515a22b3c51a8c3d140a0afc4e0845f197622e46788b0b1ac216ac5d189930c5e13745898b1515a22b3454c8a970e4203dc10c882519c203ec3b78af11aba2ad269ec22f10822ad4070816f063a33a43b781a7149a34ac4b68c6d16b1325e2ac8c969aab0ad439a8c750491354e0888a3e96b3286463b82f7160a0efc646862f09ba14c4048867505c623bc5d08b1310de1b344a58b15057e270422f84d5163617045ac8b1f07e92e8e54c8a9714320bdc4ac84f9173e2c6c63a8ba301f61dbc5788d5d1569338650c884102e22ad40708c271aba33a43b7837d19c133c662c8a1918ee0bdc58283bf191a18bc26e8531012219d417188ef17422c4c43786cd12962c5415f89c108be0b444f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d44ee841304060d5c16d87530c7a28145db8a4f092225b449b84d5171a221458d85c1132607dc5cf83f50e42318c413885b01ee2ad4406833504320fec37b807116462d64342803b0f7233c26b0ca1905ee2c545898ad1159e2b3454c8a971616328c2d583f516ae0ad41c184090ace2e7c27c895913261c8407b8219104a2cf265dc3ab0dda092c26a8b5f05ce170458583f5184e328c55a80fb1aba1dba51aca350ab22d9c3bd88c90f3a1e8c0dc85330f6a0b4431e8c39140a2edc5278bbd197628d42ac8b670ef623243d181b910ba14cc61d87b505a218f461c8a05176e293c6b08d5314d22a040fb8575056e1f1452c4d53948602b4406885b0e42264c5028bb7149e28644f28a93152e2a6454d8b8d1712257c14b858b044607dc4bd8d5307521b742db88b708b21e4434a89b104321cdc12886f7022e01c42cd84cd1aaa34f45328c831a060bdc4ac8b7709f1320e3e08c8311dd34f66308d51162a0afc3e088ef17422c4c43786cd129627046318a19171a240469e8d031636159c5c382f718ea10244ac83830d660ad46a38b5701520fd4595873510821dd42818421028a018c6a587b91a4a1d5c60384771a92100c1a68d590679352e01d82d51196352c0a64d55815a203450c8d53075216dc22c89b10dee216c3908993148635545328ce51a060bdc4ac8b7709f13396056880d10b61c844c987c1190623ba6aac0ad101a28646a983a90b6e1e4410c84590d2a094403884cd0b36354454c8a9718c6216c3908993171a25b458a82bf162621bc5678acd149e34f4681856705ee102457185e112b20e0c35982b516ae0fd46aa82d519ca104c2f187ef10ee2ad42d5804d130205bc2978c7319be355c1a64d5595c600ec4578cb703ca049416d82670ea6160c6aa4d61815a203442d872113261f044778a350ab22d9c3bd879d0a6628145278a19177a28fc24c8aa8997732ec5378d61140a2edc5278a69150207dc2ba82b70f8a29626b0ca3f0dde164424c893704962c44248848b03ee02f41318a7f160532ee65d8a05149e2ef451f849909aa286463b82f713ca2a4c54b8a9915362c4c58a8b05171a2e244af829710de0afc1df899304461554646872112f61bf4317885b16ea1374406833508ee14c407b83fb0dee330c3ab8091043201c41a68c210cea0b8c4778ba10d9a252c4e0845f0b820fd45918c6d1ab52c0e50c8c7705ee293c4f28a93152e2a6454d8acb159a2c145cf8b8912be0a5c1df84f904461554646895912f61bf410e862f13262dd466f84dd08ee14c46618757012208e41a68bad0cea05341718bf9104e2c0c01d4b59943231dc17b89e515262a5c54c8a9b160a2e7c5c4895f052e0efc27c82230aaa32344ac897b0dfa18bc4c98b7509ba1c8423b885b01ee330c3ab880d04320d3461083fb1ab601c26afcaf11ab932ee65d8c77140a2edc4f28a93152e2a6454d8acb159a2c145c4895f052e0efc1118555191a25ec37e821d0c5e2dd423b8cc30eae0d346108add106a0d5c35f89dd05b6254c209875308c6273c58a82bf162621bc50c82f709ba14c4048867505c623bc5328d5f14320bdc26e8531012219d417188ef15ba308454c8a9714ca290c527858b12da07dc6318b59070610242b38c829abf135458d8c8299472d6c585cd2b10822ad4070831d19d2069a5adca4f184e210455a80e11aba33a43b7858117a633860d38c458fba1e925acca4f056a2d641248b57188932ee5218a1918ee0bdc4f28a93152e2a6454d8b051712257c14b83bf04461554646897b0dfa08745ba847719861d5c1a68c2119762b745668acb106a277420988770c5e137450c8d53075216dc58a82bf162621bc52780f70f223384390880d066a25b44c983fb0dee256403884f9173e159c20481470a5e0c1c5ad83829977086465d8add159a2b2c41a89dd082621dc1ab82db0b1e28646a983a90b6e116458a8b13161e0bdc527880d161626c442d896d0dee1c844c9895909f22e7c58d8c75064217844c08ba318e629e466f8167167932ee1fd8d5b00e1311663a83f51656309c39a8ab5188a31340b78cba988b309c66f8c4518e6328a6aecc4d197715944144b5b98e62d6c15a4ce18c5e137456e8bfd09aa33841d485b7163603dc3c88721101a0cd44c983fb0dee256403884f9173a)) (q (ReplayFast.packedGroup 6 0x1bdc590826f0a5e0132693c8b90cee26546938a6f140a2edc5278bbd132a0eac376893704962c4444286ef05ce07dc54080bd04c629fc51f811116052e3650c82f7162621bc532845f160a0efc646862f09ba14c4048867505c60b444f28a931532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d44ee841310ee273c1ab82db015e1d4c5688acf146a18f461e8a05176e2ef44f18b8d18ae0b444f28a931532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d400182670fee277420988770406273c1ab82db0b1e02bc0b18753133a2b445678a350c7a30f45028bb7149e1bb42c5849912da33c445c81f716162d9c62c809b12621dec65d8c63152e2a645858b05077e32345028a4f177a328c0888a3f1486286417b862f09ba14c4048867505c62c4c4378add18422c545688acd15322a5c15f8ba313261c8442d880d07f601c469f87b919c203ec6a2876e99c333845a38b4f00c134fe01d8827173e34fc2b38c75081209bc29783830e6a0c1c15a80fb16ae1dbc0b383f499472a5c54c8add18422b445668ca3162a2c4c1378b3c997716ac2648ab9157e210411b80e1181233a46ae8ca91a522d625c6c4d5171a17044c98b1b07ea1c845cf885b104e203419a83fb00e232ec62c8107013624c437b803b164214bc4578306997722e433b89951976349a544c16f1569349e15b89370ef6108c5b3896519dd299658283bf191a18bc26e8531012219d417188ef17421b344a58b1513820afa694c37d1a512d663d281a69a7b0b444f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d41ab82db0ea62c141df8c8d0c5e137450c8c7705ee28d45028bb71a7a2d643bd8b670ab229946938a8907be33c2532cb590ef62d9c69e8c77160a0efc646862f09ba0b444f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d44ee8413139e0d5c16d8753043a28d45028bb714ca33c4526876f15e22ad45628d5c94cb2a6454b8a19171a264c3908a6499e321c42ac8c3d149e1bb42c58b5b917206cc0fb4b599a7a0b444f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d41ab82db0ea62c141df8c8d0c5e137450c8c7705ee28145db8a4f177a29242268b591a4e162c24c8d5503ee04445408a3e96b334f42268c77160a0efc646862f09ba0b444f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d0f6a2dd423b875718422b7461c8acd159620d44ee8413139e0d5c16d8753043a2d645d189930e4203dc10c85bd15692d6669e844d1492286463b82f7160a0efc646862f09ba14c4048867505c623bc5d08b1310de1b344a582d113ca2a4c54d82970aaa1bf454c895f152e2e24111897b19860d343da8b7508ee1d5c6108add18722b34565883513ba104c4e7835705b602bc3a9821d162a2b4451a863d187a281415f89c108be32ec45c8b59149231dc54b8a99159a2b4454d82970aaa1bf4582821d0f6a27944af8a931712088c4bd8b7508ee1d5c1688cc3069a308456e8c39159620d41ab82db0ea602bc4ee8413139e286417b83bf191a18bc26e8b1310de34f44b68ca307ea2d5c15a83830812159c5cf84f912b2264c39080f7043216f455a4b5989aa2d642e0817507ea33c45ad4d2794de2a6454b8b11173e13e44ac8ab5132616f43908d269aab27945498a9b052e155437e8a9912be2a5c5c4822312f6330c1a68b7508ee1d5c6108acd159620d44ee8413139e0d5c16d8753160a087463b8a05176e293c2c5896d03ee29fc66f8af11aba2ad2532c0f7156a16f410c4d3d962621bc16889e515262a6c14b85550dfa2a644af8a971712088c4bd8cc3069a1ed45ba84770eae308456e8c39159a2b2c41a835705b6058c3a98b05077e323431784dd143231dc17b8a05176e293c69e8a6f14ca162c0fb85db192e2edc5028a4f0b1607dc54084990f6a0b4431e8c39177a29246a98b15057e29bc4f28a9315360a5c2aa86fd1532257c54b8b89044625ec661834d16ea11dc3ab8c2115ba2b34565883513ba104c4e7835705b6058c3a98b05043a2b3c63b8a05176e293c2c5896d03ee2c2c05e826314fe16ac5818cdf0ace2bc4626840909f60e0c5a38d5494cb14c4048867505c623bc5d08b1310de1b344a58b15057e270422f83ef159e2b3454c8a97162220045cf873509f2256455a899300b61c842d580f7104a086269ec2d113ca2a4c54d82970aaa1bf454c895f152e2e24111897b19860d343da8b7508ee1d5c6108add18722b34565883506ae0b6c0b18753160a08745678c770c7a34f450c8c7705ee2c141df8c8d0c5e137429880910cea0b8c4778ba1162621bc366894b05a227945498a9b052e155437e8a9912be2a5c5c4822312f6330c1a687b516ea11dc3ab8c2115ba30e45668acb106a277420989cf06ae0b6c2c780af02c61d4c10e8b1515a228d431e8c3d140a2edc5278bbd14920afc53289c108be32ec45c817516b2162c24c896d03ee358400c8d5294cb292450c8c7705ee2c141df8c8d0c5e137429880910cea0b8c4778ba1162621bc366894b05a227945498a9b052e) (ReplayFast.packedGroup 6 0xa1458283bf191a35441a38b1516262a6454b8a350f6a18f44f98c39140a2edc4378567081234041e48a2d0e16024c5ab8a6f057e0e0c15a824918ea1cd459b82f7156a256420e86b307521b7401d85b7116e116434a825100e235545bd814d05f6337a5abcb1310de2e7c2b38409143234f4056880d10b61c844c98aa9085a162c6a8834715360a5c58a8acf15962a5c54987b50c7a27cc61c8c3d140a284c4f28d031616210417b8959083a1acc1d4803b0b6e116434a89b10e6e094408b80710f722dec30c8ac1158630246af82bf0ede0e0c44e82b501c22d5c47d83f5019616144cf872501fe2dfc65f8d189a032c4c4378b9f0ace102400182670fee2774209820306ae0b6c3a98a19015a203442d872113262aa42c586ed1aa22c5454c8a97187a293c0fb8c631a0229bc2ed8263017a0afc2ac838316ce0ad43bd8249149231d445c873518b22cdc17b8ab512b2344c5d586b31586266c01d4d0198c62e7c00182670fee2774209820306ae0b6c3a98d51068e02b4406885b0e42264c50c8d0316160bdc4ac841d0d660ea42db88b708b21a544d8825100e235540a6874b05aa1bdc01d88910f722dec561899a99bf2fcc25480050852276a65fc03b112232fc4cd4d5597f2220c30c4cbb9a0629bc39a82bf18ea32761c18249056933c65de89dd0826080c50c8d3d015a203442d872113262aa4216858b152e2a4c5c4822315360a5c5658a990f821ed431e89f3187230f450284f9104e19244ac83a905ee16dc5578afb15fa11645cb88410d2a26c407f873704a21c9408b8071133e161406588fb01c2227467883c9145a1c2c049876f00761ee44cd88910dee327452183cc99e313e432483a90b6e116434a825100e202b44d88a19101a216c390899312b20bdc57e8afb116e000c13387f713ba104c10186bf12a607445028bb7149e07dc6788c670f7218644cd8bf9112205343a586f6977b277420988630d7e254c0e8835705b6058c3a98a191a7a02b4406885b0e42264c554896d0932162c3768a350c7a30f45028bb7149e2ef46218cbb03ee313452688b919de31646aa8b0319be340453f8a811aa60eba66fcbb7140a293c62181f718c602b4406885b0e42264c50c84f919e219244ac85b507520bdc57f8b011a06176c1318cf69aab2edc50c80ad101a216c39089931552162c5028a4f188607dc6318c4d13ba104c10186bf12a607444b684990f8223bc5d08bbd173e13e46788d5512b2319c2da82f715fa2cdc0308c7319be044407d8a3f0e6a2a0463a8cec99772edc6218a05149e162c0fb800304ce1fdc4ee841310c61afc4a981d106ae0b6c0b18753160a0efc6468d51162a2c4c54c8a971a7a02b4406885b0e42264c3da863d187228644378cbb162621bc5db8c43140a293c0fb86bf12a607441ab82db0ea6354458a80ad101a216c3908993143223842b28cf1173e159c2048b0b14de02f415f803b07061acc15a895904920bdc63a8b370e6932ee3b78d55173e159c2048b031a0229bc15f8383056a092463a8735166e0bdc55a8959156e2eaa554c7c1155223ba680cb9f1aa228646818b0b05ee21e46804b03976e310c5028a4f0b1607dc3768d51068e2b3c5668d3d015a203451a8c3d1432319c66680bd067e15646818ab915762d9c17b877b083a29242d583a9117216dc49887910bc208626aacc43152e2a4c5c4822315360a5c54c84f919e2192443c83a9172e16dc07f845910821c9434a899f0e6e161408b80cb113a038447d4b0b973e2a6454b8d03156933c65db8a05149e07dc63180ad101a216c39089930f82286427c88270c92256401d83a905ee333416a85b7116e2bfc0a684590d2a26c412886f700e2342e4418d0a98ef2fcc4ed4d3d85a230e43da8d3d18860f2463b855515360a5a68cc6f717ee0f345218ada98ef31dc4f286fd16ea2a4c54b8a9915962b345828b8912be0874111876f12f62bc456f84770eae330c60e834d106a0d5c4ee82db08261d4c4e78a8910512d8622f83ef0b8220045b04b5b98aa07ea5bdc8790f722492696cb4b0b552eae35980bd04c600ec6968baa99df30f45028bb7149e2ef44f1877b16ce15644388cef16f6108c15b86770aea2d6a677c8710ab230f45278cef126e265445c81b30a423462693c6cd04592e3639080f69abb293c4208ab50eea357c41881a71a5334a43b74d2b9a56210455a8775063a20c40d34a6584de16aa53ac2b7001229d269ec2d113ca2a4c54d82970aaa1bf454c895f152e2e24111897b19860d343da8b7508ee1d5c6108add18722b34565883513ba104c4e7835705b6058c3a9899d160a08745678c77146a30f469e8c5714ca2924526876f15e22a241178d5d0991299650c8c7705ee2c4c4378a6508be0fbc69e8b05077e323431782d113ca2a4c54d82970aaa1bf454c895f152e2e24111897b19860d343da8b7508ee1d5c6108add18722b34565883513ba104c43b821d159e28d431e8c3d140a2edc5de89e3171a29bc69382d113ca2a4c54d82970aaa1bf454c895f152e2e24111897b19860d343da8b7508ee1d5c6108add18722b34565883506ae0b6c3a98b05043a31dc51a8a05176e293c5de858b093225b467881f716162d9c5408d551aa61dea693c80116221cd45cf84f912b2264c390885b101a0cd41fd80711a4e2b7462c81070136)))) (q (q (ReplayFast.packedGroup 6 0x22741e4876f15e22e5c5098b7f16b22aa42c58acf159630e461e8a0506921ad44e7835f05b6254c20988e70b1e0dfc2a484c1111e2cf45bd84bd158632fc33e8bf716862b6a681c7e30982223c3fd867d1aaa22443834ca5943221bc2b3840919760bdc20e83a90b6e116434a8737022e22741e4876f194a357c2c78ac105b622d44924ccd95c62edc50c8d3d015a203442d872113262aa42c58a05149e07dc63187b513ca2a644af8a9715262e24111897b05a233c41a68a9b052e342427c8b9f108235441a38b15162621bc2b3840919760bdc20e83a90b6e116434a8737022e166c3ba85030842051403188bb01fe0cf420184770eae330c44e863d04a201c45ac86b3199a00ec3dc8d03149a1dbc4c2896715e2350a681c7b513ca2a644af8a9715262e24111897b05a233c41a68d3d015a203442d872113262a6c14b8d0909f22e7c4208d51068e286458a8b1310de159c2048cbb05ee10741d485b708b21a5439b81170b361dd42818421028a018c45d80ff067a100c23b87570c7a094403886b3199a00ec3dc8bb71552162c5028a4f03ee318c5cb8b85133e16140658831198622745ac896d0dda28d461c8c3d117233bc62c8d031a522bc46268ca916ce0d7c23a88e7111e28da5b3cb1516261dbc5788ca906920d7c16d88e70b1e223c5b38b3c9a072b4456681a7063a1f743d28d0312492d9e25e84c6999b2edc50c8d3d015a203442d872113262aa42c58a05149e07dc3da89e51532257c54b8a931712088c4bd82d119e20d3454d82971a1213e45cf88411aa20d1c58a8b1310de159c2048cbb05ee10741d485b708b21a5439b81170b361dd42818421028a018c45d80ff067a100c23b8757172e330c44e863d04a201c45ac88b7170a267c2c280cb12da2b445668c39199a0b542ac814d16ce35543bd88b50982292416d84130ea602bc4e78d2b1aba31166248c4496b32a6c14b88410b6e2d6422c8c8c96b327945498a9912be2a5c5c4822312f60b44678834d19862a6c14b85b708b21a5439b8117113a18f469e825100e202b4406885b116e2edc50c872113262aa42c58a05149e310c0fb8d091aa21acc5c2899f0b0a032c4b68ad1159a28d43da8c390a0620c4210814500c622ec07f833d172e100c55b8abb08ee1d5c43c856500761dbc16a8a4d029a33bc5fc88831a52023c6818b58991b1dd434a859b0e6e045a681c8b5160b0dc40574d09943219244ac83a905ee16dc5578459172e210434a80ff0e6e342445d4cf195ba33c265dcb371975331e50c864912b20ea417b85b7155e11645cb88410d2a03fc39b8725022e267c44e8cc699e3279454c895f152e2a4c5c4822312f635441a38a9b052e2c545898acd159634f4056880d10b61c844c987b505a230e450c883506ae277416d84130ea6058c057858f10c6273c1018cf10eae11dc2018b75067a03fc392899f0b0a032c5b984f90d662e7c4378b050ace102468183c90e1600ec6528a6f057e0e0c15a824918ea1cd459b82f7083a0ea42db84590d2a1cdc08b889d191a1dba681cd3d015a203442d872113262a6c14b89e51532257c54b8a931712088c4bd87b505a230e45668acb106a33c43ab847716e613e45cf8b1310de159c204835705b61d4c0b180af0b1e27742098863139e080c5ba8403067a03fc392899f0b0a032c6a886b3160a2864554858b0dda2c5451a863d187a28145db8a4f03ee318c6818a6f0bb6098c05e82bf0ab200ec1c18b67056a1dec1248a4918ea22e439a8c59166e0bdc55a8d1308ea266a681cbb7143234f4056880d10b61c844c98aa90b16281452781f718c60b4461c8acd159620d41ab82db0ea6058c057858f13ba104c43189cf0406279454c895f152e2a4c5c4822312f61ed4678875708ee2dd4201833d01fe1c944cf858501962a6c14b8b7309f235443598b05173e134c4b686ed068e2c545878ad1159e28d461e8d031616210417b841d075216dc22c86950e6e045c2cd889d0eea20c4581803b1512313452688b919de316469481a71a561e9423780ab157e2b0c63785ab13360c7c5a588e502ed2a263b78b1310de159c2048b1515e21794414813f19761d4c54c8a9715113296385803b0792286468182f7083a0ea42db84590d2a1cdc08b889d194a1dbc59e8c8d95e20f5c2f24b038c7a34f422c869504a201c405689b1101a1e442c586ed146a0b4461c8c3d140a33342ac86f716ce1dec52488b90d0a24c410c8b211ab52c165db8a191a7a02b4406885b0e42264c554858b140a293c62181f718c62e7c3768d51162a2c4c5678acd15322a5c51a863d187a21bc2b38409160a29bc2ed8263017a0afc2ac803b07062d9c15a877b0492292463a88b90e6a316459b82f7156a344c55e8ab9157601845a385aa960b310c5cf8a191a7a02b4406885b0e42264c554896d1aa20d1c54d829715a22b3451a8a4f1a062c2c42082f7156e2ae455d841d075216dc22c86950e6e045c2cd889d0eea20c45ac8b05143234f4056880d10b61c844c98aa9162a2c4c5678acd16062bc462684fb0b562d1c0b38b3c960b00ec3d9876f177b29346948cee96e72864324895907520bdc2db8b7308b221043ca86950b7e1cdc6844cf199e22e7c5de800304ce1fdc4ee84130406273c35f89530a920dfc1ab82db0ea6286469e80ad101a216c39089931552) (q (ReplayFast.packedGroup 6 0x2e225c3ca9b052d2dde5bb8b8701aa22cc1ad4b87970e20dc40480d4970f0004467835a96ef2ddc5c380010b8e0d6a5c3c837066603525bbc0d502d20d6a641cc6905b21ee43c74d6198e20a02670cbef054a133a661cc4d0bc9350e6238bfd187a350c4174b7595262a5c5c482231532257c4bd8acd16ea330c23b834d16e21d5a69fcaef187a003c43b85eb054601325c7ca7314e22c6a558cc730e3134866208236972f2f9c07d8a470401322607f833d080604846448279152e2a4c5c48223153228544af897b067a2e5c20185651a412ace07f833d080604845598a9315622e3a544c87d129a1b825ceca9b052e2e7408b8a7114e61cdc5448b1b173d2a26544869497032b3456581b71846141a674c0e119d12c2e54d8297152e2a4c5c48a990aaa2c2c37e876f16ea2bac0908b810c9d2be66388bcb178e268262dcc5b107a2be25d1ca850351328e38f8c05124933b662180429aa72f6c6984a8192f616825d0c58909292d7e43c87dd07b92cd659982bf15360a5c5498b3517322d7c37e845f0aaa2704056894b101a2e8442d88ef0e422eae3e0899297332e644208cfb01fd3466390885a99bf28cc1034b5797c62f7c1a6876f113a330a680c1eb05a21b82601cc03057d2e865d086cd10dd2d7e5388a7316bd2fde6238bf6972b285c5ca80ff0e4a267c2c280cb11f603844204b81808212bc0aa8b810726257a544c45909f216dc32483a893c3039c222884b111a27845aa4b1b96362de463e4b9d95362c3c6a88297068e045c39b869508b216dc1d48649083a13e417b8b3b17392c0e38683aa96172a6c6ae82971a27155410e4d079a0e16fa5cac33d0e7a09e263fcaf1189a20a25cdcb9b18fe0afa5b2caf1189a049c4784ab195662ac4557833d16ca2e5c452827917021cf45ca895e991b019c5e487fc99f7038467d4d5d99d62102695cd050d6d2d9e23f836496ff09bc3894c8981fe2d944528a93152e2a645c08c89144e2dfa654c05b0c3e08ba694cc3d159a2b2c2f58d43992620d25fbc7e516e12db65278c4d148e2f7c22a8b6c997f10ac60388fc994b31345f38ca49a0731b4590826f010e260263acc6d164209bc4908980994b21345ee8580945b2ff441a8c93171532c61af8cb11715333662089f7057532ce3bd8cb299df22743b74d098492188a5decaf10bca04fc4144b5995e20f5c3fc818c975f2b7c6268af1139e21dc27d87831301331e6268af110520e0427d4b7386aa20ca5bccb2b16662cd41fa8b79057d337666e88329a8b2b7c0b78d5e9a7323846268af1130a34e46a24aa999b6002a66accd5182132ee5d289ce96232c445378b1a967332b41014b3b967621bc59c856719761022678cd3d015a203442d872113261ed41688a1913ca2a4c54b8a9915362c4c58a8d511712257c14b8347044625ec6788aa9079221bc5b98b1310de2a6454b8a931712088c6a88347162a286460e8c210ede0d346638cc309f222745cf81170ace1cdc20486951976116417b8baf0b6d2dce3ab847708062dd45b9833d09f203fc5cf85671082102465d82f7083a0ea42db84590d2a1cdc08b859b113a1dd43b7850316b12aa66788a191a7a02b4406885b0e42264c554896d13ca2a644af8a9715262e24111897b1aa20d1c54d8297162a2c4c51a87b505a2293c5de8cf1179e286469e80ad101a216c3908993155225b454c8a9715262e241118d51068e2a6c14b8b15162628d41688a4f183a305c610834d170a330c684899f09f216145cf80cb10de21042b3840919760bdc20e83a90b6e116434a8737022e166c44e87750ede20c45268581034e0df46774bbd8eae11dc2018b7516e60cf427c80ff173e1c94437899f1082159c2c28409019632ec17b841d075216dc22c86950e6e045c2cd889d0eea140c4188421028a018c45d834d183630543b78bbd034d2d6660d8d31884234c41a64cf193ca2a644af8a9715262e24111897b1aa20d1c54d8297162a2c4c69e80ad101a216c39089930f6a0b4431e8c39143233c41a68cc31a1213e43598b9f10de159c204884119760bdc20e83a90b6e2d6422c86950e6e094408b80710b3622743ba85030842051403188bb01fe0cf45cb840308ee1d5c66683c9145a1c2c3b7803b15e21ee46528a6f14ee0afc1c182b5049231d439a84750ff20f5c0c686b5139e0d7c4a9841311ce340a652ca99152e2a4c5c4822305a233c41a68d3d015a203442d872113262a6c14b8d0909f22e7c6a8834714322c54589886f0ace102465d82f7083a0ea42db84590d2a1cdc08b8ccd198622741e4876f15be1ed44f28a9912be2a5c5498b89044625ec1688cf1069a34f4056880d10b61c844c98a9b052e342427c8b9f108235441a38a19162a2c4c4378567081232ec17b841d075216dc22c86950e6e045c2cd87750a0610840a28063117603fc19e840308ee1d5c31e825100e21acc666870b00761ee4661889d07921dbc5168b9716b230e465286b5139e0d7c65f89530826239c595847507ae340a65fc7b513ca2a644af8a9715262e24111897b05a233c41a68d3d015a203442d872113262a6c14b8d0909f22e7c4208d51068e286458a8b1310de159c2048cbb05ee10741d485b708b21a5439b81170b361dd42818421028a018c45d80ff067a100c23b87570c7a094403886b3199a1c2c01d87b91986) (ReplayFast.packedGroup 6 0x3352749c05d091e2234327804116f92d7e6208c1716bd31365f38c4d06fa1602657ca01142a32ba65bcb1f15c632da69bca770f36118c69b4a5b977e066452d4bc1978207cc3374e9194ee043c69b4e8f94ee0ae469b4e8d94ee029469b4d8594ee189469b4b25964a07146c24ce197ca338263ac7cf15c631d25accc4d0f662d6265eca770c0232f2745caa7187e0b02744caa7187e18b2593cb2718de091269dcb271a752bd65938c6f02ed31466288af50e652e4e5198c47172531966328afd01652d6e52b8b5a9d0f2f9c62686e29d0b2f9c626805e9d072f9c62683ae9d032f9c62682009cff2f9c62685809cfb2c9c63788be9cf72a9c61f846a9cf3313457884fa9cef313457888f09ceb30ec54f84c89ce72ff4623883499af311c66b4e71988e2ff42834cb595de30f465a4c5595f6318c3834af795ee315458087509cdf2bdc62a8b0104d52a76505847f0a7a2a725fdcbbb06aa086c5fd4e6d9416144c07e8a9c9cd70174247888d0cce3352734cbbb0f361bec5fd4e6794161e6c1bf8a9c98572eec2cc8bfa95e7311c5748b80989f313c5798c2a9853313c5798c28985b313c5798c2c99d3210467481a6970b0d345c280cb0b09399613c87570b9e11da5c1c2790eae1cf45c14ceb84f2173c0904c9d993a0afa643c38b00761e044134cf599ea0e2a67fccff0715349617b84a91a4a256402c4b6b96d60bda6a4cd4905c60bda4f6c9ed047205325c6c219171a321a689c2970ede344c6754d1d852e347408b4e638bce03fc34f4e61805e179a5d3cba707e9342668480a89cbf1b742544e5d8dee01c45aa89b107f5396e37b89b1015935766ae83350ded299e0388a6716a9349e4378d2703b1396645681d896bb2d740ec4e578076112c3594e558076213c4134a598e1a257452c4e538e1a0bb2728c70d0f7d393e38687cc9c9b16241044b3d82861f5459e4adb8286118456d4e4b88fe043456d4e4988fe16ca723c47f1041391623f80389c8711fc1854e4188fe1b9a71fc47f080d30461aa8077182138f61aa83269c770d5411a4e3986aa1d9a71bc355049d35ce06382dd1ae538d60638960999f24a42508cce9c6724a425f4e3192521942717c5130f2e2b6a55ac51309ee2ad2716c51311a138ae28989829aef0dc400e8d769c530dc42c78b3c9b7b0dc41848dbc9c4f0dc42694e2586e2035a711c37111d138861b886929c3f0dc41fc4e1d8c4e1f1452c4a258c4e08cc5124e1b8c4e12b270cc593042a333a70bc593110a35ca70ac75704ae0b22709c757080611da547c95f0c9e0e4c0aa4a8192be193c5408a8e9c231e6c44a8b3c9c1f1e6c4868c109c1b1e6c2a48ada9c171e6c1388ab49c131e6c3f14e078f3610ca702c79b0cbd35f64ef8d7c9c071f646674e018d82333a5e6c2ef179928fe24c8a3e9bff1eec6b94dfd8aea35ca6fdc58b1ae537e62938d769bef11446bb4df590aa35da6f9c2f1167937c624e8b3c9bdf0f046084ded90d22b6a6f5c04f1b7937a60c58ab49bcf178c55a4de591da2ad26f1c81b129537860da88ee9bbf20340564ddd81fe0cf26edc40302412e164cf8b8496fb12bc5be4cd5914a2df61e38b7c9a7f31b469f4c5d98ba33540a54d5b988e356a5d7cc6d175d33662c38aef187a31b42f0809719b137664c28c6d16421f3c5d74b7b98822dea6b2cbef1ac933866388ce09a072b8c6814a3798ce28da6aacc411aa931de62e8c769baf31740024dd598da26026e9cc6d0d953746636866c9b9f31b41ce4dcd98e607c26e5cc6700c13726633831e9b8f310c3524dc5987a23e26e1cc3d0bd5370661e882e9b7f31644d14dbd944e1faa6ddcc4309d536e663884ce9b6f317424f4db598e21d7a6d9cc5d0fad36c662e814a9b5f31741794dad98ce19f26d5cc670ff536a662083dc9b4f31040474da598ce131a6d1cc671335317e62f85289b43314c0294d9f988218626cecc711341366e62481529b3331c40694d97988626fa6cacc610bbd364e63389b49b23310415d4d8f98ce06f26c6cc670a6d362e63383789b1331c41914d8798e21a0a6c2cbd11031360e63386989b03319c0134a5b94b620aa6bfcc3d117135f653c879e98af315c3a24d7b98da01326bccc3d032135de53c89a89ac72f9c6b14d7595f6318c4514cc395e2330a5cbcc4d172d2d5e5ce8b5696cb2bac5b24d73949e07da66fcc4719bd357e60e8d5e977b31345de4b71988e2dc265fcc71197d328e6208ca297f72a945fd4ccf97d2333a646cc71191935c662e88391796142a653caf1194d2fde5738bf69a8b30746a24b7796ee0eb26b7caf1183a330a6b6cc6d060d35ae62b893d1136070c2e94d69829a22dc42d4d67988217ac007836506aa11fc2608583124a2b0c3fd4d6598ba23d422789da9ac7313402f823f0b01355e634878e99cb31243d24d5995de19545518b8a973f31242374b8795de30f41e782a30bd533ee67d86fd0aaa2e1a6a8cd51068e192420e84f905ee2cec5cf49e186aa1ce2652c861148e3292673c4a910b61b7439049e798ae040a547c603053a111454789e713c6339a547ca8f13c133ae675884099f7210467d8ab29a9319d4692c09113db14c4643c4dd1abb18bc5aacb55077e35725aac38d15360a5a5becb7d16a92e566a58b950abd352e6a58c8713da278c6a34d4b93d62ddc4af4d479332))) (q (q (ReplayFast.packedGroup 6 0x14ac54a4f5f94962f6c6b14c8796ba18a46434f5d993a059c0438efa9eb708ec63f4f59993a18442d68efa9eaf1de463e4f558ef2364a7a9cbb11bf53d460a38d0e9e9f2c7c7a6cc2f1a6d3d2e6038cc29e931e8c6bf4f478c7e29b44d68f469e873d0c64e4f4797d638027a2cae10c3e11d46e28dab1932124a7a1c2a704623bea79fcf3f19393d0601b8c351d193c765048f1c9e7f22bc4908efa9e7b2b646ea4f3b8eba2bbc61e861f1acd31de47a8c76969b2d346d54f39836e39c2796cf2d19393cde2218df29e6b05bc73b4f33888634d2798cd17112209846874f2f95be330a796c3d7097a3bea795cca3158636aa788cf111b3d3ca660d8cc29e4f1de45974f25810e059c1878b0c9e47291c5ee8e849e43331c6cb4f1f96422d5278ecbb90e9637ea78dcbb11475283e5078cd49dff25b45268a011dfe3a1278ccc630a3e37ec5dc8d689e2f049c5524f1592f2356a789cadb0e813c466078d989e1f2e3c59d8b6a9e1b377c5b58d189e172cc459b8b609e13291c783c0fb1d0528e62ed8a389e0b31d472d4f03881a3c065f98e0094732ec45048dfa9def29b47004a3192da3bcc5188e61198a3bdc7418e8714723bfe5e38dfa9dfb3a145258b291a612a364b68b3716623bcc5464efb9df63202586cb0d1a123bee5378c7c9df326f47328e131426398251dca09129e37ea546cef71d063a1c51c8a47178e37ec4a78c969def3bcc4b68ef71de624044b68a09129e37ec6c08bcb178e2a347428c7d14763b9463c4ef7992e291c07d8e8518fa2f245e38c79147b02f46fd8a3d1c013bd652388611d0528c6779890112da36042fe8a3118fa3a0c7438c7914762f247004ef38a560cbc778cc7d18f12e860a48ba11a3e1f247424eef8c7a3bb62b48cd49a3f1354295832f1a3d3bae69b85051b313ba654789e513d227ac7494ee7949204646bf4ccb9d4e33e46688b9d0b352e0e75089bd1442287c50c8b831cc22ab45558d471cca332a772c63f0a563802771cc231ce13b8630f8dc09dbf131473c4b4986fa3a025a7cb47169e37225a9cb531692372276ecc210fca2b645668a2c9db72cc46f24ed9970a30843f28acd145933766cc8cdd1ad929de56d81a89daf37746a58e13122a331276acae30bc235ea5aac5e11ba9299e5338d190c922dac1d48cfb1a2e343a5d6cbad16a93b465ff8d131da2352a769c31d19c93a666b48a66960717f46c54ed1972a33ec54c8c8b1da225b4173849109aa2d8c5818cc119f2377474c8ebd1a922b345898b151bc2350463d8d1b16d634647698a15142628047318ecb18b23b545008d19162a37845898d411a362b3c61e8243020e22f45338b8d1caa3b5c53680190a4231e470b8a77177221244f64ed79dae06cc70b8bcb17622ee470c8e1313da31e44578cbc9daf3b5c63185db14ee31e276bce1717962ee470c89ed18f2212453b4ed5992e357476a8b55198233e46458a131cc628545d48a931d7a37745ca8bbb17862edc5d88bb919aa384c6808ead187227e44fb89c315ba30845ba8de3175a345467487f70fba369a76ace1718c634047568c391d8e270c7098a671d9a308472a80bd126231e45c68b231d293b4e6608cf91bba3312768ced11916330467c8ddd1d7a3a145e78bd317b62f746748ead1c263b4c5688acd18961f7467282531a2a2b3456e8c391ce53b4e7318a1319893b467418ebd198233e2767ce131d9b21e43dc8add184225e47398ce31a2a124c3fb8da315862dea765cd3d195d3b266348e709b3b31a46ce4ec78d9e1ed43704ec5959a1afc61c8e729d8732b46f64ec185b2265c08482a71cb22c1445a819516be303c6b04ebf9c1e14146b04ebd9bba0f246624ebb888e0f2475b4eb994363ade7308cc49d6b34ec6da4eb39bb626f47308a1319d53ac64f289e9133239aa6a4cbab1a9234646ef8cfa9d5f25b4536863f096238045e48e84999f176c6674ead99822e12755cbf514b535463248d51171e31ea72ccad1159a04245cf4b6189aa2d8267fce5919fd3a6e5d38e551cae2e3c5b54e57961e2d7472b4d4b9526352c74d89e513d239aa72ace55161e3962693cb1516262de46a0801f180537866f08b0f1626349a5d3ca931756352468c8b991bbe2a9a59acb15161e2c4c4b68b351a9237845d38d1b1a4d2e9e4b684d51c6a31e4684801f17d6380a606cb0f162637846068d269bc72f4c626837d0282386c6cd4c0d981a29cc5388de31a362cb45998ba69d5329445298d8f0d8a3632753ca211d323a6a553ca9b17fd2a5654a8c80954b28647508a21143e39846628e9a953f3a8450f8a1914521afc6568d15001e1fdc6e18a9f0c3e39847058b83154a2a9c6904ea594e629c4751cd09161a2a565958c7c9d372a6474d4a919d3233e46608b9d19dd2a065408a910c9e199c0aa4a9195222a545c44ea18f2a341c74fcb9d0b362ca274eca2114322e74642859b151e2ca46758d070f2a26f274dcccb19093a6650c8ddd19893a5e60d8e729703306c56e8247047639cc6478c7e9a47288c51086e0981b29cc53884d51a3d359e63388791acd29de53b8b1f18192ff66298bfd1a452df602e848f111a257c32782570f561b0c5be4d2995ce311c6944a2d95ce311c5164c3398e2308c61788af15d206dc6198b809d2b31b46ad4d3995da319c69c4cd580ba123c446895f0726) (ReplayFast.packedGroup 6 0x12046728e5504a6115468a8f391d493c5e5518b9d0b362ca4753887d1a622b3468b8f171c3604ac6874d2d95a22b345678d05160a3b4c5cf8abf1a59278e6ef8d191756378458a8d1b173a166c5498a971712352c54c8f99192e278c70c8aaf16622cdc5598b61165225b468387951df22ecc7598c3913de1ed44a68a8f1a622b6c6778bdd148e32947308cc5122a37ec6b18f2318fa29fc63c4adb95462b845658acd159e2bc474b86bf1642383270ccddf1a322eac5ce859b1a962b2c5668acf1f3219241d48d1716d63a9c6068f93165230e405d87b5129a343c74e8d31092e2b845518e1919de2b6c5238ae112da3a9c67c8c431f5a334460a8f6515722a9256dcb8b145a06a46008b2115b53ac61588d609c332c545658b13159a2b3c78b8aa515462b7430f816f1c3219546e24e9d95323a727cdc37d1f3631327cccf9916d633245594a5990c6273c790cf2118fd3eae7d58a991f2e296450c8a15142e2ffc7d78cc117522a4c5678acd159630e45448ec7170a3ac456e861f154633545518cc1142a285c5448b8515ba30e450c8acb159a2b3c05d8a67092e3d946bc8c0113a62c847064cd599aa04ac53384971eca35e460089d3164238327dacc271f672c8c7254f659546125c3328f651af13ec65668d1518723a5a6cdcc1b1b35386656f8af10d6e274c0d48b671a0a383464d85ab164639dc5a38df0962313545884a5997fe27e26fccb1518063d6472c810913c237e26cdcd9b1d2d3b4e5688acd1da52f167398d9b858e39c2692cb211c19386e24b8c1b0cca28b2745cb9f19ca02ac7454fab9f56386c5ff8fae9c372ffc4fc4dc19de63a12727c25d1c9e37027d7ca131982352c67c8e631915393655182eb0bae2e2a7d2caa304ba2f0c727cb67183a002c63f4e1798f2007c6844e938906102c66a4fa994363ea2547ca8f13ca27a47494bc3892e2e2a6f1ca17142a3bba768c3571a0a16aa7c0cb211f013ea66608cf91cc527e66648f9c9f572a045ff8fab13f2330467c8ddd1f5228545ff8b9515323b446a28adf0016345461c8d3d133233540f58b7493f33e747ca8cf89ddb25e474b49f797f207d46cf4ed197fe33045008a15192e29247cc8d49172a2a647cb8d131da20f244fb8bff142a2e5454c8a9319e23bb24fbca67187234f44cc8cd503d627dc4fc8b8518422b745668b7506ae2c146438ce91f5a378c4b684911786347c70b889118c63b32643c31d1889347e6f08b1516262d8c6a08e551a3e346a7d6cbd3189931165688acd18893cde4988d7e9db3110c7464ca199423752648cdab059636b27d5ca8117fe3ac47d58cc119f237747d48c9117fe3e5c0f3861f15462b841758dc51932124c0078ba50d6e34144e98cc11db233ec7cc8b95159e2b345898b151e6e2a4c50a8a990816120c66a4f3794ce0c043dc8ca31e6e2b0c5608da30b56110c70e4c9183ce3e5c5518bff19f6325c6488ae10c3e2a8c0f38acd1ee63ab47cc8d491bc22c545898b6b17b63eb4570861f1546079c5668f731d5a2f6c5228a151f3235245ca8c87044a393c7d24fad94ce125c1808dc50d6e003c5828ba51f423eb44b6814105ce12443e484d516c639346a08e551a36347c7d78e1b1f3230fc3ee82fb19d2349446b8d9b16d22f1446c8a7514b202f45348e189f5f328c6308bad0c8634245f78db9057a29627d6c1e70c3e2a8c57084971b8a1adc5828fa1001e2dcc5d28301159a3dcc7568bdb148a2c545898f991a923e94740822518e639546a08fad0c863e9a7d6cb630cae05245228f99194630fc3ee82fb19d2349446b8b6919be31bc3a18c69197e300a648cd130caa32427d5cf9d1f2a33e27d4ce131a953e9e5898d41162a32746018d2702fa31f27d2cae10c3e2a8c0f38acd1ee63ab45ed8a451cfe3e841298b670caa3712643cb0f16262c2472a8d4116c605246438fa29c3b2d1c7084e4f82820b9c7278e1d1f472e4c20586e09f432b445668c4b06fa33a43ee8c1719c93cde30f8aa315c20bac6e28c9909263d1479b8da49f3f39946a54f9d9bba33146a54f7398423dca7cdc6c51d0138763148e1c95032ffc5d44eb195322a5c7588a15151e2a4c5c44eb197fe2e547588cc51bba3e5467c4eb19d622a027ccccc91d4d3e5e32483a91a2e357472d8d1919f62dac7538cf917fe33027cacbff19813e4e75089bd143239927c8c03f181e2fe46ba8e8c9f1f31846b48bef1b713e363d08a6b14b53e2e16a8dfa99232bac30f8d451922371265dc301183a351465d8d549d5729ac7554f8996ce370a658caeb1ade0c046584f879ad2377a7adcc131eb531966d28c651b913e166188d989f072bb460d852f1ef2330a7c0c1470a5e35b27bfc60f1196364a7bec4431d213dee5608b7a9ef32aa46b64d398f7234e279ec5e11e793dde5288a5704513c065b18f0119013dd65ed8e849ee71f946a14d739412291c7428e8317922f1c07d8d731bfa29d4701ca6d1c052e8e7188dfe9d471f945778edd1d462e8c7394ccf999e37fa7b8cbdd1cfd3dbe2348cfe9edb32846b64f6b8e962ee470b4f69924222bc5b04f67924222bc7784f65992639ca632c45318c93d8e3f28a2c974721442918dd51746370a751cae319c632b4167800f1a7e2e1c6ea4ee594da3b92700c96d1d0a3a0c5e48bdf01f638047514f6197be3a1254acc9d065e)) (q (ReplayFast.packedGroup 6 0x30c46d74f499492041c7a44a55988e2f6c77e4b019926335a719c32f0a5629d24f1c8910f7223846d14d8f887e23146c74bab8f72368a685cddf1ad2345c6858d0e9f572b747394db1820e11b46bf4bbd983a2ef262dc01f1de138964e98c950d6e38946dbcdb718b636c27cbcf971f56377c68c8bab1f32278c5498acf159a2a5c5658a99173a2e242cd8f0f1c662abc57d8b0116622cdc5598b291a0e1e547598a55173a166c6ef8d191c662ca4683879516622eac6f08b151e1e346c59b8b610dda28a45808afd15f62abc5688acb159a2c247cc8c970c920ea46e08c2115ba30e45b886bf1a2a381465587f71d7234d46248add159a30e45b886bf1956338c1678493195a308464b8a491a322eac6f08b151a362d844b686ed1a962e746368b211f02356c2b08c73165e282c3d18f371caa1ee46ec87f11b4633bc5868c431ec131265338c4f0ad2270c31e8bf91642158456a8a0b1c1e31241098c431b3d370664b8a49173a166c6ef8d191c662ca4683879516622eac6f08b151e1e346c59b8b6102922acc67c8b0f16123e6432483a91a6237046128c17161a2c646684dc1992e377c5988b37162a34645d58d170bb2343c0a381eb05a230e45248de11a362d844b6814915fa2bec5578d4b173a2c3c5848b2115c637045718b21192e377c5988b37162a34645d58d171a1e051c5248de11a362d841ac81490dda2acc67c8b0115fe2bf457d8aaf173a166c6a58acb161e2b3c5848af11e26282c7bc8e1919a628dc72a8cdd189224c459785e1189a3c945f18cff18e63c945f68db918c2214c67b4dc199de2f6c6e08e550f723db452c8cde94ab3ba45708aa3164219542b08f1304b62bc464c8ce319de2fdc6988bdb1872378458a8d1b16c225b45ce859b1c9a356472a8c431de63bf26d3cd3118423d8a79bccdd1e6d3b9e5248d4b1dce35fc73089f5198a33c46244eb9973a166c68c8b291a0e1e547598bab1bc22c547878d1b16c21bb46a58a99152631640a38a670ad218f43e78e5519ba31244fd8a011d723bba58ccbd51c313db66348bd5161a1fc47b68dca9b832d844b68cdd1b8131366268dd499bb1dfc3858eb6989329246a58d7f1dce27f473086e1142a33127bccae316622cdc6348bd5161a3de4792864318922ebc66e8ba5163238f45b98c0f1b4232fc6d389ab1a752f5615e8cfe946f334c51b4e1997aa386252cc0a71d7639fa51bc7b9198e32e451b4e339bbe34647878acd18823e6432483a91a2e2dac7198ea7173a166c5948a23144229646108d011a61296664b8a491bbe34645d58c0d12da2e742cd8b291d4e2b341d48d1714b2325c5248b151bbe34645d58c0d050a25b47538cf9173a166c5948a5114aa378468d8b13159a2b3c1d48d171bae2e742cd8b291d4e2b3468b82d10c7a34c478b8d0e9baf33bc61c89f313e20b4431e8d311a1e2b745b8835719c6345458280070fee051c6eb8a49181a25b47538cf9173a166c6218fad19a2321c5524dd79c3a355472a8d690962375c6b88fad17922f445f78c61118a33447428ea51cbe31cc7584a599a4630e40f585691a62343c56e8b711e2e051c52c835719de2c147d68ccb190e2a92719ce9d15c219545588e3318422fdc3f28a9e9c672e742cd8b291d4e34c47198e9d18722ac45518ae1162a2c4c5668acf17861adc4e981a91a0a386c59e8aa50c3e016c13785aa9c67343c20584831a452ac60f38aa499db33b45588e3308f129666218b9d162a2c4c5668acf1e2e387452c8cee9ecf29cc5388f669b23110c7a64e1d95ba25e45e287b90d7e0d5c6718d151a0a124c3fb8aa519463b345618ac1157e110c6488e1d0b5529662588e549e2f2b7c7768cad139e35145524c4d955239e270cc8d719bd2e0e6aa8d6893c73eac6ef8d1917563e5c64b8f99162a2e746a58de10b36346c4f18b83155e2cc459b8ab316c233e4594896d1a0e1e5477c8cd51a6238645ce859b192e278c5c18b2915662abc68387951a963be466a8d3115ba2cc46ef8d191756378458a8d1b166e2d844b68cf918722b445668a931f3239cc1ab8c4d159a2e742cd8c9713c62e0c5948ab3155e341c3ca8d4b1df233546988add187239cc6568357193e338c35f8eb31662377c68c8bab1bc22c547878d1b166e2d8410786ed19f22c0457e8afb15a22b2c5678a930c920ea45788f1717ae29645518b211bd92966578849319562a4c54b8b8915a22a645658b091bbe325c68b8ee914b21aa43678261089a1e0c6878d911e6234d451b8295091239a45924d91992e2a4c54b8b8915323ba45248d19175639540a38d3513ce0a545978d690f4624c45da80f11afe36444fd8a0e989b33bc5ee8a47194a39846628915189a3dc46688c4b1d152c965928e0e99ab352c6928e61198a285450b8a889a4b286c50e8a889e273c4c2b04f1799a2334c745ce1f160a3a2a5c1cc391bbe34645d58b9d0b362b2c5678f990c920ea468b8b6b1442288c7538c0d1706348c5948a891d8e33e44b6812b1a623a746878add15463c5c24b8cef148e2b6c6008c1519a23eb46218b8b1a4a274a56dc49715462b347b28a2d15722a9270ccc1518363344677837d148e3862547c0e900fa3ada70ccca51ee2398448a8cc49ef32b8c5598cf919a63c947bc8e789c372b2c5678c271646383279ccb151bc2346c5688acd156e) (ReplayFast.packedGroup 6 0x3c40428d691e4a3e145864e7d9eae39f267dcb8915823c345738acd178a1afc54c8a971f3234646ef8cfb1c1539f673c87831ba13d5e2a1890118e63d5c7924e899d1239f462f4ac19ae2341c3ca8cd49d2b291c7d68ce8946f28dc6e44ccf9a5608ba70bcf1709aa31e470b8d09198229b45f58cf91f3a3b5c5048bb10bb6333a5b8cac71b91323e5738c1b1b36323c6534e1d892e2a8c5e18ab91af1331e5668ae71b3632b44e78c1b0cca06240678cc7089a34a27abcf471b263d5c63c4ca597ba25b45238ca51cc2331448a8a391ac63bc2761cacb159a2b3c7614d5f928e0abc6be4ec38a5e2c847618cd6967f392c0ae8e7096cb187c5708cb315462bc40b78b65045e229c6828cf2968f25b46608cf91f3a3b5c51c8d6316352d9630f816f024e2bac5788aaf1b8a1adc4e981a91a0a383464d85ab16ca2d1c59f8e109e63352c7988c8a9e1b35c46988ead15663c345ff4e9d97fe3eba528ce8b03c92e265ce859b1a962c5454c8b13159a2b3c5498f970c920ea468b8c39171228a45298a191442288c5288b8f1d423a9c5cc8aa7174e26f46ef8c0d1a3224045948e9d1a023b1c6988f9318422a946758eef1a1e357c5488e1d1d4e2e742cd8b291442288c6808d3115ba352c61c8a2914a629445498b99154e377c68c8b15174e30344808ea7173a166c5948a21144634046988ec71f262a9468b8a991d4226f450c8ceb1dde343c6af8a91149a3084501842d12da378468d8cf9171e2c4c5668b710d7e0d5c6718b05059e3a545668b711a2a1fdc67182cf092629346108b9d0b36051c5608e5510f21ee45bd8ac30fba36ac6688c7316913a566438cd10a5e3a545e9837d012612c47408f771caa31cc5218e009c3b32cc56e8b7119c60b3c5608e5510f2224470e4b8998722a5c5498b8915323e5c53a8ee9144a31045928aaf16d634646ef8bff172a27e46808eef1d5a3b2c54c8b25155e2dac68c8ddf17fe2e5453a8a93152e2e2477489f91dde299c6808ead144a3e5c61c8d3d175a2b345728d9b195a273c6a24bad9a262b747568c2113f231045ba896d1492352c6608cf91f3a3af478e8fad13da2eb46748bf9199534f65248a99155e2dac68c8ddf17fe2e5453a8a9313f23bbc5338d011d5a28946208f97140635246f08c391a962c545668b111982346c67c8f9d1a7a1b844fa8db1155e2dac68c8ddf17fe3e5c5018d49159a26547188d130aca2b947768f7b13da39543858f6a9b632a7c72a88790f7236c46898ebd195e3d2462c8b8d023e2ba47b48b3916e93b2e6598add16ea32b44e78d451a263b2c6eb8cc119f1375e5ca89f91a023ab46108aaf16d6352c5668f9d1d7a3c746eb4ecb949a2e544fc8d011d5a2abc5b58d191bbe280c6a48d4b159a330467c8f9d1d7a34f437089f51d9632cc61089951ed6375a765cecb153e31640838b8d0b7a2d52700c9671ad92d265e98b48958322f42588d8118e63e026afcacd0aca2b946cd8db1195a345474d89cf0fee22f46af8d6f158231cc6518c611b193a562978a4914061bb47a48b2f00ca3a542f08a43163e37447088c730f0a38026d8cae51ef52a7e50188bd0e1635fa592ca9715262e2454c8a751dd228947cb8a031ae2341c3ca8d491bc230e46a58b9d162a2b3432483a9164a377c68c8f9916d62bec57f8b31166e2acc68d8f0b0dda25b45408d3118422a7c5338db11a322dac54f8a67162a35246f08f0f1a362cdc5988afd15f6280c61c8d4b173a2b345248add16e2338c6568493139e3aec5018d491a9634e47738c4319ba35bc4c28e549d7733bc75d8c5b1dce190c62c88bd1caa1fc46e54db199662b745b886bf192a342c6d88acd16e2338c24986bf184224046a48f0f16d62bf457d8d4b15962b3c3248af11a72278c72a8cdd090e3c746628e611b1e397c4c48b21028e14bc706897d17f936c66778a4d1d76316c78e864310ae33147308db1165e13345fe86691d292c965ff8fae9e63398c5098f9c953f18f42b48ea495030b440f58ea494eb29d45578f0d150129d66b88d070f2a3aca512cd4b144a2abc5b58d191bbe2ffc5ca89f91d8e3c5a512cd711a0e1e544f3cd4b1df21ed43678ea496732ce46d54e6f9cde279a5aaccb31bc22c545668acf162239545908ae30bc2346c7b483d319fa2d52718ca4d13f2280c5ca8a271a92378458a86ed0cee1b7c4ca84d51c6228946808d1b07923ab47b58fad184227b46748bf914ea342409a8af319971f741ab8d15160a1fdc6228abb1b5129d65ef8d631d0a007c53a4eb1983a16e46228b0506922bb46af4f7b983a2f144bc8cad1a2a273c3fb8f7b1abd27e650a89f89a7330746a48c59117a090c72a8d3914cd3a966a58a1b1cc2331450a8a1d942e1b8250dca1b143a1b826b8cb9d0b362ca2785cd491bc22c5468d8f0b16d634646ef8bff1f5f3ebc4fc4cb99972372278bce13199237726ebc9ed14ce2eb414a89790a5e051c5fe4f1598423c52776cc1d1dda25e468a87f71aa929665e98f9a99ef2b7c5de4cff84de37527a5cd4d1e9634da51bcdab1c6700dc62a4dfd974639fa6ffcc6919bd281e5db8a07044a253c6ff8dfd1c6238cc7424d67987a033c3dc8d669e272f646744f6195062da26ecca6b147d356e5238fac98b72c345ef8e851ac6316a624ca4517b6218473f4eb9928e35f2655c56f1b83))))) (q (q (q (ReplayFast.packedGroup 6 0x347c72a82251d092c2e1128e549c4b38947564b319ae22abc5b58d191bbe2ffc5608b8903ce3e5c1808b3117122b041808d71155e2dac68c8ddf17fe079c6a48acd1f2e2a8c24b8b0b186e0c0458a8de11a36079c5668acf1e1e2d846678cc119f23e7458a8de11622346c26a81e706023c3c63c85db14da2d845258bdb15462abc5658acf15de2c846ac89d3001e38345d28c01181234846cf87dd0c861ee46748b351f363952667cae10c3e016c6678e1c986f2bf47564b0b97122a8c5608301162a35246f08d1b1ae22abc5b58d191bbe30f46898b0b1f4a38743fc89d31c362d82598ccb30c3e2cc430f8ae10602079c6a2800b16ce10946e14b319a262cc430f8ae10602330467c8f9d162a35246f08d1b13f22e540f38acd159e30dc30f8ae106022c546a48de11a36079c2128dc3001e32645d28493140e1ee47b48f2a940f2f6c5238a09162a35246f08b111a3613545878b091a3e39545cb8a07044a12443708ba11ed62e4c4f68bd51aaa30946844c37986e016c212826f1a56370a598cead184210946944d2b9a5616aa57ecc2114592bee7d0837d160a33a445a87dd182e2dea787cacb159e3e665918c2715462bbc53b8d589ae32b046b88d070f2a35246f08b89173a2c545668f970c920ea47cc8bff1bbe34647878b6b15f62bf45988b371566346c785896d06b22e046778edd173a3e645c08cef17fe377c68c8b6b1e16240458a8d491bc23c3c68d8b3716622bfc57d8ac11ae2341c3ca8b891a962b347cb8649075233ec5c48aa3173a3e645c08cef17fe377c68c8b6b1e162c546a48de11e1e346c59b8b3115fe2bec5608d711a0e1e546a58acd1f2e19241d48c530602125c7868497060225b458a8de11a362acc59b8b311a0e1e5475c8cb11caa2eac2c18b671ab13c367868ae718422fdc5168f650d7e310c2eb8c951caa342c2438a310a86025c5974cfb94ce33ec7868ae717ee1f9435f8cad192a003c7268e5507d63bcc5d18a8d14623314243863f1cc235a463c8bf918fa17f46c98f7f18c237045864edd99663b745708a4712da052458a8d491bc2346c5878b0917b63ae46588cfb1caa299c3dc8301019e368c2c18b6719b62e2c6e18ad905463db47bc4edd9e1a30845fb87e519c632b468a849312a21fdc76e8acd17ee338c24986bf192a38143f28cb3148e2c546f08d1b166e2cc457f8afb1a96109462d8c21159a2c24321885717fa30a45fc8caa98b7316c6218ba31756395276eca671dba25b458a8de11a362cdc5988d4b18b21d7472a8ef31d6d3b7676e896d162a378468d8b371662352c62185d71caa0fac7798ef49dbb3b747518d3f18e631a40db8b0d1b9a2f7c6d189f71f1d3ade5d18ef5951a3bd475b4f799baa337c63980a71d0132c65ce859b1a963bcc5d18a5497572bf457d8baa9d732c546f08d1b173a166c62185d714aa3bcc72a4b819f322ffc6ef8d1916d63c2c0a48ab319f22c546a48de11e1e346c59b8b31158235c4683879517122e742cd8acd1f2e19241d4825d15d630745c08ac1183a2e24575825d15e235c45658acd159e3e5c5518eb917122a8c5758ac104ba2bc45658acf06022f0c4e98b211c193ae675c8a671a0e1e5467d4eb99c4a3c325c0ccb3170234645b58f0f1a923ae46598a45183a2bac12e8ab319f22c546f08d1b166e2e742cd8ad1161e2b345848301084a32c456c8f791c3233446698f5b0016273c5b389e11c7a370c5cf8ce5054602ac626830f15e932c61808cb3148a3074575825d19622e2c0d48c9b18fe3c9458c8cd29d7333ec5334b819e1a2fdc3f28b81195a334400789cf1ade31fc6398c4b089a370c4c28f250b0e39547a38b2f18f231f409d87791d7138965fb87e5145a1afc4538e0c99f7120c2058ea49f333e6468c8ddf1d392e8e14f82251d6d3c0e5368f029f5f2a645498e929583352c5608aaf16d634646ef8bff172a3c5c4fc8faf15822abc5b58d191bbe2ffc6a58f17172a27e45448ead187235245c48acd1f2e323c6898ba312da33ec5738acb159a2b3c5518e1d13a6003c6568bc5180230146038e0d0cd2011471289ed1c2e330467c4e179f3a3b5c78e4cfb996633ec60a8e951dae3e5467c4cfb8c3e25b46a58f1715ce2b345e28cfb06ae2c1470b8a471a963c5c5ee8b469c2f39540ab8e951da62adc2128d289747352c78b8acd15ce35246f08b151982346c67c8f9d1dae2e8c5738d4b159a2a8c70e89d3001e386c6568e1718462f125d1ccb30c3e2e8c24080cf1b86003c656852f19ad2e8e5d88a091622395468f894f17463c8a7d7ca67025602ec3704cfb8902033c6944ac19ae2341c3ca8d4b1df235c46838795158204ac05d8ea495832e245608f0d15ce30e46b88d070f2a35246f08d4b173a2c547cb8a6719f6300460d8faf17fe33bc6ef8d1916d62cc459b8d1b1e1632946598aa31d8533ee5338b8915823c345738c391ae2341c3ca8d491bc2352c5ce8b15159a3e5c32483a9178a338c65682cf000e003c4e78cfb17fe377c68c8f0f16d62bf457f8b31166e346c7858cc715ce2b345e28cad10c6003c67182cf082a0d5c7138d331c42387c5688b0f15262a8c24b8f651786371c5518ae715e23b0a6e3cdc7012e14bc5908f810fe235ec0b980ef1b423a2c7448c50998f32cc6528cef198e395454784250a5e33645978e7d18c2) (q (ReplayFast.packedGroup 6 0x2cec59e4df1967637c26f9cb3b1be538a659d8e289c232cec7084de9967637a2675ce9f19d5382e59d8e0a9ccb3a7c7324a0d941a28445e64eab93a23aaa5d3c4b11d092cee59d8c7a954f08ec73c4b9997da0af41b18a5a9d4f291470c4d479dd2351a514c70b1f1529d60c48cc29713055c7914e6b973a166c6a58bd317ba33447098cf91bb92c6e58d8c7a9dbf2b7c76f4e9f937a341e3ca8e9f1a0d27ae4f489e5133227ac7354d4198f62c4c6a04c7b953631ec7cb4d1d998234746774f978c920ea468b8f9715262b345ce8d4b0b362e2453a8a291d4e2e645538ba719f2377c6068d1912da2ca45528de11f262ac47b78d171a9637847c98ab11d4226f450c8aa519d62e742cd8b29162a28a45498b99154e3a9c5118a2115962c4c5668acf154637f46a58b9d0b362ca46f08f931546345c5588ea1137a28646758a9317322a9c7538a2314422b3432a8faf0caa2a8c6a58de11f262ac45ce859b16523a9c566830115fa352c6f08f93173a166c5948aa51a362a445588a29174e30344b681491d4e33e45c78a7314e2287c50c8c3d161e2c247d68cd115de0c045518b1515962c4c5678bc314ee1adc7148b05186d2bf657e8d309f5f343c7d78da69bfb2b8430f8f731a623ebc68783011bfa2f0a7b7ccb30c3e3dbc5488a471d36352c7c98f6f1522187c5708ab11d4226f450c8ceb14522e9c606896d02923a9c67c8a9317322a9c5c78a7314e2288c5108a1f187a2e742cd8b0f16123ebc7d68d0f1872334460b8c87084a3e241294e9b9a6230845fb87e51a520d5c5828c8719a22f4c7cd875d1d3529d65c48b1515a22b2c5898acd159e29d45608d71155e079c5b58d191bbe2ffc598896d19da2cc46b88aaf16d634646ef8bff15822e240f38a7515962b345678f9715463c3c55181e715962b345678af115d630747d28a671c4a27e45ca8a9915263a4a787cd131e1e27e45ca8d4915322a4c6ca8a8506022b2c5678ae114ed2a1657084970602079c5578b1516262b345678e1d0d6e06a464c8d05160a38a45428493195230dc6748a4b17b625b472a8a4b17b625b47d08e8118e63e9c5908d1e9cab0df47cd8e811caa31cc3dc8e349b2b3a4c5334ced99662b8430f8ced0c3e2b844fc8b9503ce2a645668a931a8a002c5b38d1517ee3ab461c8e931b8610945334ced9a26291c67689f9172a352454c8a931b2a079c58a8b13159a2b3c1808c7906022f6c523861f15c225b40a481e716c2109458f8dc30d6e06a45828a8517aa2c2c7d08c731cfe35b41128c691caa38647b58d6697ab3e746608cf898f3187c5708aaf084a370c35b8d0518f238a26cace9314cd33b67568c2117ee1f947b98d290d7e0d5c6718d1515b22b546828b05190e33a45e9837d1d0233b461087e503ce10946944ced8c3e2b845578ced18e61fdc35781e70eba3e446f78d9f1a4230d46178d9499db384402d826f0b553dbe30f8ae115623a844de8a1919d62e742cd8b291d4e2a4c5cc8aa71446288454c8acd1a8a002c5b38d1517ee34c461c8e931b8610946874fad97b6291c1be8e191f363eb47408f6f17aa33b268dcaa31a2e2ac475089bd143233ac5498b99154e3a9c5668c1d1f4a19546878f631446288454c8a931d253d8e7b18d309bc32a945ce859b16522c545148ba7181a24043b08de11a362a4c5cc8aa71bbe34647538a57144628845298d4b1a2e323c5488bdd1d522a4c5cc8aa71a2e348c5518b9d0b362ca47538a2314422a246988ae70cca2b6c6008ec29a47343c05d812b1a453aa66598a8915c2187c6988ea9148e28a45d38c0d12da3a9c67c8b8f173a166c6218abb1d0a3eb46688c151e713aa67548ae1159a1994212852f1602370a754cd0f01763aa46918e9b1ad61d747b38b2f023e178471186b703ca3cf46e24e2396262a5c7118c9f1cdd3aa61f5891f1d5137f653b86b71a0a37f47144c8f962a28a45d38c0d0ec22a4c5cc8aa71bbe3a9c52b8a231442294c5658b13159a2b3c68b8aeb16ca2a246988c1b191e343c30f816f194e02ec0058d231c8635ac2d585e1165d365617d8d949e23190c7884c7980b629927b5cc1719d12d8659583010c3e2b840f38b15162635045b08c73084a2c7c6e181a9150a35b41ba8fa695f719545778aa31c36274c30f8dc49617292c5ed8e811d0a2bec5854dfd80b608ba71ac475192130de60b89971889347e1ba8d6c999f110c7a686e51b492d865ed896d172e31f464e4a779646309c5518a771c393e965758aa3155e2c5458983011f4a38743fc89d31c363842598cd71155e2dac68c8ddf17fe2b045c481e71a92378453a8b15159a3e5c26a8b111982346c67c8f9d14122cc45338b6119662b8430f8ccf148e347c4fc8b9515322a4c7494d1f9d5a30845fb87e51ee634a41ab8d1515aa2c147d08c8719d22f4c3ae8d1f1caa30dc71a8a0916222b445658e55186e253c11284911bfa3dac5dd89ed186a37ba71ac94f044a38d463c8dfd1796380a667cb891ae22cc45338aaf16d634646ef8bff198227e45ca8ac114ea2a645668a931a2635140058d1517ee3a4c5c24b619662299c6b88aaf16d634646ef8bff15822e240f38a7515962b345678f9715463c3c4fc8b9515322a4c7494f0f9d5a2b9c6108bf70fca3dcc51686bf1a2a2afc4538e0d0fee30266048d209d83305c7604c379622) (ReplayFast.packedGroup 6 0x1bb46a883a91a2e377c72d8b2f1e8e300c7808c310ade38645bd8b151a822d8c7a38c03193a29bc63e896d173a166c5688acb198233bc54a8a591d5e2e246688c851832042470a8ebf162a35045b18b2b19023d1c6018c251bbe0a146a883a91a2e2e7454c8a97181e2eec5fc8d691e062a54571826f1ea2343c3218375168a1af40038d1519b6390c6a68ab515e637444f4805b084a33bc6fc8eac96f733e46ee8ddb190a3d243858f9c9c3327a460f89cf16e62d12780cb151a822d8c4b38f971902051c6a883a91a2e396c7a38c030c7e377c64e8a6f18fa2b8c2128065173a166c5948acd159e2a4c6b48f01152a31fc67c8d1d098a27a40058e411c862b942d58d311f3737e473a4c7f92ce3e5c6ee8ddb1a822d8c2128c8514523e727a8c52518ed37666a08b6312da2c5454a8bdb172d29b65ae8cf4970735441d48d171cb6377c6a08b63161e2c245ae8cf5057a3e347558d0f18722e0a693cb9d19de33026a3ccc5199235147304cc9998a2e746ee8cef19913c565978f151a1d28be7428a2f1d013e1e7c38bfe954f2b7c5534bdd966625b45238bdd122a37ec53f8e8497672ecc05e807d140a37ea555c4c515be39da556c999155a2aac6a34b9196522ccc0a48cf91a623a9c6684d5396922e5c5c88d529ab72ccc4b68d5a9a43121c6b44ea59822273a6e9c1591ad936d661a8b1f028e18045be8cdb1b093a6624486d51d312d166cc8b451b6937466e88ad31ba52796574826f1ba12fc63ae8e6c9ae708946b949e9983e3b7a588cd4d1e812a0e6dc8a831b112de661a88491a6d395e6778ce895f32be45158a8b1b012a6e68e8b84991331046444e9d95363a7268eca9b1a393e5654d8f949f2f395c7cb4cf599ea3e5a5ffca9b17fd344e54d8d1293d72c8c69b4fa782de1ecc73b4fb190a6361a599cb631a813bc604288cb17da36e2596c7b30ff239da5cdc4811e6129ce54e8acf1596392a774ceb3190b2a4c54c8ee9190929c63538a7114e62e6c5968b331de13bae7cb8a6f162a350472b8c811806110c7a182d9164630bc77549ed9a623e7257bcae31b9d2a8603e8a3a96fb2c7c0b38aed1ad9353e3a58bb91a9d3a8e6598c211d453c7e57183211e3d3abe526852b1d5d2dde5bb899916f93e365f6818f1f1928a65008a2894b3291c52c4b1d963a2a8457b4e5f9cbe27b25b2cb65192d2ff66238bfc9e83124c7a04c4d95da3132696c31d1a59350e5738d42981b21e46064ee195c23b82727cadf1c9d3dce5738f729867311c6194a29977228a253acaeb14e93e2e5dc8f8a95cb2b947d84f4994063d22622cc171889321e60b8c869dff0f2477f4e599832396265bc6e9196d2d265238b489e532b947944d9b95ca366a63dcfa718f53d3e38b8f4e9d2f2b9474b4d199a3227aa5bfcacd159e2dfa6fccdf91f2e31ec5bc8a3317d22c445878b0913d22f3c5068bf116ba33d24f4c9e913ca3a9450a8acf159a1c4c61685ab15722afc5638f9d1a42349c67c4df9959e2b3438985ab15722afc5638d41162a31ec5bc8c2d14d2300c6428d4b15322a4c6fc8d41162a31ec5bc8c2d14d2300c6ed8ceb1bba285c67c8a891c2a30946938d209bf33ba46808749142e39947ce8c2519f2349c690ca9b187230b463d8b791aa20ea468b8d41190a352c5ce8b1515322a4c6908a69180637e454d8a3317d235441d48d1718f62c446a08c85173a2c5454c8a93142e2e546508ceb17fe33bc5368ee91cb617647a88dd89bf337e450a89f919d62ffc6778ee918fe17643a489cf1a1e34645d28f9a9bf32a6c6a08b1518f62de45348c0318722c440a48d510752345c5ce859b190a2a645498a891a023ba46ed8ba91c2a37745ff8cef19f231fc6fc89cf19a22e9470c8ca306ce2dea7cdc64319452dee3218d0e9a432a6c7cb8c391aa20ea468b8b9d0b3631ec5948b11190a352c54c8a931d5a34c45ff8cef1bba3e7463f8ddb142a285c4e78ee9174a3b1c7778e131a1e34845bd8bbb1562395a534cf9717d62fa463d8b1102922c3c5848a3317c628345ae8cf514d20af46508a5b172627cc3704d279f2e31ec588896d0292350458a8b0f16122f6c6938a9b1f2e2f6c63d8cc117fe2c444b681491aa20ea468b8b9d0b363e6c72c81091c5a1e146fb4f9b99a238645a48f9b18d20d9c6398e571a1e259c2448b4c9a4f300c6938e8116ba029c67a82bd19bd2d365a68dd0985b2e742cd8b29190a2a645498a45149234c47748ddd1bb52c5e15382d9184a016c43c847516561fdc147886d0cc6160c35e8c911b5636b462a8bf913ee30c46d48d991ac22afc17d83191696302c6d98b17185a075c7158acf159a2b8c2d54ab1940202f43858dfa9f272e742cd8b291a96384c7d88d311bb93c566368f149f2f2a6c7cb4de197be05f45cb4aa5844a055c7324d19942a39927a0c8491e82369263bc40d18ed30362ae83111b553b865518ee09c9f05bc551861f1c9d28464a38c8c96772f7c7404d919c222c8c6c84dd996423d746264bbf977e376274fce61198932864ff89fb147d3bee64e87850e2e3bea5ccca6b17312d3643b8cdb16e6160c5a68cbe9e8b09bc7a2847515b232846d549e79a0e279a752cd071d493ace6838eb29f3f3a7c7cf4ef99a0e3be270ace9f1c292df674f8b7c956b2cec55a4de596763792730cd071cc1379e59d8de6967b))) (q (q (ReplayFast.packedGroup 6 0xea45658acf1bea2fc463d8d131aa20ea468b8cf31cb62c546a08c03193a29fc5958c7d11963e5c58f8c2718e62d8c1428d4b15962b3c6648bb91e3a1d2c6218d651a1e259c6b682cf0ac632647178e670c3e30e46e14bf19ad2212461a8b791b0a3a342b18e4b17e235b26faccf91e613c4e58a8d4118062d8c5878b091f1a2d7467a4bbd95322a4c7774b599aa20ea468b896716b133ce63d8b9d19de2e546898ddf19f237746ed8b151a82300c64e8a7f165631f44658f97163e31cc6a883a9159a1f3c22189f91e6233cc5518c851b122ef463d8b9d19de27e46a58d41172a344c6ef8ddb162a300c64e8a7f165631f44658f97163e31cc6a883a91e2631a463d8b9d19de27e46a58d411a26377c58a8c9d14fe2cac63e8b1f18e6300c5b183591aa22fbc6fa84930dca38b46868d37180e303c6f68b151a82300c6a58be517b23c5c6438ce89bdb2a0c63082a509b23c5c67382fb1b513c4e6b48b790dca36940fa8ec71c252ef66b682cf0ac6336c7168ce316f234dc2c18d69180e37247388bbd16362e125decbef1a822d8c1ac8d5115a22b345618ac90aba33946738ce909b22ef2679cc7b1a26377c7988d4b1a82332453f8b15180632745958c7d11963e5c22187cf173a33bc58f8c2718e62d8c1ac8d5107522b445658acd159e33cc7258e2f160a160c6c282cf17a2301c61a8d6d1ad231a47898a7f163e31cc58a8d41180632745958c7d11963e5c3e78acb159e309c71782cf1ada110c7258d85180e096c2c18ded1c7638345b18b0f1612310c55e8f1d1d8a372c36388b11aad3c4e6e48da515862b246308ce51e262a0a6c4cd4b10f23b1c7094bbd97b22a0a6facc6918f62e746778b951a262c546a08c03193a29fc5958c7d11963e5c6398b6306b235441d48d1715322a4c6d28c6115062d5c2978eef1a1d2ba61528a8294ff31ec6398b151a82300c6a883a91a2e32746408a6f17d626b463e8f9714fe32cc3e78ae315d231a46fa8a7f15c632cc5908c97162a35046018c81135a3e5c64e8a6f18fa31cc54c8acb152e2b3c5de4df59a3a33e41378df518e92ba665987cf16422a6454b8d6d059e336c7158b7f00b6379253fcb151a82300c64089ad1f2e32745378c7d14fe31ec6398d510752345c5b18d4b173a2b2c5668acf14d22ba46c48c691e8a36246348c7b162a35046018c8114d22ba44d68f97193a29bc63e8c73159a2cb453c8c1d11c233dc0058d151ce228dc6264f459a2634746778cf9170a2ea46ee8f4516421f3c6b682cf19c639c46008c211c5e384c5058aa3190a33247a9c6051ea53d1658a8d4118d2300c6a883a91a2e2b3472d826f186e343c4b38dd1059e338c61c8cd6986f35045b18b0f16123e345364aa9959a345461c8cd6965b2a6454b8b210f9e35b41678cdb1a9a2cb46f24d89962a35046408d89180626b47cb8c73146e2c546a08c811b122dbc64e8a6f18fa09bc5718c0314d226b47cb8c7b18e635441d48d17173a344c68e8cef19f22e145d48f3113f211d4554805b17522b345678d151c8616ac30f8c369553198c2c18aa9190a1d745cd8f451c6637225decaf1177a392c0058b2d1bc92ef63e78b2115322a5c5518395197237947058cdb0a8a1ad46ea8bbd16a233547904bbd91c22ef265ccb2d08ea1ecc65c4ae99aa20ea468b8aed15d22a6a51bcb6f162a35046018c8114d232745378c7d173a166c5948d510752345c51b89670eba27945788ae315962b345678c1b1dbe002c68a8a9d167d27966988ead16b22ffa51bcae3162a350464e8c8114de31f45ce859b16522c9c6988f311f4e11d43d986b5193638244478a3696b3343c3ae8a99152637747ce8ddb142a285c7778c84964f306c76f8ae5001530366068b26955335441d48d171552338c5ac82cf1a1e259c29789e496b32ea45ca8a9915263bba61bcc8515532e5461c8ec716e9362658a8d41180629a44d68f97193a29bc63e8beb18f631cc6a883a91a2e2b8c1378c4d1b1235441d48d17198234745ff8c1b1e0a2aa476f4d8999f2362458a8d41193a29bc63e8acd18363b7c0058d1518723a5a6c4cd131cb63c143e78df5859e336c71585831a26377c5ce8cef1bba376c6a08b6306b235441d48d4b159a2b3c6648f3108ea016c6fa85ab18de187c55c8c85192237245008c611e3236243028f1717b22f8c7988bcf173a166c5668c3715da2d64758800b19a234545c28c391ce530de5ec8bdf179e2e745668cef16ae33a45748c3704a6345461c8e72989b09bc5718d510752345c5c28ead1a3a2ffc2628e5b1e0a2c843e782cf189a353460e8f2c94d329145344f9397522e545518c8513f23402616cad1161e2b3411d8af5973e33940558af49e5b350458a8f2d1f4e335660d8b9d0b362ca46a58f311df234c46838cd494eb31cc53a4ed9962a2a645898a9715be3b7c7d38de9156a2cf45918c2f1db129d653a8adf1f4e279c7744b1b961e2c2415e8a6c94f329e458d84c515c62e742cd8b29196630b4262826f15c62e742cd8b291aa20ea468b8a99152e002c35a8cdb1c86382c6e889670eba2b946fc8d311f263ab46ee8bff1bb6343c1308c84985b3e9c73c8aab1e62306c0c48d31185a29a270ccc6918c236e26b9cc2315122e12599cb3312da2a546b94f01962a350464e8c8114de31f44b38f97028e32cc212806516c6) (ReplayFast.packedGroup 6 0x35441d48d171a822d8c6a58c8b15322b345498a15142632645008f191dde3b1c7318b851d9e343a6accd131aa20ea468b8a351cb633e46ee8ddb1a0a32145ce8cef172a377c6a08b631a962a645668a931ab2285464c8a29170a35a47368e13184230e47778d0f028e14bc14a8bfc9ab333246a54e6d942a3b1a5bacb9518723b1c6808b74946b33e46ee8ddb1a0a32145ce8cef172a28d45b78d05173a33bc5ca8d131a96332458a8d411e7e33e46ee8ddb190a2b8c53f8c031aa20ea468b8b6315962b3c50a8c99177a2c046b28b851a1e32042978c27163e39b251acf97153e3e72736cd6d059e39b47174a9f942a29246a08b630dda2a7c2ab8a350dc134166898cf9162a35046018d4b1a0a2e746778b951a2633e458a8d4118062d8c0a48d510752345c6a58c8b161e2c246ac8e5b16ae352c5098cc896af398c7ce8a1516ae2c546a08c9d165631f458f8ddf1bba2b8c6018b63120235441d48d171a962b345088c69186e343c212866519ae338c65682cf1a7e3b546218b9b03ce2cbc7cb8e130a86253c0428d2e94232c546a08c0316c635441d48d17161e2c2450886651a1e3e345274a11988e285430f8b151a8232745958c7d172a37745718a7f18062d8c1ac8d510752345c6a58a11142a2c7c6ef8ddd1bb62b8c53f8b151a82300c5b183591aa20ea45d88ce1154235a47cb8c3510923cfc6b28b9b1a6e274c6e14a119c262dd461081e706ae34a4582875d084a321c7cb8d0f19d2183c5084b5796ae2e145228b1b17262d743708b9919e934166408a69170a34145098cc89a0b2c546a08c9d14de31f41378c0317d637745718a7f16c60d646a883a91a2e352c6458acd159e398c7ce861f00b62c042d58e5b0fde341459086551c3a32b40f28d0f17ee35ec7098c6917ca0f546dc4a4f96ba33d26accd4b196a284c6644cb595c62a8c70d89d31a96322c7318c3915962b3c7cc8ab919692c062ed8ef69c3b19942978b011c393bde5f58ef6992719942978cd7192635625fec88317f931ee50a87b50d9e1b8269acddb190933ce64c8c8494ff2b8c58a8d411806327453f8b2b18fa232c7cb8b631aa20ea468b8b0f161233cc6608bff1a6a259c3e78d0f1cb63e345ae8cf49a6b34d463d8d510752345c58a8d4119e634746018c9d14fe2cac63e88cb1f2e2c7c6398b9d0b362ca45b18359149e110c6ab8c7314fe2c546a08c03193a2cac63e88cb1f2e31ec6a883a91a2e33cc68e8a99152e306c50d8e0b0d6a3ca44708a749aaf34c45f18d5715322a5c3d988e11c16335435a8a749aaf3cb400586b51936336c69b888f1ada2f446d28c6918c22a0a527cd351a822c546798cc117fe31ec6a883a91a2e34746018a7f163e31cc5ce859b16522d8c5878acd161232cc72d8a4f19a23c4c6988df51a1e3e345ae8cf49a6b37746a08b1519e631ec6a883a91a2e34746018c9d14fe2cac63e88cb1f2e2c7c6138c7315962b3c79887b31e5a002c7258bf114362c546a08c031aa20ea46798cc117fe377c64e8a7f165631f44658f97163e31cc63d8d171a3a3cb435a8b791ad22fbc5678acb184e002c7258e4919b62d9c5b18359173a166c6a58b0f161235b46ea8d3518d2355c2218cb31cce293c5c38cd106022f645748e129acb35441d48d1715322a4c4b3875d1a1e3bbc6424bf18eba1f3c54e4f2d998635bc7964d35962a35046018c9d14fe2cac63e88cb1f2e2c7c6398b6306b2352c5878b0900161ad464d8cdb1c9234dc4478d6d17a236946348d5718c21ee45418be51c25286e53f8b151a82300c64e8b2b18fa232c7cb8c7b1aa20ea468b8cf31a3a1ecc6398f2915ca002a679cb151a82300c64e8a7f165631f44658f97163e31cc5668acf161233e46798a1b0f9e110c79887b31a6a2c546a08c0319f237746ed8c9d14fe2cac63e88cb1f2e2b2c56787b31f3a32646428c391f3134d65c28f831e52002c35a8c9b1c7e390c7228e4716f2223c6278dc9158e2b2408f8b1d045e2dbc69a4a1b99e633e46ee8ddb162a35046018c9d14fe2cac63e88cb1f2e31cc6a58c8b1966286c5ff8b9517e21d746428d65170a3c4c680874919d23ea47588e1297e3286c5ff8cb319e633e458a8d411806327453f8b2b18fa232c7cb8b1f184e31cc6a58c8b15962b3c5278ce917b23c4c5c28bf11cc63e9c3d98b1100161ad464d8e4b111e399c7518e69183632cc58a8d411806327453f8b2b18fa232c7cb8b1f184e31cc5b1835915a22b2c5668baf195a39c46348e0f17a22d045dc8a829933285c50a8d009acb306c6b28acd0016345461c8faa9acb3e9c7984bb998c236925f8ca131f393c4e6a08b6302922c6c7534a4f996629fc58f8b2b18e6304c5d789e11c7a30b250dccb319e633e458a8d411806327453f8b2b18fa232c7cb8b1f18e62d8c0a48d510752345c6a58c8b161e2b345848ddf1cb6286c6a883a91a2e396c58a8d4118062d8c5878b091f1a2d7467a4a1b9a1e259c6fa8b8517c62c6c5228b5d172633d47558d6916222e6450d8e6296233e9c3d98b109beb32cc60d8d9b195a2eba679ccf31bea31a463d8d131aa20ea468b8e5b19662c546a08c0316c605246a58b0f161233245278a091e26343c2978b8516ae29145ae8cdf19ea073c5df4df599e631ec6898ddf162a35046018c9d14fe2cac63e88cb1f2e2c7c6138c731aa2)) (q (ReplayFast.packedGroup 6 0x2c6c5c94baf9df2350458a8f5d186a2c7c6138ad115962fe460e8c11175d35be4fe8bf9183a3a946b74c5d97be29347424cbd852a180461a8b151a8232745958c7d184e362453f8b6312da35441d48d17173a166c5688acb197a2fe47ae8c5d1a3a2f3c60b8e870a7633424fecd4116c61bb46a58e15190a280c45e8a491afe39944fe8a9e9eab2c546a08c9d16c6300c7a38c81165631f458f8c271b1233045ff8ddf15c629fc480896d1aa20ea468b8d4b15962b345678b03184233147308f55162a35046018f9f17ca2d8c4808a7f193a3d1c6408b2b18fa2c0c6a58c21198a39846758d8912da35441d48d1715f635045b1890114fe2c5464e8c031e8e32045958c7d18423e7458f8d8919822ffc5ce859b16520d646a883a91a2e3d7461b8c5903660fac6c58d0f15163e0c6468b1b1a612bee68e8e85149a2bec6424f9f9a822d8c58a8c0314fe32747a38c81165631f46108ceb1f3a24045818b1f184e36246608bff1bbe2b8c6a883a91a2e2b2c5678f9f1a8e348453f8b151a82300c5b1896d173a166c5658acf17be3a1477e8a4d190a1f947cc4d219a3a3d746b7800b0d6a392c5518395190a34dc45e8c351a42360a7aaccb31bc234747ae816f1cee002c7218e4b153a187c2d585e1165e150c7aa4c379a822c547ae8c9d16c6300c7a38c81165631f46c48cc117fe377c53f8359120235441d48d171b06364c2438a8b1ad232346348c371b6a343a6a3cb151a8232745958c7d18062d8c4b68cb31bc236246a883a91a2e347458f8c2719822ffc5718d4b15962b345678f9f1a8e307400589cf1a2a392c5d28a9d17ee2c546a08b9d0b362ca47ce8d311706300c67c8cb3193a2b445658c27165630bc63e8dd9162a35045ce859b1652352c7ce8d311706300c6178cb304620b646938b151a822d8c5ce859b16523e746988b8318060b641188c2f184e35441d48d171cb6377c5688acb161e2c247078bf91ad23e9c58281951b3231a47558a6c9f4f2a646a08a97162a2d8c5ce859b1652352c7ce8d311706300c70582d9046232745958c7d19f232cc4b686571f4e321c0038cd11a9a0abc46b8c391a8e328c6a98c3f1ec13e9e6598b9d0b362c546a08b2915322a5c6988b8318060b646178d9918d2382c6438b909a4f0ffc2828d9918d22e446438e61198937667cb8dd91a4e2c7c7ac8f2f0d6a35347c88e0e98430d64480894f1476362c5e58bc71516361a581c5fd16061fa46c94d899a822c546c48b151a82300c67c8f9d1bba376c6108f31144e32cc5b18a7f192e2c046408cb5190a32645c28c9d165631f450b8fa7164224046a883a91a2e352c4a7870b1cda22f477f8e131b063604689860f0ef23c546ef4d899f2e3cfc67c8ddd1bb630847988a2719662c546a08b63180629fc64b8f9d1602320465a8c85142e28546c48b151a822d8c6018a7f1842325c67c8f9d1602320465984430f9e37746ed8f31144e32d46428c99170a32745958c7d1f4e2c845718359159a395c58a8d4116c6300c53f8c21192e33e47ce8b01190232cc22187cf1bba376c7988a27196a321464c8b8516422b8c5668d151c862b246e486e51a6e301c61c8e729caf094c2c18d851b9236945e88c0715862b246308ed30fde395c6568ec91505395e5ce8bdf17b2395a564cacd159e2b1c564822e9f4f30846598c9719f22b8c53f8b151a82300c5b18acd159e3d747d38c2119f233cc58a8d41193a2d8c6018c21192e3d1c6408b2b18fa32cc67c8ddd1bb629fc1ac890115962c4c5668acf18363cc47ce816f16ca253c6e98c8518d21c2c45e8af91475374e5908aed15e22b3c5658b151a823d7473c800b19b6374c7254cf3970a37746ed8b1515962c4c5668acf1e623e745b28cf29f4f3e5c3e78f311f3a1ecc7d3816f1602002c64d8c811c86223c2218b71045d308667c8ae3162a35046108d051eba2aa467c8e471f392aa67cb8aa91a822c547ae8ddd15c629fc6018b6306b232746a88d4b161e2c245f18a69163632045ae8c39165633d463e8bed1de236e47098c610d1a214c60e8c891ade273c5d28ca31b3e3cc417d8bf91cbd2aa65c28c1b15522b3468a8c391d2d2aa60058f291cf22aec7984e47984234147238d41162a3d745718d4b191633e45098e630f663cb40058af11bba376c5658acf0eba2fc46428e4b193205745548b849c8f350458a8c211a0a3d745718d4b191633e45098e630f663cb40058e471c8a336c68a8e3f1a9a0d2435a8af11bba376c5658b13159a2b3c5848b27184234146a58c8b19f2284c7318d41162a3d7457187b31e5a002c5b3861f1872370a593cc8519322e145938d9b1c522c7c7a08cb71c96313c58e8e6716de3cca610ccf91bba376c53f8b151a82300c5b1896d193a352c6458a4717be3a145178b9718863af47318f9d1dae31f4642822516563e5c640875d14d22e1461087e50c3e34a2682ccf91bba376c5718b151a8235441d48d17193a352c5ce8b0f1a2633bc5ca8d05190a28d472d8d591f2e3cfc3e78cc91e6227e464c8b851e3218147098c211d9a110c6408a6f18fa09bc23a805b18ea21dc0f28cdb1c7a34b46bb858318193b363e78d510752345c54c8acd15263b347778d0e9e3333e46ee8ddb1a0a321451a8d131aa20ea468b8e5b1ab23e5c3e78b9d19de2e546898d4b1992377c67c8ddd1bb6) (ReplayFast.packedGroup 6 0x1e8c6838f369cdb002c6f28abb024e159473c8c1b182633447898d311bba3e746ed8e13142e39b46424cb998262a9a59dca4f0f66062447089e71dd1293e6a08b151b1233045ff8ae31aa20ea468b8acb16262b3c5278f971e7e2cec68e8af119723cb400586b519b638f459084431c1a38441ca8f049c7b2c546a08a4f1f2e3cfc5718d891aa20ea468b8b3b1a3a3cb40058cdb139e1ad45788cc117fe377c53f8c0316c60d6464e8b9d0b362b2c5678cb31cb628dc5958b1f16f231f471e8e0d1ad233445f88bef17b2251c6ce8b7c997336246a883a91a2e2c546a08a4f1f2e33045ff8c0316c62c3c5848cb90f9e259c72d8d0f1f1a2d7467a4cb99b1235441d48d17162a350459d8d1d149e3e5c79f8ae31972124c6a68f2c997336246a883a91a2e2c546a08b3b1a3a293c7cb8f3f15c6327454c8a97197235446a08b151b1233045ff8ddf149e3e5c79f8da51b92114c6738c610752345c59d8d1d15c629fc6018b6306b229bc31c8c81191a2c7c6348d6d059e3d2c2b14cb998fa32e45a98e771c161ad259dcb151a82293c7cb8f3f15c6300c5b1896d193a2cec63e8a6f1bc2320465984430f9e31945278f97162a35046018b6312da327459d8c7d1bc232cc3e78a6f1902110c58f8c971e7e36246608bff1bbe2b8c6a883a9161e2c245bc8d371ad22f446c3858319b635b46348eab14d9361e5278f97162a35046018b6312da327459d8c7d1bc232cc3e78a6f1902110c5ef8f3f1b1233045ff8ddf14fe0d646a88da51b9231842298d870c72339a632c4e30dca158c5648f1f18c92b2625d86e51592372259dcd411b1229fc5ce859b16c625b459d8b151a822cac6408c0317be36246608bff14fe2e742cd8b2916c625b46a883a91a2e352c5b68cb31cb6291c5348b011dee28bc6318f9d1a62334c60a8b151a82300c5958c8117d6293c7cb8f3f15c629fc5b18359159a11d46968357076239c470c8dac99a739846624b3b99a22d246598a4f1f2e2a6454b8c75173e0b3c02d8ab496db293c7cb8b6d162a35045958c8118062f7c53f8b9d0b362ca45b1896d148e29a459d8e851896334c60b8c151a623b5a669ca4f1f2e1f3c5908b151a822cac6408f3f1b1233045ff8ddf15c629fc6018b631aa20ea45688acd1526334c77b8f0318c635a45a58b4f1b9236946ea847503ea2942669cd8919822ffc5718d510752345c54c8a971e0a0b3c0f28d2d15692db633c8b9f95c631d467e8b7e96972b8c5688acd0b06124c66d8e2d1baa2d2c5cf4a4f9a822c546c48cc117fe29fc6018b9d0b362ca45b1896d1aa20ea468b8c9d1a962b345278c971cb62db46a08b151b1233045ff8d510752345c5278e5b192e2b8c6018b9d0b362ca47ae8cd315c6293c6a08b151b1233045ff8d510752345c72d8b211eba29fc6018b6306b22a6454b8acd159e13141378aab00161ad41a48cdb1c86382c6818dcf0b56051c6348ac71a1e35dc3078c6f1919334e6168f291cee05bc6698f311e2634c25b6cd1d17be2e5c5a48b6d1712291c63e8cd11f3a33ac7328e851656305c2588c81190a29a432a8aa31ec530b658a8d41193a31f47ae8d8919822ffc6ef8a7f18062d8c6a883a9173a166c00589cf19b63c7c5978779027638f46af8cd09c7b38f44f08c131859293e5278cb31b1235441d48d17162a35046b78d1d1eaa300c5ce859b1652352c79a8c1b183a304c6688f131a6237747ce807d1c253cd65718b151a822d8c6018f4719022c7c6c48d510752345c6b78d1d1eba293c79a8cb3193a2cac63e8cc117fe377c53f8b9d0b362a6454b8acd159e330c00586b5139e390c70589e11c7a187c0b78c2d0b56334463585e1128e0abc7938d7c9e6b309c54c8a9714e6002c79a8eda949f350458a8d891aa20ea468b8d6f1a3a3d7464e8b6318063d1c6408b2b18fa2c7c6608bff1bbe2b8c53f8359173a166c5278cc3180a30d45e78c131ad233444a38fb0986b309c5658acf186a18047468e8f1c5e38e4583897d1b6d3ec65f78fb0949f2b3c58a8d4116c6300c7a38c81163e2b2c5718c270016392c66d86b51eba36246608bff1bbe35441d48b0f16120e540ac8d3716fa30d46348d691d56293a6b7cf55162a35045b18c031e8e320411284b11ade2c546a08c0317be29fc5b1896d193a2cac63e8b9719662b2c5678c391f3135be6758c849eab2c546a08b6318063d1c6408b1f184e36246608bff1bbe2b8c53f8b9d0b362ca44b68d510752345c6a58acb159a2b3c7aa8c61010a183c4298d0f1ad230d46b78601197a384c70a8ddd1926352c7098ddd028e2c7c6c48a7f162a35046018b9d0b362ca45b1896d1aa20ea468b8c5d1a3a3d747c18e65193234c2649cc851546324c7258d311b0a29547ae8d1c9adf2c546a08b6318063d1c6408d51075236246608bff1bbe3d544298d69186a021464e8b2b18fa309c571896d1a2e2b445658cb31bc234747ae8d6f1a822c546c48d510752345c64e8b6318063d1c6408b2b18fa25b46598de11a3a33045ff8ddf1eaa214c6b4860f1a1e02146a58425175e2b346a08b151b1235441d48d17193a2d8c6018f4719022cac63e896d1966378468e8f5d163e33045ff8f550c1e343c2128df51bbe214c6b48085173a166c59481491a96289c6a381271975351e6a38e131a32285c51d8ddd178e2edc69886e1148a)))) (q (q (ReplayFast.packedGroup 6 0x33e46608bff173a166c6688c031e862ca45b186571aa20ea468b8b911a6231a41b384cb1a1e2da42448c6f197d2ade1298a7e9cb3300c6a08b6312da2c5464e8b9d0b36356c5238a9519a23a0c62580fb1cb231f2527cf97142e2a7a544ca891f2e002c52789e9156e310c6a883a91a2e3b447828a4f15123e5c6218a389e0b325c7828c9718863b446ee8ddb173632141378ae31806350458a8f43173a338c7158af3189a37746ed8c85149235045b1896d1a96322c5ce859b1ab633445c28bdb189239fc7318c4b1bf131366778c4d172a340450a8f9c9e0b0b3c7828bff1a26356c6744ed195c6300c5ce859b1a822ca45b1896d1aa20ea468b8cf919a234745e98d5b196631d41678ce31c562bcc5bf8d311896292c73f4a399bba2c546a08b2b1902300c5b18d4b15322a5c6f28f9d162e28e47094a89956e002c52789e91886295467c8a891f3a352c6458a131cc62aec55c8add18062b34567826f1da22bca52acb151a822cac6408b631aa20ea468b8b9d0b36334468e8bd31ab62a5464b8a4d1dca2f2c51d8cea9513002c52789e918862e742cd8d41162a2ca45b1896d1aa20ea468b8a891bba33e46988d1d152a2952544cab7149e002c4f48c431aa20ea468b8b9d1bb62a2458a8d41173a166c54a8a4d17a62f6c4f34a899a3a33bc67c8b85172a376c6a58c8b1f3a28545098a891a02398c70981e7190927a66018d41162a3d644f44a4d980635045b1896d162a3a147438a41149a291c6258c8519663bec1378b210caa2dfc67eccfd1ba92a2650a8a88949f2adc6218c031aa20ea468b8b151a8232746a58b9d18fa293c5e78c1f184a308c6b18f971b1234746778cf9170a2e546ee8e131e1228545444f099806293c60f8b151a82310c55b8c9d18fa2f3c6118c251ac63e5c6c48c03183e35441d48d171a3a33e47ce4d899a822d8c4b68b9d0b363d7c6c489e799a22e126b1cc431ac62e742cd8d4116522d8c4b68ddb175237746778f5f1a61358e54c8a971bca35441d48d171a962e746b18d1d19de2e145ca89f915123c5a527cc03162a35045898df1185e309c64e8c7d156e002c6a58b9d15a22a645658a971bde2eec6f28abb149e279c6ee8f9d1bb6285450b8f0919de30cc43c84811e2e3b1c6424c339a822adc58a8c0300162c4c6f88a99152e2b2c6138ad1185e37bc6f28abb149e327463e8bbb13ce3e746ee8ddb1e12344c6ef8c4316c635441d48d171f2e28ec72d8b23186635045b18d510752079c5fc8c85145235a2619cc2b0c023bec6c24f09988635045b1896d162a358c7cb8a3b152a3c2464b4d63988635045b1896d10f212047358c85149a358a4f3cb151a82327463e8c431aa20ea468b8b9d0b3633e466889e719f22a6454b8d411bca2c545898df1193a31f46218c03173a166c5948b6312da35441d48d170f6621e468e8c2b1ebe1b546198d3093cf3e5c68e8bd31b11293e2d68adf1cf136266a08b6312da2c5454a853b1d0d2ade1298c0315322a5c60c8de5156e3b4a53fcc030cf23962601cb9d0b36350458a8b6312da35441d48d17193a2b445878acd180629fc6c48a4f1886279c68e8bdf1d0a3a1c5238c4b19663d1c7cb8c5d1dfa2e7c58a8d411e8e3e5c79f8ae31b1235441d48d1713ce34746018bdf149e310c5b1896d14fe3a145238cb316421f3c66d8d6d192e33045ff8b9d0b362c3c5848efd0a5e343c7c68b5d19e92e7e5cf82530d0e31f429d8cd1182a2bd262ecf471f2e35045b1896d162a300c53f8a4f188636246a883a91a2e279c68e8c5d1bba2e6c69a4f479b1235441d48d17162a35044f38d1d18062f7c5278c4316c625b453f8e85148e32cc5908c971d0e312c62e8ae315962b345678f471902309c6338e431c962a8c7748ab9045d319e6c48b9d0b362c546a08a7f180635441d48d1713ce34745ef8a4f18862d8c4b68e87193a3a145238c971e8e32045958c7d0a76334422e8c671966312c5688a99152e2b3408582531bca311455b8dbb19ca305477e8cb493cf2c546a08c9d16c6300c6c48cc117fe35441d48d1713ce396c51b8f971e8e32045958c7d149e310c53f89011a963d7412e81271df202146108b031d3d3d7658a8d41193a2d8c6018d8919822ffc6a883a91a2e279c72d8a371f2e3d1c6408b2b18fa2c7c6598f5d15e2293c6218ae314fe2e742cd8b2915322a5c539800b1bca2aec2b28e7913fa306c609808519a2308478989ec946f350458a8d8919822ffc6a883a91a2e279c72d8cb31eba2bc45278ae315322a5c3d98189146e379458f8a7293cf293c4f38e6d1a822c547ae8a4f188629fc6018b63120232746a58f4719022cac63e8c37162a35045b18c031e8e32045908a4f188636246608bff1bbe2b8c6a883a91a2e352c63080850c1e214c6878d69197a30d47328bbb147530de6108b03186e33140938e60986f2c546a08c9d16c6300c7368f4719022cac63e8a4f188629fc61b8c21117a33ac64249e79f2e1ecc0c488e113ce3ba2736cc971a822c547ae8a4f1b122b8c6018b9d0b362ca46a58a99152e39b459d8f97192e2c846a08b151eba2bc45278d8919822ffc6ef8ae314fe300c64e8b631aa20ea45ce859b15962b345678cdb1c86392c78f8a0b15462cbc79b8abb157216ac635826f18fa1de46af8cd1185a32e279bcd4116c61bb46a58ee91492) (q (ReplayFast.packedGroup 6 0x2d8c4b68d510752345c68e8a5919a22e241298a99152e321c6f24b8995da31bc7cb82531aa20ea468b8d4b1712295468e8aa51cb12e26544800b180635046a58b1519f237746ed8e131712307c7ac8cc31e522bac5c2874919092e266a58cf91bba384c5c48c6f1f2e094c6018d510752345c58a8d4116c62e745688acb162636246898cef1bbe2ecc5f08bd7170a33a47698c731f3a3c6c72d8a7f1be2309c6178b231bde36143008c2a9da72e546a58ddd1c263e746ee8ddb18de3e5c54482531a822d8c4808b15193a352c6458d51142a284c03e8e631da629fc55f855318fa339c07189a71b26316461c8ec71a5232125d9cb891a26362467c8ddd1bb62ecc7ce887d14992ece7ce8b8518de3e5c5d98bb100fa285c50a8d4116c6083c7c580f1140a33343704bb39a822d8c78d8add142e285435e8c031aa20ea468b8b1516262b346ef8e5b1ad230c45d98c61123e343c42b8bc5168a1afc6f88e1b15463b1c6424bb39a822d8c56e8bb100fa285c50a820f162a2b346668c391d8e1b847d58c8517661afc5518e1b190129566a08b151512002c6018c1f1eb23cba5c4caed18de3e5c6a08b6312da2c5454a8b889b1333e46018c23170a21f47ce8a4d942a285c5e7c94d0dc12bb66378f97180635045b18d4b192e2bb45e78c1f184a30646118a4d1a822c546a883a91a2e32746a58d1d154a362452a8c7c949b33e46ee8e131e363e72576caed15962b446018a4d185e309c6f78bbb162a350464e8b2b18fa32cc64b8c6f1f2e2a245b18a99152e37946158a3b15322a5c6a08de5196631bc7cb8a890016094c5ce859b162a2ca45b1896d159a33e46608d45190e33bc6688a950a762f4c7438e81044a12c45258ceb190a34c4551861f1ee528ee6ee8f9d1bb628ec3858c8515462b8430f8e1b13a619546e24aed962a35045268c03185e32cc59186011df63612526ccb3192e31bc7cb8a8910da0a3c00582530fee300c58a8a9916262a5c6f88a4d162a35045898df11902325c6a883a915da31fc7c38cf898ff325c58a8d41162637c46408aed001627a46378f971bba3d447ce4a4d949a30c46f28da91816377467c8a7f13d231fa526cc9718de3e5c58a8d4119022c4c6f88cb30016094c5b18d5107522a6454b8a7f13d229346ef8d691e062fcc6398cf91bca3e7402d8a0914562c841378ae316fe204c63b8cfc981735045b18d4b198a3c6c7094da997f236a417d8c0b1b66129c6d74a4d962a35045ff8d13175233046748a9519f22f4c52682251f393e1e6608bf31f0d3d466018d4116c60a146a883a91a2e352c78d8e130c8628241128a2b1a26377c6878f511ad12826504863f1a822d8c6a883a91e3a37ec6b48bcb1bbe3b946894aed801627a41298a7f18de3e5c6018d4116c6352c09a8c7f19f237745764c7f9aa20ea468b8d4b14aa2a9468e4aed9c263e7478dc07d1e352fce6378f971512002c6a883a91a2e35045b18bf31e063b946398d1d15da330a63bcd4116c60a146a883a91a2e31dc63f8d0e98df2a240058c031a822c547a18c6f183e3cba637cc031a822c547a18a890d7a1a1c12987f7161e31bc58b8b2b185e2d646128c8705b2358469d82fb1872328a5accc031a822c547a18b17185e2cac6138c6f15121af4343858304a6352c5688acb161e2d6458a8d41193a2c5c5958c7d180630bc6138d4f1e861af45b1896d173a2b445658cef148e03ec7688f711dae2c7c6c28849185637bc60c8c23094a2da2768cbff18062c5c6178c27173a166c5948d510752345c6a58ad115322b2c5498d191cca384c70a8a171bba3b4436a84891856343c6f78c231d2634c2768ce150d7a353c6018b17185e2c546a08c9d165631f45ff8b9d19de3d0c7688d510752345c72d8d1918de352c7328e131bba35cc50b80fb148e300c6a08b151e862e742cd8b2916c625b46a883a91a2e0f245de8f1d1cfe3d7c6878e99179e34c442b8d989ae732146138a890d0e160c2cd8ad115962c3c6b98849185637bc60c8c23172231a465f875d1a7615746d54d739806350458a8f43162e30bc58f8d8496b327e478b8b5919822e546b98c0296b337bc61586d5109235846d6855d15863b4c69d4b179a9e31bc6018d41162a2a2412985c91aa20ea468b8d4b173a2a645898a93190237c423a8b1716b2318436a84890fe63a546ef8d0f1ad229fc02d8e7b1bd6187c55b8cef1cd628e46a08b63041e2e742cd8bb51e0a285450b891517ba33345028a0116ed3c167ce8ceb19f232147828cd09473399470a8de2956f352c5ca8ba913f23c5c7638c849d2b2ffc74a8d1296b3300c5448d41162a3d0c6378b131be211d42c18d510752345c6d58b590b06300c6a08b151e862a246378b131be211d46488dab156e2c5c6a782531aa20ea468b8b9d0b363a545ff8e5b147233e46688d5b0eba259c6878d65122a168c05d8ceb155935966a58d191cca385450b8d649473300c58b8a3896b334746898cf916b1378e6f18c849e0b168c6ad4e959a82330467c8b6312da3b5c53f8e949a9f31bc6018d41162a3d0c54485831626325c6598ed1190237c423a8c9118c20b6436a84891a9e2ffc6898cc119f228e676b8a389a9f35045b182851aa20ea468b8d4b1bbe343c6b488f518ee2fcc6a78bb51cc93b466178b2308863612637ca99152e37925b4cd41162a) (ReplayFast.packedGroup 6 0x3b6454c8a971bd22c4c58a8e0b0d6a27a459e8adf1dd22bc45448b6f163e29ca76cce5b1db2365c07a88591b323a5c6348b909dd32a2456f8ae519862a247218acd159e3ba455d8ab9045d3ba65ce859b16523ba47988d311a0e2a02644ccc31bba32247988c0b0f663e5a661ccc31f2e2c546018d411eb2307c5148f2f0d6a35441d48d1716c6352c5b98a9d16e628a454c8b15180635047ac8c1f1e5e326c54b8de91aa20ea468b8d4b13f22a245b38c391dc127e672d8bff172a27e478b8bcf151234545798c02979f3ab443e8bce953b2a747638bff1cb634646ee8f9d1bb6384c5d88ab1990a2ac45008c811ea62c8c6318f4c9d8f352c5ca8ba913f23c5c7638c8496e728a454c8b15180635047ac8c1f1e5e326c54b8de9139e2dcc5d289e10d6a2b7c64b8af1151234546a883a91a2e2b2c5668acf192a2dd45fb8f111f3a285450b8e4f17fe396c5518b211c95393e58a8c031a823d6460f8a291e5e273c4f086b5192a2e945b98c97151234545668bf71e2237746ed861f15be2d9c6a883a91a2e2a645498ead18723a4c7278dc3084a39725bacb15180635047ac8c1f14523cbc4e789e10d6a325454c8c9b152e37a45b98ba515be325c5448d15153a3c446ee8f9d1bb628546428b75162a300c6a08f59183e28a47978d510752345c6ef8e071cb52dd65ff8b74953b2a2468a8acd18723a5a661ca2915be2a2468a8d510752345c6618a9d1cb62ffc5d48c8513f22dd254ecb15180635047ac8c1f14523cbc4e789e116261ad456f8a9d15b2386c7088a7f098a326c4478e371a9a0d2464b8af115a22a645658a97152637a46c8847519221b543f98bfb1cf6383c6de820d054637da54eccc3162a300c6a08f59183e3cbc64d8a891a962a6454b8a9d1bd236445728d191bba3e746ed8e13142a285c7638c84953b2b3c56f8acb15e22a247258cc315393d4e6a08b631a9637747ce8ddb1c263d4c6424cc3962a300c6a08f59183e3cbc64d8adf15e22a245b38a9915962a5c5678cc30eba2b6456f8a8916ce30e45c54cc39c9637a430f8cc317e22a22661cc391b8528a658a8c031a823d6460f8a99152e28a45758cc30d6a382c58a8c031a823d6460f8a2915d6330c35a8a891c862c4c5668acf1c1228a43ae8c7a9c13382458f8e1102de187c5324e09962a300c6a08f59183e2bac66189cf16e61ad47048af11512390c5688acb16262b345678e4b154605bc30f85ab18f609bc1e78e11185e3d347078d990de235d263dca8915d62d9c30f8c391b8528a65448a2915ca352c68c8ddd1f3a376c7098a1718f6321268ccb9d0b362ca46988e159a9638543a481eb05a2346450e8e649c2b321470a8ceb10fa253450a8a1716ed28a65148f31145237746ed8c8517122dbc58a8c031a823d6460f8f2f1936223c4e78ba50d6a382456f8af115123e745398a17153e3e5c16c8c39194627dc5618dad168631525c4cadf162a300c6a08f59183e3cbc5448d1519663cc47ce8a151c0e377c5ff8b7494532c546018d411eb2307c79786b5139e278464a8b73174a326c56f8af11512390c68a8a9915962c4c54b8acf15e63c446598b211bd2392c0b7839516fe3d347084f11973a166c6a08b15165234c467c8cc117fe300c7ac8c1f1aa20ea468b8b9118d230e41b38f111a1d325654c8a97190e382a703cb15180635047ac8c1f16c635441d486b5139e381c64a8ba51b2228a47cb4d919936223c35a8c03162a2c4c16c8c9108ea3642544cc031a822c540058a891712309472c8f591e5d396672c8b9d14b231bc7cb8a5519f23e744a78b151a8229c45768b3319de344c50b8a1515322a5c6f28aa5170a37746ed8c031712309454486bd0d0e1fdc5b181491aa20ea468b8b0f152633a47538c391d2631a468786431946367c17d8c0f168a3ad252ccaed14aa2a945c28a4519f237746ed8c03171230946378f9715121af43fb8d4116c605246a883a91a2e2c545ce8a9915962c4c54b8acf1526396452c8e5b14ee35441d48d171cb2296472d8ddf14aa33e46d44a77990a2b846f28f9d142a285c7ba8cef19d23a9c61c8e9318d23b8468781a90c8629dc59e8d9f181e2d127bacd4116c625b458a8a95044a3dd2552ca5519f237746ed8d510752345c72c8aa514aa33e46ee8ddb149e32146718acd17122fdc35f8ae70fca300c6128a890fee2a645658a97159e2a8c5168d431bca229c55f8c091c19338e5668b8917ee338c35f87e5180630946378f9715121fdc6a08b1515a22a645658a971bca3e7430f8f731a522b6456a8def18de3e5c52a8cf91f3a253c58a8d4114e22bb45998d131bbe316454c8a971bca2e2454486630fee2d8c4808c9d1aa20ea45fc8d751ad2339c6378f97162a350452a8cf91bba300c7a88f4f1901339e65182fb19ce23147c88ddf1bba35045b18d510752352c5dd8c771ad22fe47ce8aa11c253e466408b2b1f2231f463980e31b1937be6f78d9f185e30c47a88c80954b29646ef8e5b154a300c5c48c2515122a6454b8acd0fca2a8c6a1861f1bc92a966428da998062e246128c6f1f2e2a24436828f0fee35045b18d5107522a6454b8de51f3a28a65148d69186204d46d44a5995da31bc7cb8d4116c625b45ff8d1314b233a2527cf9d15da31bc5274e599712094c54c8a97190e379252acaed18de3e5c5ce859b1a82))) (q (q (ReplayFast.packedGroup 6 0x3a4c5c28cd1165234c456e8a891c92300c6a58c8b161e2c4c5848f9d1cc6321c5828e2d116a291c7cb8f4319063b045af8df3181e2c8c7be4a4799fe291c6a08b6312da2c5464e82251d0a3a0c5e48bc701f631f45958a3d1901310667f8d4116c625b46208ed71e452b7656e8e9319fe382c5448d15180635441d48d17159a29045238ee3153533166628d4a95bb3a4c5ce859b1a822c545948add1a6237746ed8e0b1aa20ea468b8b851a3a33fc5448cdb18062d8c4b68c9d1a963bec5908ae31ada373c75e8a8919b6300c6a08b151df62f6a75ec7cf04de32147cb8c7d1d7a2a547834bdb964219546b64add951234546018acd15ba3b8a5c9cc85165e3d2675e8f489d272c546a08c9d1d262e4c5b1896d19fe2f6c5cb8c7d148a3a045d48c031df62a2466d814904de029c6ff8dd097533a4c5d48f9715c61ba43ae8b9319fe29146238a891c8639046a08b6312da2c5464e8acd159e2a4c5ed8b971d0231f4625826f1f3616aa5d4cb9319fe29146a08b6312da2ea45d384251d262e4c67f8a451a822d8c4b681491aa20ea468b8bdb1eea3a047ce80a719f2337c6608a6d19dd2e9e6428e9317b62e9a677cd0f17fd2ea667f8a451c162e745d48cef1eea33aa56bca8919b62c546a08c031df6327458f8c8114de31f41378dd115ae290c6a883a91a2e3c02536cb0f161218a45364b93972631a458a8d4118063bec67f8a451466382c5448cdb1aa20ea468b8c9d16c60d9c3408aef14862b5c58f8c8117d229bc53d8ca118fa28341378d011ba22a5c7cb8a951e02344a577cb93162a35045878b0915de2a545ae8c69162a35046018efb1512336c7cb8af715de2f9c340836719fe29145198b6314ba297c6508a0d13fd2d765ae8cf49e033c0468749ff9a022a5c0508d6c952f35441d48d170eba259c6428d0f17fe2ea25c9cb151a82300c77d8cff1466311c5b1896d193a35441d48b9d0b362c3c5848e9317ce2f6c54a8c391f2e2d7467a8b9316122c3c6a08b6319fe29147498b5d19ea2c5454a8f9717ce300c77d8a33188e2a2466d8d510752345c5ce859b15322a5c4ff89fb142e2e546508bbf1f3a2ffc5218a7d1722396c6408ae30f9e110c6138c2f1baa3a447468ae10f062c1455a8c451c292e4e5c98a0d142a29ec5fa8a6319f22e446408a5b198230645958bff18fa377c7af8d69188621245bc86d502d61b944fb8da50eba38525c9cb09161e35045b1814919fe29147498bdb16ba33d458a8a951f2e2e4c66f8be71d4e31b45198a8919b61d8464e8d5107522b2c5678d011f461b844f989ef13e2296c51f8a7d14d629846408bcd184e2cac571824d196e1cbc5e08c7d1c9639447298a8716b636fc62b8b2f1bbe35745ff8f92947f35045b1814919fe29147498bdb19be2f9c51981cf147d296e6a08b63162a290c58f8a5b14f63202749cb151a82300c77d8cff1c162a2466d8b671aa20ea468b8b9d15322a4c68e8d1319de33e45ca8ba9142a34047498c3915de32146878ad315b210941ba8d7905463742577ce0b1aa20ea468b8b151a82347467c8a15173a33bc5d48b951a26300c77d8a8919b62a645498d011d2632146878aef084a347a50aca151f392b865448acb159e2b845518e4a99ff33fc6618cb3192e2a2466d8d1518062e742cd8d41162a2ca45b186ed1aa20ea477d8af319e232cc5908b151a82300c77d8cff17ce2b8c6618c971512336c5b1896d029235441d48d17193a28cc5258bdb1d6631642908d6d1baa3284634837504de31f45378f5f1902024c7da8c851f2633ac5ff8a151f46343a759ccff17b6292c58a8d4118063bec5718cc319662a247218b6312da32745668acf1d6632cc5448cdb162a35046018efb1e3e33fc5258ae31986325c7218e4118e22d8c3768d510752345c64e8d4b1526280c5a88c3b1cea2b146bf8b7f0bb21aa475e83c9096231f47328cf9184a3bac6888f9496a333fc5ed8a4b19662c8458a8d4118063bec5718a891c862d8c4b68c9d1a962b34567822f07a6312c5a88e7f18fa310c2d183c9096229bc7328f9719021f3c16c8cce9d6732147598cb31512336c58a8d4118063bec78f8cff14962b8c6618e431c8232745498e75158a2ae45bf8ceb18fa3dd45378f9719021f3c617844313d62b22759c22f07a6312c5a88e7f1d0231f46218a9514de3e5c64087cf185e110c4f58ac91d6533c66988ead1bba2ffc78f8ddb1bbe321459781071f3a33c46574cff9986382c5448d15180635441d48d17173a34746778cf9172a2ea46428af3170a3e7450a8d00998732cc5518a8919b6300c58a8d41193a2b847da8c8114de31f46618ad71df6195467f4cc399662a8c5708a8915962b3c7258b2119653ed65448acb159e3ed2705ce0b19863d640938f311a96097477c81891f2e300c5448d15173a166c5948c0b1cc22bcc6928d309c172a6454b8cc31eb2049c70586b51d3a37a45758af1151235441d48d17162a2b2c5898acf1cb627a45518fb316793d666618b15180635047ac8c1f151235441d48d1716c6352c56f8ee915761ecc2b28ec71cf23e5c5728bff0d6a34646ee8f9d1912376c7098bb11562396a774cee919862c546018d411eb2307c5788a891a2a35441d48d17173a166c5688a9915962c4c54b8acd1c1637a474e8f311bce151435a850513d22a9c59e8c2f1822) (ReplayFast.packedGroup 4 0x29bc63e8f9d04de3a4c6a58c03151234545798b9d0b362ca46988ddd1bb628546878ae31c86322c5668acf1426285c5de8e63190a187c02d85aa9c173a4c7058a891a2a300c6a883a91a2e34745798b84995f3a4c5448d1518062e742cd8b2915e634c47ce8e93173a166c6a08b151652300c5448d1515e634c46ee8ddb195e32145c28b6312da33fc7058d510752345c68e8b4919a230646a58c411c263bec6458a13148e398c7cb82d918723cea657cd0f15ba35441d48d171d2635046018a891a2a2bcc7568bff1cb6382c5c28d1d173a166c5948d3116c61bb4121863d195e3e72687cadd1aa20ea468b8e931a962c546a08c03151234545798ead17fe396c6ef8b9d0b362ca46988ddd1bb6382c5c28d1d15c63bec67f8cdb16c61bb4687837515ae35b4212806517252b767498e0b1aa20ea468b8add1a3a2e146018c23151234545668c391f552b7656e8e931512336c68a8c03173a166c6a08b15165235441d48d17193a2a645498e49152a3e5c5798b2118ea0dd46988ead18fa37745ff8a6f1bb6343c6408c27198a2b846f14e499d262a2468a8c03173a166c5948e4918822bcc6984e49951234546018acd1c92308c61c8faa9c933a4c5ce859b1652352c6988ddd1c2639245098cc49c9335045b1896d19fe2d245ce859b162a)) (q (ReplayFast.packedGroup 2 0x3e5c5798ae31a6237746ed8c9d19022c7c6428d5107523a4c6a58b151a82300c5448d15195e382c5798ead17fe377c66d8a951f2e2b7464e8c81196e2cbc68b8e5b173a166c5948d3119fe2d8c3768f48990b32145cd875d1baa35b461c8b86993b3a4c58a8d4118062a2468a8af3173a166c5948d31193a) (ReplayFast.packedGroup 0 0x2c545ce8d410b362ca46018a8916ce345466d8cff1d2632bc6398e0b152a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000040080081000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000040080081000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [9,34,58,66,102,106,114,156,163,175,186,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b81,b87,b93,b120]) rfl
