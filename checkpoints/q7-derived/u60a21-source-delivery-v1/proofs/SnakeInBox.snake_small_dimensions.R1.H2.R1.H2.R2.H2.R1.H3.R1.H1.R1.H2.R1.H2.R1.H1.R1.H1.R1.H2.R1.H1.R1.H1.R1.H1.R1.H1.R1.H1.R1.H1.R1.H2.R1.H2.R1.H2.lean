import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53332287234073)) (leaf 123705863954577)) (.fork (leaf 4473321) (leaf 58384765))) (.fork (.fork (leaf 136903762026649) (leaf 35736342700049)) (.fork (leaf 4555201) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 7129)) (leaf 95115071070253)) (.fork (leaf 4588017) (leaf 134702322327605))) (.fork (.fork (leaf 49796268086) (leaf 693292364427729395758477246472)) (.fork (leaf 4407759) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4571583)) (leaf 673482905652376172523805573128)) (.fork (leaf 137997233119323) (leaf 62127843418185))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 57731139264581)) (.fork (leaf 123709622493385) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 53582199)) (.fork (leaf 105015642808479) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 123709622493337) (leaf 80823165411331)) (.fork (leaf 58384717) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374799) (leaf 66524279119897)) (leaf 1158785629363639204299945443412)) (.fork (leaf 647) (leaf 4555189))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 96218610196615)) (.fork (leaf 101716973658265) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 109410601984131)) (leaf 119309428007063)) (.fork (leaf 123709085556881) (leaf 475188568873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 47245819920)) (.fork (leaf 57645927) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4571567)) (leaf 53942691)) (.fork (leaf 66526426865689) (leaf 51132995575837))) (.fork (.fork (leaf 112707257344075) (leaf 53002939)) (.fork (leaf 24740152582149) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4538837) (leaf 792339655980340863884071403552)) (.fork (leaf 583) (leaf 53385567))) (.fork (.fork (leaf 47834058006599) (leaf 35738221977645)) (.fork (leaf 56171187) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 46173003905)) (leaf 4407743)) (.fork (leaf 444985893593) (leaf 463107498759))) (.fork (.fork (leaf 58384681) (leaf 4506089)) (.fork (leaf 48934106505241) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 657)) (leaf 18144022437905)) (.fork (leaf 4456905) (leaf 48933972287513))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 106113677893785)) (.fork (leaf 457066963705) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1158785629363652716749034913876)) (leaf 70927023743073)) (.fork (leaf 1079557465668652625655670014100) (leaf 4473271))) (.fork (.fork (leaf 106115288719541) (leaf 742796666782183246296282071052)) (.fork (leaf 792339658304644129070137081888) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 136903762026697)) (.fork (leaf 70927023611969) (leaf 132506252353741))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 931005867666333557036501631032)) (.fork (leaf 35736342749201) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 99509896421429)) (leaf 67627683438675)) (.fork (leaf 4440475) (leaf 26941055115281))) (.fork (.fork (leaf 4407727) (leaf 1183547452611514839356069757022)) (.fork (leaf 455456154355) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4555257)) (leaf 74225826193411)) (.fork (leaf 1228113899115946189564484649072) (leaf 42951385169))) (.fork (.fork (leaf 17043571204103) (leaf 42414448713)) (.fork (leaf 46732801122309) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 56515293)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4235779) (leaf 54893079))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4342113)) (.fork (leaf 66526426767385) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4268551)) (.fork (leaf 133605897822307) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 469013799703) (leaf 466194883345)) (.fork (leaf 693292364427837485998026178568) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 812149115899509319876720754696)) (leaf 955748349207967563039883952259)) (.fork (leaf 106115691372719) (leaf 470624609051))) (.fork (.fork (leaf 4563499) (leaf 851768033450220264447797690392)) (.fork (leaf 593) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 85218258296859)) (leaf 452368769771)) (.fork (leaf 4522497) (leaf 53328528793617))) (.fork (.fork (leaf 40132468775) (leaf 66524279119913)) (.fork (leaf 4227353) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 737863646672391243276268879882)) (leaf 931005867666333555936184696888)) (.fork (leaf 44) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 100616656707719) (leaf 55024167)) (.fork (leaf 132507057627309) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4489629) (leaf 470758843163)) (.fork (leaf 62127843385361) (leaf 4292929))) (.fork (.fork (leaf 120407060602907) (leaf 56498907)) (.fork (leaf 55253571) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123705863938201)) (leaf 629)) (.fork (leaf 575) (leaf 53328528777233))) (.fork (.fork (leaf 67627952005219) (leaf 15976151900248694787)) (.fork (leaf 4424149) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4489665)) (leaf 671)) (.fork (leaf 631) (leaf 66527500738633))) (.fork (.fork (leaf 4440533) (leaf 58384695)) (.fork (leaf 52229017165851) (leaf 21442020302851))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 89619258433539)) (leaf 131407143362735)) (.fork (leaf 4325729) (leaf 17044242358287))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 698225385127853240133640929290)) (.fork (leaf 434515632827) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4301323)) (.fork (leaf 30238247673863) (leaf 4374811))) (.fork (.fork (leaf 623) (leaf 57826173)) (.fork (leaf 443509318355) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4211031)) (leaf 4588001)) (.fork (leaf 4276505) (leaf 58384657))) (.fork (.fork (leaf 4571541) (leaf 106115691372703)) (.fork (leaf 4506055) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033818471898054197563752480)) (leaf 53332287332425)) (.fork (leaf 4243811) (leaf 96216999387271))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4440451)) (.fork (leaf 53778831) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 437468783299)) (leaf 4210959)) (.fork (leaf 112707257344069) (leaf 29140078338053))) (.fork (.fork (leaf 53926305) (leaf 14844413698051)) (.fork (leaf 72019286728707) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 673) (leaf 139104127393965)) (.fork (leaf 112711552868493) (leaf 100615985504407))) (.fork (.fork (leaf 130303739125805) (leaf 55990941)) (.fork (leaf 57088803) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 24 8 (by decide)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4211055)) (leaf 4456879)) (.fork (leaf 48051224604) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4325659) (leaf 472369652513)) (.fork (leaf 68727329169461) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 455590388467)) (.fork (leaf 123709622509721) (leaf 132504104607917))) (.fork (.fork (leaf 88521357598865) (leaf 66528306044981)) (.fork (leaf 4210987) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 54499815)) (leaf 4456953)) (.fork (leaf 1005271995260933923337441165334) (leaf 226))) (.fork (.fork (leaf 139105067229307) (leaf 124805778268291)) (.fork (leaf 139100905971885) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 41877512257)) (.fork (leaf 4424105) (leaf 127004935774343))) (.fork (.fork (leaf 123709622509781) (leaf 4424081)) (.fork (leaf 639) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 128107668906183)) (leaf 53332555767885)) (.fork (leaf 461496689413) (leaf 64328208916533))) (.fork (.fork (leaf 4292893) (leaf 122606218076311)) (.fork (leaf 4506001) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 53332287348761)) (leaf 4596271)) (.fork (leaf 132503030833297) (leaf 4407687))) (.fork (.fork (leaf 4538769) (leaf 4211015)) (.fork (leaf 99517413531813) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 47380054034)) (leaf 445254361817)) (.fork (leaf 1049843277800734667185862017064) (leaf 96218744414351))) (.fork (.fork (leaf 54352341) (leaf 127008828055651)) (.fork (leaf 1129071441495703231432567619656) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4456945)) (.fork (leaf 132505178595533) (leaf 29139004497941))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 138004481728683)) (.fork (leaf 140204578857083) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 69827109511223)) (leaf 51944013910)) (.fork (leaf 106113677861009) (leaf 84122371432583))) (.fork (.fork (leaf 435992208065) (leaf 70927023808625)) (.fork (leaf 141302345244833) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 56924943)) (leaf 136901614280857)) (.fork (leaf 1158785629363652716749034520660) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 35738356211743) (leaf 133606032564323)) (.fork (leaf 99509627953173) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 141303419248833)) (leaf 4596271)) (.fork (leaf 1208302022488926717672722595944) (leaf 99513654517813))) (.fork (.fork (leaf 48453926946) (leaf 88521357615255)) (.fork (leaf 615) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 54680061)) (.fork (leaf 83022322917507) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 42334217707533) (leaf 442032743119)) (.fork (leaf 69823350956063) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4260135)) (leaf 46843117578)) (.fork (leaf 100617059377319) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56351433)) (.fork (leaf 70926889525345) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53975463)) (leaf 112707257376845)) (.fork (leaf 464449839883) (leaf 62129722662957))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4555265)) (.fork (leaf 4456887) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 633)) (leaf 891386950410734484999266664488)) (.fork (leaf 53330676293663) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4407775) (leaf 117110136316053)) (.fork (leaf 54532587) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4227357)) (.fork (leaf 16079734143533146123) (leaf 72019286777859))) (.fork (.fork (leaf 54663675) (leaf 478410187567)) (.fork (leaf 911196408632676376074215096368) (leaf 133606435217507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 18144022454287)) (leaf 122608365592731)) (.fork (leaf 99515801968661) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 62125695672337) (leaf 440690401997)) (.fork (leaf 437603017411) (leaf 4358523)))) (.fork (.fork (.fork (leaf 4391291) (leaf 4473301)) (.fork (leaf 4506031) (leaf 4555249))) (.fork (.fork (leaf 31339772813353) (leaf 53401953)) (.fork (leaf 129208120270947) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1105924)) (leaf 990414901474535384244131266576)) (.fork (leaf 127007083520135) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 122) (leaf 96217938927759)) (.fork (leaf 68726792233005) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 53598585) (leaf 55433817)) (.fork (leaf 935920755438411884356153589818) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4243813)) (.fork (leaf 43432789811215) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 106115557138605)) (leaf 120407194820635)) (.fork (leaf 70927023349823) (leaf 89619526868995))) (.fork (.fork (leaf 4260137) (leaf 119311441764553)) (.fork (leaf 138003407855771) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 106115288703129)) (leaf 123709890928845)) (.fork (leaf 136904298930329) (leaf 467671458581))) (.fork (.fork (leaf 112706183635021) (leaf 69827109511255)) (.fork (leaf 54494462076) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 137997098901595)) (leaf 4399639)) (.fork (leaf 50601672770) (leaf 54628696190))) (.fork (.fork (leaf 70927023808577) (leaf 172)) (.fork (leaf 56531679) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4276485) (leaf 67626341195803)) (.fork (leaf 58399683) (leaf 54712833))) (.fork (.fork (leaf 4374801) (leaf 133)) (.fork (leaf 965653078595662189055595044870) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53332555702301)) (leaf 436126442177)) (.fork (leaf 4530727) (leaf 57252663))) (.fork (.fork (leaf 57285435) (leaf 4555191)) (.fork (leaf 807196751205662006868798095366) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4456849)) (leaf 54122937)) (.fork (leaf 437334549187) (leaf 455858856691))) (.fork (.fork (leaf 118208171532423) (leaf 70927023825007)) (.fork (leaf 1015176725534081272640691126410) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1129071441495734758279226654792)) (leaf 56892171)) (.fork (leaf 443643552467) (leaf 47782756376))) (.fork (.fork (leaf 4374827) (leaf 1208304440598833875863278518376)) (.fork (leaf 114912724033613) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 72018749874179)) (.fork (leaf 48856629288) (leaf 4522393))) (.fork (.fork (leaf 53205321) (leaf 91818415939715)) (.fork (leaf 4440573) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 693292363247137775041065943048)) (leaf 114912724066449)) (.fork (leaf 457201197817) (leaf 55417431))) (.fork (.fork (leaf 42334217805837) (leaf 4506063)) (.fork (leaf 136905372803273) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 585)) (leaf 85218258313243)) (.fork (leaf 129207986053219) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 136905372803241) (leaf 56711925)) (.fork (leaf 138005018599603) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 66528305913909)) (leaf 653)) (.fork (leaf 57105189) (leaf 123708011454621))) (.fork (.fork (leaf 4571523) (leaf 69825498701855)) (.fork (leaf 4424085) (leaf 4489633)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 125909315919971)) (.fork (leaf 4211023) (leaf 4260151))) (.fork (.fork (leaf 4276503) (leaf 871577492225609515379708264480)) (.fork (leaf 70926620958785) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 464584073995)) (leaf 138004616012003)) (.fork (leaf 990414902064898750246514917392) (leaf 5014111))) (.fork (.fork (leaf 4456857) (leaf 132507191861423)) (.fork (leaf 1267728283084202655529647472768) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 31339772813337)) (.fork (leaf 4260169) (leaf 4407683))) (.fork (.fork (leaf 67626206978075) (leaf 141303956119745)) (.fork (leaf 48934106603603) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 931005867666333557036501762104)) (leaf 250)) (.fork (leaf 31339638497305) (leaf 116008879808643))) (.fork (.fork (leaf 4571585) (leaf 66528440164439)) (.fork (leaf 96217938911367) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 110510650499207)) (.fork (leaf 130) (leaf 48934106603545))) (.fork (.fork (leaf 4210971) (leaf 4522489)) (.fork (leaf 439079592649) (leaf 88521357615247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 86322064891931)) (leaf 106114751766673)) (.fork (leaf 1010214688548219814063071363096) (leaf 70925010083873))) (.fork (.fork (leaf 107213323526147) (leaf 121510062301261)) (.fork (leaf 55530505150469) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 105015105872015)) (leaf 4325755)) (.fork (leaf 88521223381137) (leaf 123709890863261))) (.fork (.fork (leaf 55531042021381) (leaf 57731139051561)) (.fork (leaf 53331750395977) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4309347)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1247920940039705221736103870584) (leaf 476665144109))) (.fork (.fork (leaf 106115691307167) (leaf 48185458718)) (.fork (leaf 80823433846787) (leaf 52642485)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4260129)) (.fork (leaf 1188499817268455153417153937504) (leaf 56695539))) (.fork (.fork (leaf 107211712913411) (leaf 4276553)) (.fork (leaf 98) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53762445)) (leaf 121510330736837)) (.fork (leaf 55528894341157) (leaf 41743278143))) (.fork (.fork (leaf 110511187370119) (leaf 476799378221)) (.fork (leaf 665) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 112705378295877)) (leaf 56138415)) (.fork (leaf 137997098901619) (leaf 4465183))) (.fork (.fork (leaf 44964896879) (leaf 4358465)) (.fork (leaf 68725718556749) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4276569)) (leaf 99513654485013)) (.fork (leaf 4407767) (leaf 38521659407))) (.fork (.fork (leaf 17044108140551) (leaf 18143888220177)) (.fork (leaf 4522421) (leaf 4489645)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4522465)) (.fork (leaf 101716972740661) (leaf 67627683438643))) (.fork (.fork (leaf 453979579121) (leaf 112711552966797)) (.fork (leaf 4260193) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 443777786579)) (leaf 133605897429091)) (.fork (leaf 44535388905489) (leaf 4342033))) (.fork (.fork (leaf 97318390046765) (leaf 123709622067353)) (.fork (leaf 4432411) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 33538661785629)) (leaf 911196409186092209084383756336)) (.fork (leaf 120406926319643) (leaf 70926084087873))) (.fork (.fork (leaf 57056031) (leaf 68725987057741)) (.fork (leaf 668530540958600925356459376646) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 118207768879239)) (leaf 85214231765019)) (.fork (leaf 53008689) (leaf 43354087511))) (.fork (.fork (leaf 43756789853) (leaf 18144022437911)) (.fork (leaf 4424161) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 89620063739907)) (.fork (leaf 85214097530891) (leaf 137997233135739))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 62128917192721)) (.fork (leaf 121509793849421) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4465183)) (leaf 822024830477183337389646970892)) (.fork (leaf 464852542219) (leaf 4587991))) (.fork (.fork (leaf 141304224686273) (leaf 85221614641283)) (.fork (leaf 35737953558581) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4473257)) (leaf 4440493)) (.fork (leaf 4407711) (leaf 66524816023605))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 110512261177481)) (.fork (leaf 4391267) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4260113)) (leaf 42336097181701)) (.fork (leaf 693292364427837485998026178580) (leaf 132506252353681))) (.fork (.fork (leaf 58384741) (leaf 681)) (.fork (leaf 35737416605737) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4325655)) (.fork (leaf 55073325) (leaf 123709085573325))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456897)) (.fork (leaf 62129454227497) (leaf 34638307581975))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1010224360840251973481320742936)) (leaf 4325661)) (.fork (leaf 124802288099427) (leaf 97318524526737))) (.fork (.fork (leaf 54696447) (leaf 35737416605713)) (.fork (leaf 4276533) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4342031)) (leaf 599)) (.fork (leaf 99509359501333) (leaf 112706183602245))) (.fork (.fork (leaf 138003407790235) (leaf 53746059)) (.fork (leaf 62129453998121) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 132506252353737)) (leaf 58383297)) (.fork (leaf 117111747322053) (leaf 66527500509225))) (.fork (.fork (leaf 476933612333) (leaf 1247920940039705221737177612408)) (.fork (leaf 86322065793051) (leaf 57072417)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 106114751766697)) (.fork (leaf 100617059360903) (leaf 127008962797667))) (.fork (.fork (leaf 56548065) (leaf 4227345)) (.fork (leaf 53332690001951) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57629541)) (leaf 110512261111943)) (.fork (leaf 99509896388629) (leaf 4334095))) (.fork (.fork (leaf 122606218076303) (leaf 55827081)) (.fork (leaf 52883652708) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 55531042086981)) (leaf 69823350956087)) (.fork (leaf 110511187435657) (leaf 53689057392))) (.fork (.fork (leaf 53017886822) (leaf 1158778375661147563935220793428)) (.fork (leaf 4587977) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 51129505521691)) (leaf 4571547)) (.fork (leaf 45636067449) (leaf 4407707))) (.fork (.fork (leaf 450892194535) (leaf 62129722466349)) (.fork (leaf 35736342732817) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 58384669)) (.fork (leaf 4424129) (leaf 138004750229731))) (.fork (.fork (leaf 92918464454791) (leaf 39192829977)) (.fork (leaf 58006419) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4555261)) (leaf 4276521)) (.fork (leaf 132506789404841) (leaf 4243757))) (.fork (.fork (leaf 55450203) (leaf 54335955)) (.fork (leaf 4358505) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 103916265447477)) (leaf 70926889394241)) (.fork (leaf 4325697) (leaf 54155709))) (.fork (.fork (leaf 70926889525313) (leaf 4473289)) (.fork (leaf 29140078370853) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 713101823203226734181224775704)) (leaf 101717107974313)) (.fork (leaf 4571549) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 123708011454609) (leaf 4424117)) (.fork (leaf 940910596906454227163330347068) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 54139323) (leaf 87421577486363)) (.fork (leaf 53959077) (leaf 42280214599))) (.fork (.fork (leaf 4292909) (leaf 106115288703145)) (.fork (leaf 4309253) (leaf 4358443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 120406926254107)) (leaf 4342043)) (.fork (leaf 127008828317795) (leaf 56335047))) (.fork (.fork (leaf 16079800114231795843) (leaf 38655893521)) (.fork (leaf 106114751783085) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1084509830362490931463398277174)) (.fork (leaf 76425118900227) (leaf 123709622395033))) (.fork (.fork (leaf 132503030849709) (leaf 4260185)) (.fork (leaf 137997233119347) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 732911281978543932467369508872)) (leaf 1049843277800734667185996464168)) (.fork (leaf 641) (leaf 50467438656))) (.fork (.fork (leaf 95111044505613) (leaf 475322802985)) (.fork (leaf 5014110) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 767577834835439091427274276886)) (.fork (leaf 58384761) (leaf 478275953455))) (.fork (.fork (leaf 4227457) (leaf 139105066262651)) (.fork (leaf 35737953542169) (leaf 112707257475149))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 68726792429613)) (leaf 136904298930377)) (.fork (leaf 673482905652448238364382035976) (leaf 4391245))) (.fork (.fork (leaf 4227393) (leaf 57269049)) (.fork (leaf 101716973494325) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 70926889590881)) (leaf 4571537)) (.fork (leaf 53332555767837) (leaf 432904823479))) (.fork (.fork (leaf 134702591025205) (leaf 55777923)) (.fork (leaf 58186665) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 54843921)) (leaf 114912858317001)) (.fork (leaf 58384725) (leaf 4260121))) (.fork (.fork (leaf 62127843418129) (leaf 990414902064898750246649135120)) (.fork (leaf 4391241) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 106113677910169)) (.fork (leaf 931005867408065628105368862776) (leaf 4211043))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4571545)) (.fork (leaf 98416693764227) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 138005287166179)) (leaf 87421443301511)) (.fork (leaf 57662313) (leaf 53188935))) (.fork (.fork (leaf 53330676293657) (leaf 4325657)) (.fork (leaf 1059748007188411278803332268172) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 47832447000599)) (leaf 871577492225609516479488393296)) (.fork (leaf 52212482138) (leaf 118210990497927))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 132505178579089)) (.fork (leaf 4497955) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 99517815234611)) (leaf 52231030431771)) (.fork (leaf 56187573) (leaf 4505987))) (.fork (.fork (leaf 55530505183301) (leaf 467805692693)) (.fork (leaf 139103053652125) (leaf 4522453)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 732911280207620468745741565960)) (.fork (leaf 56908557) (leaf 141303956250849))) (.fork (.fork (leaf 4571573) (leaf 4260175)) (.fork (leaf 87420906365063) (leaf 138005018534011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4268551)) (leaf 4260161)) (.fork (leaf 58203051) (leaf 4456929))) (.fork (.fork (leaf 51809779796) (leaf 673482905652448238364382052360)) (.fork (leaf 85214231748619) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4309327)) (leaf 4227333)) (.fork (leaf 29138736029701) (leaf 460154348287))) (.fork (.fork (leaf 131403384938639) (leaf 136903761928345)) (.fork (leaf 645) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 110512261243017)) (leaf 55958169)) (.fork (leaf 911196409186092210184164016208) (leaf 440556167885))) (.fork (.fork (leaf 94018647187587) (leaf 452771472107)) (.fork (leaf 732911281978543928618877485064) (leaf 56154801)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1129071441495734758279361364040)) (.fork (leaf 655) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 58384665) (leaf 70926889590897)) (.fork (leaf 4522397) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4506057)) (leaf 469282267927)) (.fork (leaf 64328477483107) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 119311441764505) (leaf 123705863905425)) (.fork (leaf 713101822022495500225963294736) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 807196751205625974773244248070)) (.fork (leaf 141303956250817) (leaf 123708011454623))) (.fork (.fork (leaf 53565813) (leaf 130305886822477)) (.fork (leaf 54876693) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1188490447982663666200514658400)) (leaf 55056939)) (.fork (leaf 66527500738601) (leaf 58384719))) (.fork (.fork (leaf 4571561) (leaf 4210983)) (.fork (leaf 1010224360840251973481320841240) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 24740957888517)) (.fork (leaf 4497955) (leaf 53331750363153))) (.fork (.fork (leaf 62125695672361) (leaf 55530236715013)) (.fork (leaf 1084509830362490931464203714614) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4366867)) (leaf 45631544647683)) (.fork (leaf 113811198697607) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 132505178579145) (leaf 4243739)) (.fork (leaf 1223161534459014884902752075886) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 871577492225609516479219892256)) (leaf 91819355463811)) (.fork (leaf 4432411) (leaf 4342021))) (.fork (.fork (leaf 4407791) (leaf 138005152948451)) (.fork (leaf 4407703) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 58384705)) (leaf 66526426882133)) (.fork (leaf 99516339658901) (leaf 55810695))) (.fork (.fork (leaf 128108608430249) (leaf 4325717)) (.fork (leaf 80814775779332) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1267728283084220674327277207680)) (.fork (leaf 53332287348809) (leaf 4309289))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54483429)) (.fork (leaf 52822711) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4588033)) (leaf 53330676293649)) (.fork (leaf 34636696870935) (leaf 12645390409731))) (.fork (.fork (leaf 39034206347267) (leaf 43488321625)) (.fork (leaf 100615985488007) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 841863304062557166928214392852)) (leaf 727958917284696619459446849542)) (.fork (leaf 121509793800269) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 55614063) (leaf 100615582834823)) (.fork (leaf 464718308107) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 87421711769627)) (leaf 30238650343447)) (.fork (leaf 58022805) (leaf 133606166782051))) (.fork (.fork (leaf 4424185) (leaf 1010224360840251973481186525208)) (.fork (leaf 1064700371365736244199323451438) (leaf 55630449)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4309293)) (.fork (leaf 46734143692805) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53330676293661) (leaf 121506840682651)) (.fork (leaf 4587989) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 119311441272983)) (leaf 58384685)) (.fork (leaf 4522423) (leaf 24740957921293))) (.fork (.fork (leaf 42145980485) (leaf 62128917192781)) (.fork (leaf 101715094462601) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 138003542139035)) (leaf 132506789159081)) (.fork (leaf 4358441) (leaf 4571553))) (.fork (.fork (leaf 136901614280873) (leaf 46732801155093)) (.fork (leaf 123705863938193) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292941)) (leaf 111610833232003)) (.fork (leaf 4374789) (leaf 472235418401))) (.fork (.fork (leaf 52228882915343) (leaf 5021748)) (.fork (leaf 55401045) (leaf 57990033)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 46440415236)) (.fork (leaf 99517816021045) (leaf 92919001391241))) (.fork (.fork (leaf 51407077454) (leaf 44025258081)) (.fork (leaf 119307280490633) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 29139004465157)) (leaf 4473241)) (.fork (leaf 4292907) (leaf 54319569))) (.fork (.fork (leaf 56367819) (leaf 1109271653573446052925511303232)) (.fork (leaf 4243763) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 601) (leaf 123710025162911)) (.fork (leaf 4538777) (leaf 4342045))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 757673105447744466510940487698)) (.fork (leaf 1247920940039705215139034103928) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 127005338427527)) (leaf 841863303177095435342177665044)) (.fork (leaf 128106594902153) (leaf 452637237995))) (.fork (.fork (leaf 4391269) (leaf 4235779)) (.fork (leaf 54303183) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 435857973953)) (.fork (leaf 4555177) (leaf 70927023743041))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4456873)) (.fork (leaf 4530727) (leaf 1064700371882249584611597336622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x285c1c2854c953f173402e4a9d8fda285a54dc555142d2a661278a16952f173420482fc952b181450c4a9386722862548c03914312a3e42e8a18951b16e450c4a8b943200a4124491d923a2862544ca190bc20922543c82114312a162c48a18950709f450c4a818d66286253fc3fb143129f60788a1894f71dcc50c4a79897a286253bc1b5143129d61998a1894e7285c1718a1894e31c5c50c4a6f9432118c50b4a6d943208ac50b4a6b9432199450b4a69942e0e9450c4a67943220c450b4a6594320a2c50b4a639432219c50b4a619432088c1244a5f943219641244905920a286252eca19046a285a52dc3b1143129660518a1894af20fc50c4a558b3e2862529c297143129463628a18949f17340ca4a4d8b0e115c251863b040a1d5c08b87050f020e4402d4a23944603d2525c6ad049929260078a4785ee10fa51dc2db12d225944af8a390cae211426088bf145216d451d841493d328b451384610e1e208c04a84c110b22852520c74b13d22902522c9eb14871d2c520c7a7035528fe4118a3d8982216251dc79f06d128e651382db012a195c2f284c10a8621644cd8a3783da28ca51ac7c70a7608f2519c7f7146622d445b878b082a018c1e74a33941a1d0c062868700c61e2c45d84149437283c4408217029617545094a31945a289c5188461104613043878095142a21640f680631436105446e89950471286e2c584611046130404a870f143528c65138a2d0e1e118404a88e111ce28be11c89910a8528b62c58a27836e28ae37081ed0fee28a451588b71176289a515ca2b04a6189c37082ad03da21140318961082928ae06283cf0e86283445a878b12b2256c20a88450ac20ab43134a29917222f4513c875141a1e2c512c6870e85288e1cc82db01b618fc43c84e501521f6405d873894430e644ce8997112a00ac29a8a1f8a86237411c4a1d86d2105250dc543142a266c42c841503da018a50bc7f1142d28662af8a178c7a0dea50aca1511ba239411c8993108928562a18991133208e446f8844942728145048a11871a25143264a0f91020b32506c5cd09bd282e23e87e702e9282623e83c502e9281e23e873302e9281623e817902e9280e23e839d0cf1280623e80970cf127fe23e88270cf127f623e858f0cf127ee26c854c93f30d242a649f78cf2171423e49f58cf21bac23e49f38cf210f423e49f18cf20bc41e149ef8cf21c8c1e149ed8cf21f541e149eb8cf215141e149e98cf208ec1e149e78cf219bc1e149e58cf20ed41e149e38cf216941e149e18cf20a741e149df8cf21b2c1e149dd88fa062c05949db88fa0c3405949d988fa005c05949d788fa227c05949d58cf202dc17e49d3901a15324e8c2850a99273e35c854c939b100c2a649cb81fa15324e4c77b0a99271e265854c938b06ec2a649c38c1615324e0c33b0a9926fe01e854c937b0c9c2a649bb8a9a044c12449b98a9a076412449b78a9a015c12449b585fa15e433c49b3886a02ca4d8c12b016526be28280b2935b01a405949ab8ffa02ca4d4c5650165269e2f780b2934b1c6c05949a3875a02ca4d0c0b310761cba4cfc0b305261cba4cec0b3081a1cba4cdc0b30f0e1cba4ccc0b309b61cba4cbc0b303921cba4cac0b306961cba4c9c0b3008a1cba4c8c0b310de1cba4c7c0b30cfa0bf24c6c0b3078e0bf24c5c0b301720bf24c4c0b30e760bf24c3c5e30a99261616c854c93071c342a6498185fa117c059497f85fa055c059497d85fa1f04059497b85fa14cc059497981860bf24bbc74105f925d624782fc92e7006417e497191420bf24b7c5ed05f925b617282fc92d70bf4081800092d30bf43c1800092cf0bf4269800092cb0bf40e1800092c70bf4306800092c30bf41a1800092bf0bf4020800092bb0bf4434800092b70bf42e0800092b30bf415d800092af1da40ba49558b5a05d24a9c1750bf611f24a8c2f502e9253e0ba87dd08f925360ba824108f9252e0ba83bb08f925260ba884d08f9251e0ba82a308f925160ba86d308f9250e0ba86e3078525060ba8431078524fe0ba8129078524f60ba87a5078524ee1ba8248927301d41244937900e092249ac56b049124ce34a8248926315041e1492f846e0f0a496c3c3082619e2495c3c309ba19e2494c1d10785249e1e1820b0cf124960ba80ff0e5d248e0ba877d0e5d24860ba84cd0e5d247e0ba81bd0e5d24764498248923704d412449198f56092248bc50b049124560fb8248922718c4124491186e60922487c2490fd21532486c5510491242e12484810a992426124817b0a99241e12480ab0a9924161cd82489207119c397490182be1cba47fc7cb0e5d23f6117872e91f719a439748f987521cba47bc09d0e5d23d641a872e91e721ac39748f18e5e01cc05948ef8e5e200c05948ed8ad21cba475c72f01aa02ca474c72f093a02ca473c72f062e02ca472c72f003a02ca471c72f111202ca470c72f05a602ca46fc72f0e0202ca46ec72f08a602ca46dc72f081e000246cc72f0f12000246bc11d049123563cc824891a713dc12448d183ca0922467c61f049123361b08248919700042ac872e919304bc00048c78f520002462c62f0001230e000876105f9230600084b105f922fe00086d505f922f6000879105f922ee00084ed05f922e6000835905f922de000805505f922d600087e505f9) (ReplayFast.packedGroup 6 0x2e72517c2db1046195c2f28a2e980b274c56b871e9807257c5a081649803274c56b80f90fa128f64d0899f133a265c16d8a15147e1e7c11c8a1d0cae28f44224bff80a229ac37a4b6781762d9a5fecb5d0e712fee1ff83049473289c23080db07d228540b2879f12ba258c4b38a1d160623c451c4bf9919e158c3774bf796161caa5fac3bf15561f7a481cad7151223e448184e097e32b5c5448bf097e71a942a980e297e31d1453f84e097df2a843958b0b14692fb656580e297d71e5c33d4be9842e15ea5f3c14f0df21f825f2c14510252f8e56b89d30e3e0c942384a4b85ee1ca25c3c2a7170e072c09f8267003e14ac4f78a4a96a32d443944be186260aca594c9c102862f1a5dfc7c515ae274c4328b29177d2f7e1f48af90a852f7652388a897b7271c4cc899b02862f1c17588a9051e0e9c35e88b3152e14845144b8d876e2e341764bd9862602425ebca9b0f0215ba5eac78116f12f4e54988ae94230fac1c385230df628425e8c7790d76202a5e7c60903e12f3631d80d6979709c4004895097931d2c2364bc793a62b5c263871e96af284c1d084c916ad27ae4f583d915fe06aa5e2cae3115d2f0e232817c9783145434b81de97272e4c3b64bbf90ca1f142214b29965214fa51dc7390cfe11da507c08b071a283c2bd4b738c422aba509c44b0bd20fac1c385230df6284a5d1cae317452d762448b5c96b705ac5ad4a1b943614e24f4c21113d12e1e5c38232970b2e142b34aff95fe10da5d2cba50ebd2cce0d784f507920bcc33886cd06aa11145998b7304da187426084b9049a2c845168a3a97572eac4364bbd80060ffc2fe4bbb849a2ee625c861c976f27f450082a4976b0bdc25a4bb38dda2ec61ff8002975f20cc0d48b78975b28045bc4bab87562d4c3f04ba995ee133a5d3c70507212e9632686fb0c852e8e49e894100092e8608482fe96672ccc4f44b9f85ee166a5cec64310561d7c3894b97940a2d5c2648b9707192e6e32f86aa966b09b42f24b7d8bb22df259ec9e9167a28ac59a866c973308b441b4b978a460e841f585e8972b18243164b9387421322598cb310fb1285e50b8764966b28a459a82ec94532a845144b918626098a5c7c26d0216013c28d4b8d8216013c3db4b8b907a21c25c4cae5034d2e1e452825d170b04b457fcaff044e286e0168a1b04dd2e0e1fe866c96f3023c3828b790ead2e062ec864e96e32dc428d4b7f8a2a0f82521ca430e3a00ba5bec21d00b52dee3e486b496f314543d983e1022e17645ba821d0496016a5bbc4650b8d2dd64288a190b552dce411846107d21edc5b8c04f0e72042c33f8477076d2dbe1db810b009d2db6189813096672ccc1084b6b942e274c0df4b6981961f3a5b3c7d916cb18fc05484e510f12d8e346846c95ff03ec57f4b6193ea0c3a5afcaf307a92d762a48b5b908e07542e7837f13d12d6643a878a96af27b43b64b55822e016c3d983910eae1c125a9c46502ed2d4617b8776969f0ffc07b4b23930a2c8a4c7caa102e126364c4898d131e2abc36b8621021203825a6c20916971ce40c0867f0e4d2d065a088b50f160f3c51883e90c7e21e427280a90fb202ec39c4b4992a60d6a5a3c7471216095a51cca271472179442289990a852d1623d896f04892d0e4668ac7059223d60a088f5040d2d065068743018a28c41f4863f10f2139405487d901761ce259fca2d10892cf6411846107d22cee31f873910f202ec27287d901512ce64ac8414966f130432b8238966b0844599c87909ca02a43ec8b3181761ce2585cb0b11652cbe571824b0f022a6c08a4b2d94a6235452f8473149d2c7e17f8b1f02d12cae048831305f12ca618081090f1928a655e872a943b22fc50e8a28964f2a2412a869306a1285616d85b5066a130441186570bca285258dcad7138603e458d4b258a421caa591c5a702d12c864af896514652c7e3e48184963b0bdc4594b1b82861c7a58cc1910e9220cc30b8442962f0c4c1c04b158f920c02589c465090d2c4635181a8961f185c3c688330f921d241808191155214fa586c59b16170bdc0074b09860a0ffc0054b0791660bdc4544a3b92d2259442288bf11ca28a420a8a3b06d228543cf85e5160a16d251fc8dd11be150c42285e5147d2c1641184c09607036c16d8a270cae11842f284c107d2150c0b288e512ba21145198a2d90b207b24f4c4ad13d21d6c0ac8a2c93d327a40b281ed160325744b18a3295ff27b43b64afb95f6193257ec3eb0a460e3257dc8810ba9283e507814a95f31c3c5164a27812a289a515c77514552bde041881095eb15cc1354af381b21d62578c4a903452bbe191802695db22442ef4aeb85ae1c2a574c45d02a52b9e3df852e95cb08843294ae3872e024a570c27b0d612b7e1fc80ee95bb21542d84adb85521b6a56cc429023d2b5e3cd84f895ab07a43114ad386ca017a568c0bf0e7d2b3e2458188959b0c240094acb913a17aa564c2e10e292b1e3e3853a958b08a43314a17942e0de42a64ac3942e01fc2a649d393a6285a560c4a5142d2afe0cf8a16957b0c8450b4abb8046285a55cc88d142d2ade2ed8a16956b1c2450b4ab388b6285a558c151142d2abe1288a169433285c3408a18955b285c05e8a189557285c0c38a189553285c1838a18954f285c0088a18954b285c44d8a189547285c16f8a189543)) (q (ReplayFast.packedGroup 6 0x1612689c57f08b134462bf85769a1f15fc41c4d0d89e20a644944d0b89e200545384d0989e2143c4764c2789e21e146134d0789e21d345274d058cda0e641fe4d038cda208c5154c21908a168419a8124982321142d08c211821340635187ef155d26f635184b3137933fe3518231134533f63518599152d2d263008b4899f702d44a84cf98906254267bc3b3125133d60ed890c99e7107c4864cf1820a309a677c40b184d33b635f8c2699d713546134ce989d6309a673c7ad11d9339609c88ec99c710ec4764ce18d1e293a66fc497149d33760298a4e99b7156c5574cd986c62aba66bc763137933563e689a299a701844604cd18e2620aa667c1930f9d3336382808e9997036c16d4cc9873203d24f4c87913d128962168a24983f1e7c512c3691449302e60f8c0a97a32b2c5e8498d95c626325f9cacb17e52e0e57a8b8297f32b1c5fc48f5958e23d2663cad314fe069423784fa97af2b2c5eb4bd395c62f4a662cae30009330e57b81be99832bb41614cbf95be1a7265ecacb103932ee563847499732b1c3eb4cb7958e151a65acac70e4932ce577856c99632bbc1324caf959a0cda656cacd10b532ae573850899532b9c0fa4ca795a603b2652c8f10dc9328e56386ee99432b4c3b84c9f95a606ca64ecad30975326e56586a499332bd42244c9795c6108264acac30321324e57a867499232b8c36b4c8f95c60452646cae30549322e57686f099132b2c1bb4c87959601ea642caed0885320e576887695cb2b943a84c8195ca066263fcadd068931f656e886c98f72b740e34c7995ba010a63bcacb0add230646083cc98eb2bd443e4c7395a60482638caef08a931be57a854a98db2bd40574c6b959a2262634caed111d319e56580e298cb2b2c1394c6395da0682630caed094d317e57a82c698bb2bd42e84c5b95ba01da62ccadd1011315e56e81fe95e72bcc2494c5595ee0cf2629caf70efd314657685dc989f2bb40124c4d958e081a625cadd0c6d24ae495872098932b1c3da4c47958e1102622cac70a2d310e563814098832b7c3e14c3f95be196a61ecadd0c1d30ee579803a97c32b1c0b44a3d951228f2594c8f1084e2ae41be8143098e2ca43728be105d528fe4e98a3e987327645758654980327346004c27923a309a5e3cab9178d2dae57b8b6a94532b445144bb795c62eda5bacae316e92fd657a8bf495172b2c6124a9f93122a7a527ca5f149d2d265458b4897ff2bd45ff4c159596305261bcae30e6229bc23f4b4795e62d1a5a1c91b16852c6e4e98b1a986b2ae45944c1398260d3a619cae3123e248c1778a5b08fd30c64e98ab9147d30be57982b09813045c3d98756971f0ffc28e4a3d95ae013410684e094432b4c3574b2193a2169c4c28a3492d72b4c1fb4b6796ce187439c81af097213d44b58b21144219fc0f680f508ee28f41db8b8f02c92c965508ad103d62c92510c739144219fc604869a985b22a4615c2f70ca1230e21287570c2218ea516c0c701a2038a59cc5f916b32a5c18986bc91772b7c06e4c118ac2094c1e78c11117622dc5ac4c11967230425f2c6710d9a0d545f24b5d96ba1ce2506c2e7075d2d9e39c8b67146d28c62e4896980fa2e1e2518bfd88ae161c601cc0306be2ff2520c11b141629046078b86980700cc30e833118052d065a0861d097225a41264bb99772256c5184b419772256c5a04bb992ce0592601cc0304992c86590824c92cb25945dc8a0c92cb2594126496392c62564518cc1107d228c2506c96312b22d024b1c96302c928965128a0c945f30a451784c0985330a451688c3116e2912614c8bf18262112522c875146525ae4b5824c980725ac6014c139826291405987af05f92916522872f0e0602ca522c0010f7a0bf2609cc13148a000429482fc948b1cbc16a80b2982702cc09d82fc965b191c40b874d1659287e57a8242943b2c840f6896912ca16d442c879f143a21124afc95f182228c44b583e902c92e0e5478261089128fe56b853e96071a642908bf795a22a845638bf70e4928562ab82f2981f25344a48c0e95f32bdc31a4a27944e08e259ecacb0405307e4958a5f14d6307a599c95f049a12e430e8acb12ba05945998b3d0f3a0bb251cc0db05b60e6407a8a3915f20b6c1cc80f5142a1e7c4ae896312ce2c0c4b1895d146607b44b388df108a216416d8a3f0732131c5c14b0394662874422823903da21642c88b8295f305941f4846115f2208c2a18a2b11ba19b42c88238946f036c16d839901ea268451b895d02ca26844cf899d132e0fa45818af9143d28de51e8a3693d725ac12689eb01d625244a6864f1826303c5224c13982617625adc0bb16b5309e47781c4984b18e4554880a9847249448f893508e610ca610c85909fd307e3908a6902fe293c226825e983b205c30d890c983713a420d4c198d8621c260bc63b0ead30561f88a690b0128be47088e7145e036c31f887909ca02a43ec80bb0e71290628383d905ce02840e5813f04ce007c295876f0d5a193c12685d91482304e1f0846d0a2a16741a64c11818a0f3c3a1878b116a2832607cb9714122bea4f5c96b13d6093417380eb0c9e17641f08515069a0ebc50582a6981b12e40f14c0b92562b4452f887b021a205c3a685f5149e29bc3904c0988ee2dbe5b7851a980f2b74436897109ad2e761c6864d0df6) (ReplayFast.packedGroup 6 0x31144848c4696bf24d45af4b4987462a4c5a44e2594a2235c6744e239b22244451d8b8c9c432cd446e8de8928b283c5f4894515f5387e46b882d19d1387624d82d11c372bec57e4e19926a2bca70bcb910651385646888f49c271fec6274a25984222e445e88bf144938460068dd29c1f294c7054b6395fe2d8a706c91507162bca705c47319b9382649588ad1969381e65e8d530d91381610a8d76920b2a0c4824cfd9336266467e4db393be2d8a5a8ca55193526d6088858314c229ac4824bb9932a264c54b4daf9a0a36bc515496393ce2bfa4afc95f12c62ee467e4b3996ca27a44af896317722af436f8b0317de28d44da8b3898db31b45a88c2e9c07332c7018961160a34146b687f91b65380e6b88bdf1a0626443fc8a269c0307ac3ce8d05182137fe5d38c170b3a2e2c1a68b6716fe2df2654c8cd114623d2662cbc5198a0ef46544dfd948e368a6fdcb35144d37e6246824b14022dd25aacd7117be26445134c03980600342398b54949b29346014df7937e148455e879d1af637d65d98b3c9b7b35cc6de4df394fa362a6f8cc1717fa03945d34def8d7607046048ba69bdb29fc6334deb94fa362a6f4cd73166d379e666800d181137866b98de09bcb2afc5a24de397be35c446e8a269bc328ac6ec8d029bbf270c55f8b24981b332444a8d6b11ba30326eec8b9117a376e43a8a409bb3237459a4a31983228c460b8ccd16cd375e3b58a609bab2a545304dd391aa296c66e4a11889628426e8c9271b9f35945b44dcd9996372e5988b6492c325746148961117222f45204d9d967a367450e4ae58d4e2b926dfc94d129233445028a091749372648f892118c6180c6304dbd9a0628ac4c88b3491d723ac4748dbd1b92238c4c88a27133223ac6b88dbd1b7d37264b08bde943b2a6463b4dc591c6289c6e288eb11d235ac59b8a1d12c22e0459a84f516e1371e6e288e91ad6340c6828b35143a370e5b78b811b8525864b38dbe9b6b36d459a4c11982225842d085b5024925864ad89611465371650a869b17ca2dbc4f5c9eb1b8713d451d4dc187ce109c65a8a49167936fe59f8b009b7b2c1447488e3199636cc6b64dbb956e35ea6cec81f1b3936e655b89bf042a08246dbcd7b160e30126dacd731b67264459b4db19b6223ac47488e31ae62cd44cd89991322291459b8b3e9b6323ac4718b05144e36be4ca8993167e29125d5cadd15422eaa58cc8ef15862c62587cad713a62c3a5f7c9c915a22fba5dfc9cf15da2efa5edcad1156e2f6a60fc04b082a1e2c4228335183d289602584150f16168401a8a24942f254c084881b142d36b648380a702da21226d5c907101e1f6c4244c9591de121412d8c949b53241c2bf83b91091298e53184f1067e16fa6d3c9530d460fb450b492b91de1a8c3a48c9494c329840b9892a9b4b241c11f88489b4723bc0648c949b4323bc1eb8c94984b06e45658625084e30925c1ca871705308e32088d518452c7e4e48ad1157e26145508ac70b6610743a98b1f04892f9e5508ad108562f9a6cfc98b159209e26cec98b159203a24eacadb13aa19226cdcaf10d8124164828ad106ad36664828ad110f52c9e48c8ad7164d232e4658ac50725365e56d84b69b2b2b6c19648d99592236439b4d9395122b5c30a4d9195122b5c0264d8f95122b5c1a84d8d920a2b4443d4d8b920a2b442734d8995122b5c0e94d8795122b5c2704d85959e12ba6c1cad713a611c26c0cad713a61f426bfcad5039d2d865788b609afb2bac4ec85309af72a84568872a931f2b444c74b4595a22a845a24d7995a22a841224d7795a22a8423d4b2393a22b1c5914d7594ba121408c8a9e9483012c20a878b0b6a307a5adc73916b6060250ac739148228524f4c2ed13d202a42724b3582ca2cd42a14bdf97be05925f2cbe502c935ce0b2826d05b535c60b283e908c135be11c866d0a6a0ff2515c2390cda195c5154c0d847214d407a4b85865600bc346871c941b0cac1538b8514192d8e5b1832a96d32da41954969854e10944b4883d008d2f3615383d914192e2e5c582a6946328c414a82a6970f2e1c102811697fb077c5e68bfc96bb093433d8c0d16b92e061268b8101d535b62a180db0bc935ae01585429ad30e3404585230d412e965d2838c97d32fa40454d678c2210925d3c05b174e300a5e7c76d179e06aa50dc76d0d56286c2644b95972a1db26b2c7a703552bfe57f81aa9ac700bc1ec85f09ac300bc3a5871c925318ac4218928921b18ac277890c949f18ac1ed8a4e9abf18ac44b4d5d8c561b3a538c4e9061629c26adc4e9019a293a6acc4e910c5355e27485c29aab13a40424d5389d208626a8c4e903b92dce0848b729a9f04242ca4d4d821222c26a5c1090a592a5e1ff8667152d35261ff85109a8f0ffc18c4d4587fe0ad26a1c2f701362a5a6a0c2f7040123b605386e911d934fe053825f149d34f605381cc9a77029c0104951901e1cd44a84d39901e02944944d37901e1e4c4864d35901e0c6a699c80f0b4534c6407829e955f12140f38aae9347121423589a29a5f12140ae8a969a5b12144204d2b890a1a7a694c48510c1329618982b31949349e189866b13452306189868511813496189818e9a470c4c0aa4d218626104268fc313071d34762bf86c71251346e2bf81fd11d934662bf88189a2f15fc16e4d158afe))) (q (q (ReplayFast.packedGroup 6 0x39745f08ab7156622b40078b5d16b627cc58e8745034a263c730849f1c753c664f68f10970b0df427e89c3083a26145f088ad1622305c6668bbb16622d944c88ccb14a623546e98cdd170e1a2c1818df91c4a01944f189e715fe2e1278bc8ad1622280464b4f1594a623542b18cdd0d1633a2789c42b1c66075c30c8a5311aa124466e8edd15b2228c5ad8e2d188e2acc57383f51af62ff46f88b53088e0eac63d495383ae18644c38c17199a25945a08ddd148a294c46a8a33177628bc5418dd319ba2fcc5c38ae70fea2a745cb8e8f13861a6427e841d17c238240078099173e2d744888e9a972f244c6544a119422254c5cb4f118bd22e4a556caad12553a7e14181b91b89395654c8e5498ff25dc63f4ef987a20dac6fd4b9d8d1218a46844947928e252c5ce8cce979f2e3c65f4ccf999e249c5e78b951df128865a58b4d1a3e2f645104b518d222d42713c0991c4d2a8e63387eb19792da65418d8d1aca24c45b44c2b9152291c6158c8915463a7a787c927141d3c366df8eea9867296c6194f0b94023232784cae7182e0d3416784991ace30244298a9b190d3c1e4c386831c993c162138c3517ba2a2a726ca991c9a368a781ce9d1d7637126d8c59d069a2dfc6d88b8b133e26845228ddd1e022e0427a4ddd9bba22fc59f4db19b622dbc51d8b8109e93c065828f0111c6237451d8b8b16de267459a4ee193863b82780cf01171623a451d8b6f1b693c064cb8b711bd13bfe4c282a1194a17e465c4efd932a264c6ee8a329df714846bb4ef993be2da277bcedb18113bd655b89c1133626640a18ddd180a28cc0058521176235da779c6f7189a318c69e808098670bbc6198ef19a7e01626dacdb516093bbe6668c17183236fc7754ca5835a12fc6524eed891a2de2725c4bf0d6e392c5f14eeb93da3b52774ce8d17162cec51b4e398eba22a471c8c049dcf24f44a18d0a9cbb261420e85b31cba2f824d7ca7905d232f26bbcab71aed33062008cc1190a26bc40288c09dcb298c6854e9790fe3a5a6cfc985083a13f43538cb9161a31ea5cbc44b172d29c649e894314e135de6bb8dba9ca735ec6bbc27f1aed2fbe51a8bef1ca622b2510c96b144202346cf4ee3970e37e61a08df89dc307ac55b8b029c8f12fc5f08e4719053b7e2908aa1130a270c20e84fd17c222b40078b1d163e2c944c78aa513e63b7a497cd8d125e343276fc49f140a282476a8afb19a22bf46b48ba50bd2213c5cd80d31b113b7653c846f19793b6e4c38a9d0fea24aa76cc74508de381e53f8e071b0d3b5e63c86a712d13b564f38bcf199d3b4e5648cbc9d9f08947678cb49da32614150853714693b3e5fd8ab9001630125f4cafd00362fa2766c41d1469393e727800a9d971e041258c069d9312844bb8c789b9b2eec75989611b9a3412759ceb31a053b1e1758be29d8b2a2c4bb8c7a9d8725b46444ec191ba2eec7544e9f8b5e3a7a751ca5b1d453afe4e08ab9041216bc6028ebd97ba2cf275dca9913822ae44e98aa10a423aac5d88eb993fa280c66c4e6993f239a258cc98710521a0c3c78b189d6f039410788c09b97372c6654eb5960a3ace6e58d709d633a9c4df8eaf8f3a3ab62908a289d571e745144da196ce2d044b285ff176233fc4148a99130e1a0c6d04ea996762f7a753cb3113d127ce4fb89f31379307e43a8c1e9d4b2a6c0e08c769d470bbc6834ea193f20b146174e9f8596288274ec95d0f3a2f6a74dc11119ba363456c8aef18f93a6642b89bf14520be45ec8abd0582280c5104bb38f3a26fc213852117662a2a5d1ca5b1745283e6b085071aca277c5c24bd39426091c2f48bc517a62a3c5028a0e9d2f09d44604e95829a2bea5d1c2ef149e337c2a78ba3178a2a5468e4b379ade25846de4ccb944e332c6b88b3712c13a4e31289c3157a2c0a6eecddd167d3a460dc8625184a292465a4a239776288a745cb4112ca2eec5178e8f1d162c1446f8b3118422d94519895d1ae13a2e5dd8a2f1d1e264459b8ccb1d162d92747cddd18213a3659d88ea9d172eec5984dd3801a374a58ccaed0d762a6458c4e898a7a2f02743c7d309323162742c6a91d0724e45304e81850e33a2584c9cd0aea30d45848cb89cff2bbc6174e7d957230d45ee8bd69bab24e46ea4e7b96ee2f5a605c583181539e66048ccc9cef2a0c48a838b1b1939465588e509ceb2a0c6c54e73922a02246c64e71950a192c6c64e6f80da319a736ca5708e633be5278cee9cd70bac6024e69821e127c6174e6792560a42732cdab1a6d398e1f18c5099db34cc6764e6194fe361a72fc66114b2309a72dce5b18ed39765858d7a9cb72ddc1f74e2b93ae2e2c7154e5983361bfc5e54bb3976628a272bc91114fa28f272ac683130e2c62729caa9125539461048c049c9f2fec65a4e4d948e2872725cca505d5392664a83ee9c8f2c4c20c4e3791ae38da722cb091b01390e5258a1e961f2c3c6424e4188a20c5470d4e3f80de04cc15b89449c7b041c699857118d231442ae8593179538ee48c8a1a9c732f8c6354e3794b219846744e35880a2f12716c61903ae38b2616ca511c3d2c1e4e082b7033a360c5838e04993b30b464e4e3394a638c646a8e0a9c5f058c60a4e2d988a23ec60a4e2b95d212346748a59170d38a6574848d19d229646044e2781f23712549c19b1c3524265348cdc988b) (ReplayFast.packedGroup 6 0x2ae42c889c11d763a9c4898da110a625b44b48d3d15da32b47834d3d9226302c2c882131462235445c88b716622d945ef8f1910e634f47518081170e283c76d8b9d059e0f2c2f98c6915ee30c26d0c9131b96164455c8ad70426261c54c8acb11aa368457686831b46291c6568c889b43244c4e08dcb1d1a36844898591157211cc1098a991462235452f88b9116e172c30988731a7a34c47518d0701022e1c5368a691db6363409e85f31b52160c6448c31183a283c5738af70ff62e746284da19e322f7c5988b649e372d7478d8da11d6237cc5ef8b3116c934566058d1c9a1f26fc6bd4df394fa245c45a83d11e32172c3098d111a6234cc6f98d87034a361278dcf1b122e2a2423982131d1a28c446a8a5f117222dc45a8c4d0b96184c43980491a1e344468a8d171a6234cc69a8d071aae29a46d58d87147a364469b8ea9127624d449c87fb02c2346c5e581a512063c3c6c28d9b07ba3bcc6f98c3f059e31c46ca8c4a995b07045c38ea310e6130c78c8cad1899302e23988d51272302a68cc9651682381c6ee8a451776372c4c38a9916ce3a345c58acb11aa28cc5ab8add024634645558a73157a2ae47538b5d122635646e58acb159a20a47324d599c922e1c0068a5b1e3e337c0868d8d15de3564341878f0d76368c5238b9f165d356674688b9116e39941e88d1a9a3325945a08e071bba28cc0918add148a2eec6e58acb16ce2d5c64a8d2d16ba3c6c7324b2f9d922a2a724c98715321fd47248b2e9ccb245c5448e8d11aa297c45b8e65151228c446a8a5f117222dc45a85cb0c2621cc0248d3d1a1e345468b8d191a663c7c6ac80811b52307449d8935092a1fec12c81611a0e29a46c38d91147a346c4a8890311fe23f44a0893f1e1e318c6cd83dd1956365c39e8c3e9b2f365c5c44e65989a328c45184951c9a3aa46c38a691cca3382754c8ff1d513936083829b1b522432696cdcb0246325456e8e8d171616446968e4d11aa296c527854f1e3e16ec439810d19be372c2c8812315ba2a647468a31159622e445b8ebb1d7e3a9c5ad891314ee3634790818d0f72283c54a827719893c8647a8d1a9c9b261c7264f1f91aa003452d8d069e3b01246ab8c569e370f445ef8b3116c932564148c9497cf2f9c5214c958d763c1a726cb87149a3932696c5911572261c239800d1bfe2e1c52681231c99381e5dd8eb49d6722dc5dd8eb31e263a3c5dd8e0716622d926aac8d514be22dc12c8ca90c2636ac69b4df188e6293a5fecc1518ae319c0f08a7911b1381e5dd8e3b12ca2d047898ddd14663a345188b671716294c46a8a1317be332c753849115862a8429089bf1c0e2a845618b8b14a6235443980491a0e354c239800d1dba37fc5c38b5b08562a745598d7b17623ae2703ce07122e246c5ae8ab717fa2adc4df8aa115862e2c239800d1bfe2e1c77d8a9d17623ae25feca4f0a4e3b745ad820917fa2adc4df8aa1158610ac77d8db91762269475c4bfd9bfe084c6228ac507ea23ec5fe8c150d222e1c54e8eb91a8a1ffc29e8b9b1dd52a9e5d88eb89c0f26fc290849114a62eec46a8a5f1e3238546518ca91bfe125456288ff11f633845278e070a4e2d7476e8cbd1df62d6c53382f9041234dc5b6890703e537065008c969c773aa4788c9131506294c46a84911e2212444898a8314a622d42e58613009234446988d531c76362a788cca3172e23ec5278527197938ee76e8d849b4f04cc6d34f1397763ad2730c2591a0d28be07c8ef4981f186446b8ce90e32313278cc8d1042623d25abca0916ad254e55a8952946b261c00585f317f624ac2818a3496af2d5c78c8c0f14162e2c60b8ccd168225945dd8a2f16622d946b88b051bba29145198e611322332c7898e8f130a06e471d8c0f14162e2c60b8ccd17762cc44e181b90c4a26141be8cb5030a2c5461a8b5d1d222d944c88ccb16ae24447888dc11536374c5c34dc195ce22b40dc8625130a295c48e88d514be2d5c1238dc1154a2a9c5558ac11be2235412c8cdc9be333cc48389bd0b6e00dc4fd8f17128a2e1c5478661001a2f1271dce9313d139866078a0b1716305c6668bbb166225945a08b651ae22c146ee8a4511aa28bc5ab884f0c322f7c730890f138627044df8e8f16ba3a9c1e88a7d170939866078a0b1716305c6668bbb16622d946b88ec1144e3c6454c8ac317be25945a08b051bba28cc5178e61130e2a646078a0b1716305c6668965168237745198a4516ae38ec4c38a9911aa297c45a8b57022218645658c0f14162e2c4898b971ba623d466e8b8715c2125410980df14da29a43fa8cf31bfe29345fe8df11b16241c6d281230496083c5678d5518f636141d58ad31a5234b464a81f3147235fa71dce8f0c4a1a641418e090fea374c5c34e619d4e2a8455e852116662ec475c4f1394ae23546078a0b1716305c6668dd319ba382c3458dff149a33a40918acd06d63c145ae4b85994623fc6c34f1193da3c42508c01b1c3539363fa8e4c92a716bc59e4f199412303c5058b8b182e33345a0896514622eec5178b3116ca35c45828d031bba29145198f1912a626446658a111c663c546ff8b851d1d254e6078a0b1716305c666896516822eec5988b651ae22c146ee8a33148a28bc7608bdf144e2b0c4c38a11109e38cc6ff89531d4e2a844df852108563c4c7478699083a)) (q (ReplayFast.packedGroup 6 0x2e1a5e5cb5d14fe2f2c60b8ccd16ba29fc20e8ec11e262eec4e189651682377451984fd1b96260c34c8be1001e2e7c58e88ad162217e46928d2116da294c7468a3103ae2b344d389a5073e3a6c75385211ca6263c6bf849f029e1ffc5218b611d6e2b246328ae701a22edc5c34bcb9db62f2c5c38ea70a42394c4c78bef1afe127c0a786830ffe290c5b0812701a23adc5648c649d3729fc52981d7122237b45738e9a999f294c60b8ccd12ca2d047608f131bba28cc5dd8dcb11aa18647088b8719ba333c71d88a31db63a9c2ff89bf1df62d7428089171899333e52988d519ba3b045dd8dcb153a2b0c4b28b411e2637745198619159a38ec4518ea7189a2a844df891716ba249e55b8aa71df53ace7598db1182e33344b28b411c0e34ce6ee8a449cb32b4453e8e2299d7238c6138ceb082e39646c84e63984e398a759ceb311c634cc5058b8a9a673acc60b8ccd1d8127d652b891d11aa297c45b84731cda356c3fd8da519e936de4e181eb0a422adc6db4eb39d66333460b8c1913ea36fc77549f59d66333460b8a0b1715383649a86411c19299668a8cde934336fc775499f8b3a0d345bf8efd1b8a2e2c4cf89a1121b37745194df194a623546f84f1b94a623541c485271e36293a759cb571d6625945a08e071bba28cc4868a650c4a26145dd8e8d14622d9c46a8dcb15862a644e186991d26382451a8cb51d4e2ba42818683055e1fd41e985f9001e2fec5b68d21148e2e7c4a98b5b14ee30f45ae8d7f122227dc6f989f504aa34cc5d249f597be2cc45b249f793ee27d40354c3d9a4a348c58b8b6d17162e1c55c8c3118ee2cf4573897510a625dc61c8cbf13ce3ae45d189b71bfe0dbc61e806716c137464fb89f506dd29965dd82831b9524366e68a531d6626144b28b411c0e37745198bbb1d1a2d9c52f88b9116e22d45ab89c3121a299434c89c31b9626147468a311dc23a9c6e8892716622d945ef8ccf13c227946e74ccf930a28c45098ccf128e27ec1b38ed71506294c46a8473149e341c293810d17e639dc400892b1e1d3b5e6ff84fd1dae3b347048915115a28646d38b9a9ba326147708ea70d32270c6e58ac31d1a2e2c5188dd1122a24fc4f980c717be2cc45b249f393e626147708ea715061a644e18a53145a2e1c54e8edb0fea38242f984fd1ca237fc5ad8b2d1db927ce5ef8b3116c924fe49f8eb105421a0c65c88ad155a27ca49fca13125637ca532cb5d151229fc532893f12863b9c5388815021a1b746738cc716b636146c58ea703d62acc5814a6594fe243475989651682381c6ee8a3317761a644e18dcb1586294c4c28b671d1a2e2c51888d514262d5c5e58ea703d614847098b03196a2aa4456800f1c123b6c58e868306ce2e1c4c78df31daa049c0688cd114ca393448c8b9b093e37fc7518d5c9c9b26144e186991c2622e445b8e4d19c6364267cc6991386261455081eb0a4207cc21c8b6d137a17e43d18be09b1729fc4888d8a9abb191c6f64bcb92223742516ca53145a3c7c323492b930a0a843418cb9115a06144958b15155228fc4328b9b1da937466e58a531d1a23545988b6517be3b5c6ff84731a2a337a486ceb312ca2d047038ddd14662eec34c89c31b962b0c4c28e8d14622d5c5668099073e2d7453f890d13c227947588e131d4e244476c8dd11512294c5988bcb16ca35745ef490d9d662eec6e5809916ba0e7c5668e071d1a25945a08ddd146624b44868a3116ae3acc53f8cf91d4e393448c8dad0a4207ac53f89c3130a28c45098a051daa33445cd8a650b4e355c592898f1566127c5ad8dff034a0e0c4008e3d1b2524365ef8b3116c9384e4fa89f7154214844f9843906dd3b6654488d514be22dc76c4dad8a4207ac4e18985142635845ca8b9b0b4e355c6d68a429c9b28c46f98ba51a672a2446a8a5f116e28f42ae82d11a6639342b884951c2536b610d898e99f329fc5448a531462235452f88b712222cc45b28bdf1aba37cc5e58ed99276126c76c4bcb91aa297c45b8bcb19f633e466f8dad04b224325d2ca8911aa297c45b8a051daa33445d28a6512763b667268d909abb244453f8a8914a6395c1f28ed91ab92996168849b174931ce5328c7299c734cc6714dfd953232b43418dfc9aaf2c740078d358d322f826f9c9e714853ac64f28a42983b260c04c8ee0973b1a6465b4e5382922acc7294ed789fa2a0c4c18a531716107476688ad001e3b6c5cf8b871e3e04343238d8d17e62bbc57386fd1dad3b9659d8bde9abb294c52f88b90536105c6ae8ee7125e3b92727c9cd0d32393c7284eb39d662e746668c1711c6282c5c54b9d9d823aca73dce7b07dd32b609186bb151534f64ba897303e538e655b8d77163a38e2536ca5711ae33bc62688731a0e1a2c6134cef94ae235c0c688a319dd3ace7598ccd182e30645368dbf1dd529b67598ccd182e282c5c54da191aa296c6ad8ce110be36842194d1d9226235452f88b70b96184c4398da91a3a341c5368da11a6d34761818d1c9b4324e469c4f1b8606347268ccbeb0a02245c689c8d5116a328c62680df1146232c6898cde97ab33346048b7f17aa2df25f8c4911512245c47a8ca3092a23fc7268bf09d6725945a08e071bba291445b8e8f1d66381c4b28b411bba29145dd8e8d14662d9c5ab8d191bfe3c6c1098dcb1d1a2e2c56588d515ae) (q (ReplayFast.packedGroup 6 0x22dc4ce842b1dea35dc4d486b705f22c7446088a90d4e360c4b48af71be620b44428e62988f2e9c2398df11cda341c2798527105a0af44398707188e232c5fe831112d206b47258df2923b109c5dd8b3114ae24741be8ee9182e3a3451888d514be22dc45a88f1133a29b4566862906d62d7455c8e9d186a050c59489e911520bac5758a471e3e027c43987070bce369461a88a9148e0bac213837d1d1a28c40918cad1d2e35946b04da5974e084c2398c0b1886356c69f88cb1b4a33d449a8161129607844b48ca5141d252e6208cf71296366a6e2ce9d16b9267e7598bbb1322332c5988b6496772cec6b84bcf94a6337278fc8d51e3e341c5c38473153629346444e11884e03cc37981230d7632b407286ed16ee2e6420c8c7b055e320a5b3ca1310ca2e6c7754ea1969e3a82653c9ff1406329a703cd711996158c6814eb39d6636c460b8ccd12ca2d045228e071bb92f2e46a8bca9d6716741a68b7f170213d445b8eb316ce3ba47808bbb1c222f3c7478a0b130a22dc780899f0c4a333446a82470b3a0d345bf8b8b1246247c6e28e9f1532270c34c8cb51c12003c28182af0fea291c5cf8c09001a296c61b8e0b15ce3b145be4bcf9c222d9c7748bbb199a22dc2ce834d16fe2e0427a8f01133e235475980b10c322d5c5e78a370f3a2af4474899713b227745038521137e28a417c8b53163a2ec458b882f11521bb46678eb30b3a0d345bf8b8109ea2d9c7748bbb1c222d5c5e78a37116e3c044cf88e90f3a276c4eb8abd1ba639ea667cb7d042611cc7058dd314ba295c6048df718ee333c08081c110a625cc4bb8ae71e32359c62b891703c22fac5e08a3f197e0b1462948e9957a1e74550859d069a2dfc5c58dc515862a6429089bf154e28a251bc8b71e02267c46a81110c3216741a68b7f146e333446a88b50cee0f0430c834d16fe24844748925129a253c4758dc514762a644c38b8d1226374c60487f51b462ed476d8b7d0426308c6058c431a723434445809f1196366c62081e11ace04dc5db4a379716265c4eb89db146e28ec5c689131ba639246668c0915ba048c125878117aa39ec3b383ef14e62e645bb8d8d15162bbc63f4e4996fa382c78c8a57199d3b6e76d813d024639245558bd6979f13d47808bcf14162af445b899f0f3a2a842ce834d16fe2e2c6e28ac3153214844df8aa71af52f3e5668ccd116e13d4780899f1832235430c859d069a2dfc5e78acd09ea235430c8b7f11d6371451d8829171a244c62687b91be52f3e5c5899713ae27644ed89dd146e28ec5c689131ba629b46518c4d199e2b141fa8ae104262f045be8bd501ca2f3c3b34e1196ce16741a68b7f170213d47748bbb1d662d5c7088b0d16ae3acc2ce834d16fe2e045b38ee91776384445b84f51e02267c60c8ae51dee07ac4e48acd130a075c4a4894d1b8a371c7138afb1586269c1cf8a531c662fac5be8a7f0d32148420e8b1f1c2639745f08aab156617e4007818516da34846928b1d1a9e35fc4c78cf90ffe127c0a789b916c231545218a171d6e3b545648cd118ca01b46b44ef794162e2a586c8b71e02267c2ce834d161a26146668b7f1b8a371c7198b7d138613f47668dd31dee22b2586ca0b17152b9656688b709ea3c044cf8ee903ae16741a68b7f15ca2b344c284f511aa23ac6e38e27147638cc5f58b8d16fa270c34c84fd083a2f845868e9a95cb2e2c4cb89d713b2276c51b8a3b16de2e346f08a8314a638cc6e98cbd1546319c5be8ac91ace2b9c5728e1716f1384645b84f51e02267c7748c1911aa075c30c859d069a2dfc7478e1109ea3c0445b8e8f133e3ba446a81d70c3216741a68b7f159a249c4cb8a3716ca28ec5b78de114a638cc78a8b7d19ba333c6548b971dba243c48b8b8d16963aa45f54927959a22dc27a8f01133e3ba430c859d069a2dfc5c588e911d637146e38a3b158626945298e3316fa344c4878913122e2e345f58aa1124d38467088b8b132e28dc5b28a3b16de37845298e331e2a2df466e8ccf195212445cb8edd122e2e345a58beb085636e2708cccd09ea18645bf88e911d637146e38a3b14a638cc7088b7d18123b6c2ff8291146a2e3421589bf0a4236ec68c4a3594a6235466e83030496044430c89131506344c6c687a115de283c3c78341180d3aa629082091c7128464a28a811b2228f45084ccf944e2dc459a4e7b95ba33346048e7b17a92d9e4968c17199a3b045dd8e8d146225945a08f131bba28cc6e58b6711aa3acc4278b57199e373454c8ea91306189414189c30d323a4c51a8cb51c123a9c2fc800f17f62ba42818683055e1fd41e98a47173e254c5ad8ed915322b0c61e4ed996ba37cc76c82551dc93b664888a77117222dc72b8d871db206944768cfa9a1334242614d2d8606283a754cc17199a3b045dd8dcb199e373454c8ac312ca2d047898ddd146622dc7598b571d1e3aa46e58e8d182e33345b388b9116e186455c8ebb1d4e244c6968dff1e32302c4948ce49d532d747548ea715422af44df8521154e3aaa754c8d5122e213c30c8ea907a22f7c5988b649797084c6264ea994fa328c7548d86999f305c6668ec117763a34518896516823c4c6ee8a331b962d9c46a88b71d66075c5ab8a531c6637fc6678e8f130613f420e89c30d322f842fc88ad001e2db46908d25163a2f2c04c8edb1ba6) (ReplayFast.packedGroup 6 0x266c4cc8ddd14662dbc7748e9d17d6253c5c689bf0a420df4478899111c6299459b8eab05f22db46e88bb10dda109c3ce8abd16ca253446a8e9717a23a645a58a75148610bc7788619174939865be821308e6398452e8df7190e2b345738f1d179534fe10984731a7e181c2194e6188e6084c1be84270a421e744df8eab05f2230456d88d51b5234fc6268347159a315c5738bb29b53235452f88b71b51299654488d514be22dc5298a651b53172c30988731b52398469b494f86fa25344a78949124a238c4908ccd182e306446a88b511e226441a68b7f1a3a29f45328b37084e344c52e8a5b18123bc4621894f124a247c60b8c191be61de47084c4396fa084c6058bcb18862b3450781c1091a3684088884f078219dc7388d15184633dc68681fb1a76027c57c88cb1b3636246208ad503c2359c65284bf0f620ca41a98c8919062aac1b68c8e9b4336fc7754ef18f7210bc6264d13929e3474492891f199a305c60c88f116fe344c566842f172a38445be8c0b1de138462138cad1c2204f45e08b1101be37e4604800d1b41299652985011a253a764cd89991bba28cc2ce834d16fe2e0427a899d199a305c5c58a3b16de23ac4a7891f11c6248c46a88b511e2264474e899b13323774519859d069a2dfc5c084f5133a333460b8b8b147623ac4928921183223545298a65171a2ca44cd89991bba28cc29089c102860df445b88f108563bec77a82f917422b344d48b6d19a6344c75b87ff15b6172c5e08af11a2e037c6204b2996fa383c6df8eea9d3b2cdc2138e9d098e2ae461a8b29171a22a41758d1d148e348c73e8b7d0426302c6218ef114ba296c6448c09026e07046be8adf119634ec67b4ef188e6235469f8cf69cfb30d44548a471572131c21388d5024639f47828b3d18122b9c52e800d1de128d63688c2e94cb294c4ce8ccd182e2e2c4a78c1911aa23c42ce834d16fe347468987a1172a29944ce8ccd182e2e2c60c859d069a23c456e8eef1ba6302451a8341091a0a445888bac94cb2df42398a64972b23545ca8dbf1a5a3372518ca5b1de33bc461b4e8d91aa3acc4788999133626745ab8bbb1d1a3ba45188c171e2637745198a2307ce381c52b8b3116ca35c44c289c319be37c466f8a231d663c4c5dd89c3130a381c5988b651ae2295c4cd89991bba28cc1f38e8d14623ba44788b5709fa10745f085f9115a003c5b68b11163a380c4cd89991bba28cc1f389c309fa261420e8be1030a2c544568b1114ae28c446a88b7133a050c07c8a2f16122c6c60089e91a0629cc48a8d9f1be637fc66e8b669c072d74488891913d214847458dd1131e380c24f814f1daa2e6c5098e371c3e2e1c6fc8a429be32e9c6f884731386261452b83e711aa050c6ad8a4f0a4e24746984df196ba244448c89e903d63a2c6818e0314fe38cc6f88e6d19de149c5748ded15462b9c4b48eb108020a847234eb19d6236b248ecb311b6e27a407c8143138626141f38e8d14622674541891d1be60a8477f8cb912d206141888b15193639444538b5a99bf288c7598f131776270c4c28e0716622d946b8899b133237745198ee9182e3a344788b5719be288c7598f131776270c4c28e0716622d946b88a57133626646ee8a3307ce3a345188ee911aa23c45ab84fd083a2f842fc800f030a2c4c5b68b1d1a9e1064592899b1332377451983e7138613f44c2841d17c2061458a88ad1622295c7468a311dd223544ce814301f2393c61a8b1b16b6340c5398d9f1be637fc6fc8eff149e2e1c4b485270dfa2f9a592cb5d164a0f9c4e184fd130a10745f0800f148e22b458885f916da2b7452b8a3111aa23c453e8d51084e06e47488a4d195a3a5c3308a4303de387c72f8ced082e2b5472b89f71749354652b8a3111aa340c7018d511e1e37fc6fc8d5b170e19846784f0f94fa3c3c6b08f1b1da63a5a6b0cd651ac12c964f485211d162c7c5928e53131e37447018a7316b6127c0a78a05125a3b545d48c2719822ba47158ceb1aa5309e52b88d5184e290c2558e1f1749337e5d38cdf138626141f3814301f236dc4f48ce11a61337e5ae8cdf13d23a2c70189f499bf26141f38a3111aa302c6778a0f19be3a4457381c11745337e5188c0b19de29f446a847314ae283c2008d5b0d9223c46818e0319c22b546c34d31933e340a670c8d508e6295c6708d31149e149c66f8d111ab6302c1f38a31116a2674541891d1cea283c6c28eff12d20c445f34d5394262e6a6a8ca7d14ae235445a882d123a33b46a88d53183632f45518d8b0fe623625f3c8a71935367e52b88d5123a01946a98d5b18ce2a8c56c8ae71b3e25a2676cced1b0d309e6138e0303de2af45f34c279b0e105c613882d1be52e8e5c38661174533be46a81ef105a39b26e2c0ad195a29245ce4db7828603e46db491d80ca20b46784b959d622e546b04e079d662eec4c88ccb16622d92771ca051dc5267e3128ece9d1706e47494ee395fa3b542f48b9a9bff11cc0068ee31bfd288e7598f131776266c4cc8ddd1466288c7458b57133e2cc4703891d1226245c6e289e89c0f3acc5dd899f16622d946b88a231d16295c4cd89991e263774519837d1dd2305c7468a3111aa22d44788991133a2d5c7038d0314da33bc4878913122e27a45ae8ab70286311c0a18ab7133626646ee8a330a42295c1be8a3111aa))))) (q (q (q (ReplayFast.packedGroup 6 0x39464e08e509b5f22f46d74deb922237aa6ddc9c71b75378e4b08de2917b35bc45e4ddb9852376a77ecc291df9277e2c18a409c4338845824a15942a277c5064b639866278c4f38b6293c330cc4f089e516c52cde6b58ccb14762e326b5c8dd14762e345ef4bc9979230ce4f78c329b63127c6d84d6f9a0a237c4728d6f132235aa702c9bf15663812771c64115e53b3e0a189850aea3b3a6d8c8571b612d5e5ee8c8893d71d3c6044963828e2bca471c93911c52f367458b8c9d0f0e0c7434a0b9416258c5e64c0d93d63032506ca0b1419268e50589a299ab282c66a4d279416349a6b5c9eb1ad533fe5058cfe942b282c5e64d6f942a35ba745ca7d12223632739ca851ce537564558dd49dd3245c4668619179e228c6264c198f8a372a51ac9f914692efe55c8bbe91c72a3413b830314c1382e46a8e0b14de2902475c9131b192e2e5128a44933b18a4740492594a63372780c30314b6101454a8bc49b632af46bc4a6594b6003471a4bf1957631b271aca8f0e9e38d245fc9151b1929060b38e829baf08544b5493392662a346eb4dcb957616f451f4e8f98523a3a59fcb051ada2d946b84c1197be35c44cd8999160a22f46088b3f1b6e28ca57fc8e711ba23946b88ccb160a30447708efc9ac7358c4f38afe9d833b045dd8dca97cb25945a08a331bba2eec75a4a15912a27ae34d8b6f13d628545f248bd917a22e443a88bf1481313e4b28b411a65370e5438bf29c7327045a58b4d042a38e2470c8e111ce370c6da4d6d96622e045f549df93be2bfa5a4c8d714ae382a49dc93b16912a4e4c28401054232e262dc383100230544648c5a935710744c28ecd13562f8251ec919147a2a4c6c84e2f8e8a38ba4b0c961160a35b446e8cca9203246c7208c491202313a619c9f11865303e48b88d514ae0dac6074909909e186448b8a8911aa35544848b85922e0f445c24c0f981e33726d4ca8914a6235452f88b7122e36a45f88a64986728246194c17966227a259dcb3b1a053a4e4c18e92993b39445588c9c9d67260c31282831c113a4e1418e929dc3260c04c8ee0986730cc7598ccd1b62305a759ceb31332266c6198a451bba2eec75a4e8d9bf23022619cc331d6616741a68b7f170213d47468ccd182e3c0445b89251d1e26144ce8b8b14762dbc4cd89991bba28cc47588e318323ba450a8be5112a235447889911d1630cc759859d069a2dfc5c084f51d1a333460b8f01116e249474789851386266c4cc8ddd14660df44ce8b8b14762dbc4a68afb11d625244718ee9183228545f2889511e226445ab84fd083a2f840c28b151dc62e344888b3714a60df44e184fd130a10745f08185162a22b4588891f1242305c60c88d516fe244448a8beb1c4e050c6c08af71be6305c60c8df91d362d9a6f9cdf31b7e1f8c66e88a3189e021c6304dbf9b7e3baa59bcbeb166e050c5e34e8b96fa3a2c4c289c306fa13d451d8b6f11c623c44c8891117d6050c4cf8c17183223547078dbf1dd5267e4cf8b369d172e347458b371c1e36fc7754ee386fa270c27e8985083a2f840078b1d0bf22db42908db7131e37445f5849f12323b8a619ceb30b3a0d345bf8b8109ea3a346668c171e0222dc4928e8f130a270c4cd89991bba28cc1be899d171628ec5b788eb11c630647748a1517ca225446a88f113222d5c6198eb30b3a0d345bf8b8109ea3a346668c171e0222dc4928e8f130a270c4cd89991bba28cc1be899d171628ec5b7891f11c6248c50a8be5112a2354478899114623acc2ce834d16fe2e0427a8e8d199a305c78088b7124a3a3c4cd89991bba28cc1be89c309fa261420e8be1001e2e7c2fc8b6d133a2e2c4a68a3b11d625247748c1911aa297c5ab8a53172a266c4cc8ddd14660df44e184fd130a10745f0800f173e2c742fc8d2516da13d451d88eb159a26a44d680f91d2e2fac4d08b8d0a42263c3ff8eb7093e2d825cacb9517ee294c2fc8b6d13860df44758c17183223540a18db713ee2e347868c171832278c4f38ed516d204446df4f0d99ba3c325fbcbeb151229fc0938bf7024e26825fbcb8d0a422fdc76f8dd1154a2b5467c890719e62e925caca5306fa270c27e8985083a2f844568b110b3a0d344ce8ccd182e2e2c60c8b951bf23a6c7774a31966e3a445738781181200345184c3396fa30cc46a8e0f1b7e3baa619cb37037218947488e8b196a2b9c5c681851866302c58a8c09186a07045f58a0f070637243f18f0c99e7337412c8cf29d37374c60449a191aa3a6c4d04ebd82862f1c55c8ebc924b3acc2ce834d16fe2e0427a899d1d1a333460b8b8b14762dbc4cd89991e02377451988eb124a247c47189211dd228545f2889511aa22dc478899116ae3a74485890f1226245c5c68beb1e062cdc5298d3f02862adc4cd89991bba28cc290837d182e30641a6842b1df63bd417c8b1d159a26a435b8b6d11823a5c75b88a914861ffc56d86a71782360c3dc8af11ace2bdc620888518d2357c1344d3f9a7e2df274eceb3133a3a346668c17171623ac2ce834d16fe2e0427a8a3b16ae28545f28895133626647808ddd14662dbc7748e9d17d6253c5c689bf0a422a241be88e311e226445328b37084e1e7455e8eab05f22ec446086ed15b63984759899d1d1a333460b8b8b18322d5c50a8be5112a16741a68b7f170213d478088eb1476) (ReplayFast.packedGroup 6 0x27f42468bb707de03845bb8d4d18ee322450f896d0b7a289c5c28d6c991b27f450089671d1e323456089ff13fa279c4f1876707de03846a48b77196132362468c8c9963353463b8c93143e1b7c03c8cb092cb27c40608bb70ece0fbc5bb8b00968729bc6578a13168625944ef8b6295db284c7428b62968727c46578bbb16622d945aa8ccb14d22d0446a8a13109e18645c28b4316ba27844328aec92cf1de44b34b41940a2824509828d128a3a145b1496593e225945a08bbb1e26377460b8b311d1e28cc5b28e93199532be5a48a129c87372c2de8e43115134260738b6292ab27c40038b770bfa1de4549842715152d7e5028a0914261cb449a891916be2bcc4aa8e95833639525f4ca051412251474a8be89977109c1f38a8b0dda2fec150898519752f4e5e98c0895131eec4438e54924331a44908a891a1232ba544cc6911e631826f3cccd1812379c5478a589cab2bec57e4be997d23952480ce550d12174c4804a3d947a3952508ca111ca925164a28e549c3b387472a4e419c82395271fce3f1ca92bf657e8e549cf339e45ae4c2d80ca30b2683c19d17e934364d28cd89b232a0448b8d909b0b244c6c64e6f80ca39ba585c5b3093e263c5858b20916b19746064a15937e394a72ac5e91ca9249646a8a131ba624946048303142a0d32496c92d11aa22d46c288151a1a0c0c6834a5f9506294c52f88b9116a2a246b789111b16361440a8943127a342a57fc6991969304657f8c1091ef113c461490d92ca2d04789890c9bb71ee46224eaf9d5e3a4c5d88cd49b1336246c849ef982627bc6ed4d8991ee3622785cb111e1628046c0c4231921389e6b38bea9c2b244c3dc8e14958b3bf45624dbb919e06346264e51953218941418c76985716bc1048c2b1ca137d62d7879d029237d46dd49e5933626645ac4a939336266454b48bb92fe25ec4de4cd592b2256c66a4b0f8d06261c5874a0b93da279c5058b92930326044be88ba9a1f2a7454d8a2a99ff22d46b88b0514352e2e43a899b13322e2a4bac95b12b228745458ccb084e25d45c68cff0bfe343a75dcb5d17763aec60b4c0394ba2a746018cdc9b8b27446e24e1b9496324a704c9cd09fa2a7404c86991c1125365dd8b3091f3314447c8c60960320a47614e45938639124b3c53710523032722c6250d32260c1418cb49e172c447854aed8da22bb24d9c8751ad53a265d88dba91c335b44f44d639596131c51c4c339ac630ca4f7c9ef11c13b064f78ec097cb27bc5f24b3f93de2cfa6b6c9ef1ad93c4e4f78f129b9b27bc6e64cfd93de33f25dcc9ef177134be4f78d2e9a8727bc6a14b5993de2d625c0c9ef17012a5e4f78a96977727bc5dd4b5d93de2d725edc9ef17b52f261258f169d672c147478699160a340c7598e8e935713f44d54b9d8ce610045ce4e91938626147484cad884e32b26e8cb65158b28346f14d9d9322164455c8a991ca236724d5c9c31355264e4f789929bb30dac5134ee9944a28ca4c9c995132634ba6d9c9ef133626646974d4593de333443a8d451b662f3c1818a149a8b0d345bf8b8109ea12447888a531732351430c81d7179e38cc7748edd1952228c5be890f123631146ec8ac507ea25bc2158bc113d237446b68bc913de21d45bf8b8109ea12444e08a530c32075c5e78edd11462d345a58c4505963a225e4cb4d0ffe11a45e44dd9892221d430c8bcf15b2228c7168c4515ce0fd45e080e5088e31ea744cac507ea3a243ff4ebd884e3af24a4c9ef13e2266c4cc8b5917b2280c4ff82c105960cbc64f4d6794ae07bc70f49e193ce27b45e44a15942a30cc4f089491acd3c566b88b55160a340c78a8e8e9ad72e346b88b051ad63bf46654daf9ae634146818daf1a6637624d8ca2b1a0a3bf2645c8df11ca289a4ddc9cd1376322c4d889b31c8a32da4ddc4e30c2e2fec4f78cfd09fa0f9c65d89bb173925764f78b80981b3a3c7108c0d12ba259c5128b00929317a44a4894d140a282470d4a0b8bd228145048a0a96e326644c98b711c41284e5098e54979b35bc36f8bcc984327bc5b78d73199238844cd899919fa28cc4568c210aea2a4a6b5cb8d1ad635c44cd8999160a2432513cdb51dfa289c59a8a0d933626644864dfb90ea36d46998efd1bf535be0888a131ca9258651d8281098a2d4c4af8b65171a35967028b4a9d8727bc54c8bb91d86287250dc8751a663bf46f14a6395822afc6818b8d1ae134ce4cd89991a6536ce5098e549acf359c6d98b929cab27b44f38b92925f2e747474bc5950a01b45f94a0b941625244a68e1a923f244c13b8a851b1934d627e8d349b831d9c6e049219242247c6304a598cc229645e2493d94d624f44974b0f8cba23bc5874c9d9382082464e4dc58a6e18946e24ebd9382131c75e4aed95da20a472a4b0383d6270c5814ef1922e23447784b0784122afc5834e85951a059c7424c1f919e2672609cc13183d250e4a18a6297932f2450d8d6497272f245c98d649acf2e4c2834b879ace2e1a614c80118292eae5688baa9d930c7c7644e099306382259cc9c316713b3e4e08ece9d672a647594dfd9052261c6fe4f0790523c1a782c4c71e093bd66148ef49d230f9c7484ecd930a3b32716c4911c59267652c899c9dd314047744e8194b23a0277dc9bf1df539a64e58e689c17160c7054d77938e35da5e7c8cd179d)) (q (ReplayFast.packedGroup 6 0x2df40878ccd14262bdc5448be9186635b435d87c5177e30c4246800b18122d3c6178aef1baa2d8a729cabd0292394c5958eae9e1327c442b8abd1336266436c8bd10dda2ec47298a96977b215c55e89ff13fa165c3a98c93177a35e2789c591143932be1f98b629453274c4df8abd1542280c4ff89fd042a08244b5821f072a2f645d88d0105d628a43aa8c049c1b3024740c9f1142635c45aa8b0503de286c4698e809d5f280c4ff85af19413a565048a050dfe3a525bdca131c162d8a51aca3516f6038272aca09140a14942eb8e54946b271451a4c8b8d522d8a4b3ca0b069a2dfc5c084f514762dbc509884f159a1f144b38d911ad92a4649b8a609b0327f45008d81176d38c65468b629beb2eec5988b651ba229cc5408a7b150a2d745ad8c171ac637d2544ca09140a2a226ebca0b069a2dfc5c084f5140627fc5a58b4d1bad255e4fe8a0108f22c445db8423192126ce505834d141228144d98c37128a255c6e88bbb1c6233345778a909c6327c44ab8a05141238c46198c37128a2b044d9838314160d345bf8b8109ea28ec5b78a130e5a280c4ff89fd177633346048a9b0202322c5028a09186e25145608a130e5a27fc4fe8a9b02023abc5c38a1f15ee01e47064c8b9d5e2e1c50f8d6b033a2bdc5508c8b13c224d45af8af317d6246c4e98cd916e62ee454982bf181a1b7c1128cae9ba327c475a8b311dfa37425c3c9fd140211e45888bb7055e32426b5c9f114160d345bf8b8109ea28ec6b5495792ae28145048c37128a2e1c43a89b314160d3457788b913d22cc45dd8a911999255e4f88a05141238c46198c37128a2e1c505834d16fe21d45c084f514762b045658a130c3227fc500895715ce0b3c78989e9171a2cc46b88bbb160a33344618f0910a618944b88c8116923a3c038863316aa332c7788b7711e23b0c51c8d6c9e132b9c5028a091c6230cc61b8945158226cc505834d13fa28046048f0915362d1c09e49579c6230cc43a84730706284c0588c589523302445bca9b1d5d22e65098e0b16c53abe56089ff13fa28040808c93168e11e2789ca131c162d8a5a3cb11176e0abc6484c3794263a145b14b879c6230cc645879d157a0e0c5028a0914261cb450589ff14022e1c577819d13c224d47208b5f15e6246c61b8b47059e3c4c66688c31e12214c37687b117622e446bd897919013c4e4f8879d1e262d747478f051d5d2d1e4f88e3118662e1c5778a05141206744f08e41186e21d4509872d126a0e0c579891b168e2d7c3ce8abd15a211cc45c88b713662b2c3f18a0b069a2d8c5308a9115fa2bec4ab8c6918c224845668ae911e2396c6048ccd1d763b0272dca9b1cb62eda61bce3118662b9c61b4b8793e238c46198c8b0f3a2af443a89b30706284c3f18a0b069a27fc4fe8d79176217f46498c6f15ce00fc0808af7170e30246668bbb16622d9461b8d0913c20adc5ae8d6716aa0f2c12a8c68986f21d42398383142602c462c4c8b870628145048a130e5a243c4e589e1126a39046848af29367284c6e989b31c6230cc5028a091916251456089f110ea282c1a68b7f0fa612645028a091426091c2028c37170213d451d8b6f1ae6332446d8c8b128a0e0c3f180b113fe27f47438c5715de34244f08b6313962a5452c8a2711ce23e45f28c1315ee33343ca8c6f17823a842fe490d93e224324d9ce3118662d8c4f88a0b069a2dfc24c8a13048e2e0427a8a3b1baa3c042c189b29917284c7428b629c6328145048a131c620a344a28e8516c538c65028a09142638c44a28e8516c527be5c084f514762dbc6b98cc910ea322c4f74a2593e2282c1a68b7f1ada2cfc5b28a1a9bb3281450489451426213c5f48dd8971727c443a8e8f17162dc46068a25132a29126ecc9f11502245c6c88d891bb136ce4f889931b66303477c8d909c6327c4718887514160d345bf8a130c322b044ae89f11c6221d4505834d16fe2f344e689d115da278423c86411a12257c5af8b42979b27c45e689f10a6e2b04718887513fe27f456886df1392390c59c8a1f0bfa001c5fd8b7715162d044c58d2e979b14dc5608e3110ea282c1a68b7f1c862bb42fe800708f22ddc4af8caf16ca2e046b684f5147635ac63b8bcc92bb2574509872d13fe27f44878ee313e2243c43a8a0b069a2dfc50986190bfa11e45dc8a9312be2d945c084f514762dbc60688d1042623d46268a2706d627046b64ee39926287c577807915ee278449a8ee292bb25742fe800708f22ee45498bc312be2d945c084f514762dbc60688d1042630646b689171df231324aec9f114160d345bf8a130e5a27fc4fe8c93143e2bbc03c8af70b7a278449a864116be2bcc48d895d1d1e2fac75a4b439ada2d9263bc58316c532be657898918ed2bb65608a130e5a27fc4fe8c93143e01e457b8b391c1b38344f04caf93e22fec54b8b4192f625f465a4b398a6e282c1a68b7f0dce27843208d0916be35b41508985167138c65098b411c61390e4ff89fd1c852d064f88b41195e282c1a68b7f170213d451d8b6f15ba28145048a130c32297452d8aed128a2b045a18ccd181225946658de916ca32345348acd0f8a2f2c48b8d6c94d327c456e8a0b069a2dfc5c084f514762dbc5a08a5d140a2824576894514b62d0c6668c09195e2b044b28de9191a332c5b28a6911aa284c427861913fe) (ReplayFast.packedGroup 6 0x1aec6f7851305722e9c5be8a8f118635ec2c68b6315f6060c5488afc9af724345dd8af515e6278450982fb17fe317c57b8be914e629ec5428df516ba2d6c60b83df139e30c40a4800b176235ea579c9f1140a282457989451cb235c45828a1b14262d8c181893292c7246c49a896295e727c472c8d71160a286c5098af31322332c52b88d319ba0c0c5b14cbb93e21de472c8d71160a28343128cba95e72bcc5028a091c8227c472c8d71160a378c77e8af31e0224644d98a0b069a2dfc509811113fe20a4783812312de25b445f8e8b16fa29dc5dd8b5d193a2d6a783ce591bc62b047834e419866390467e4af393e23c045608e591ae22c1450189fd15e630cc7828aa1143a27c47828f0115e630cc56089191cb235c458289b314160d345bf89ff13fa28343bc879d12aa324c50f87530b7a2df45af8b5c943b378c5618a991dfa20a4680879d027a2872782cf0115e630cc72c89b314160d345bf89e91ad6305c5dd8b7d02463c14505834d182e2eec6668f0115e630cc560891914262a644b28c091baa2d8a782cde313e2246472c8d71160a282c1a68b7f1e0a1de46b68b5f99762d7c0a38e8e95e727c45028a091c823c0456089191cb235c45828a130e5a24d428f8af316be243c48d8bbd1d1e35ac7488de31ca229247224f01923226cc505834d16fe28145048a130e5a165c1468b7d18662eec7208f01182e24c448d85d31c3124c61468c3313e239646b88b051d1e272448c851f16be2ef2780ca051412390467e491993e239646b88b05143626cc5028a091426091c505834d16c61dac4a2891915ce165c080828d174e30cc7808c08923327c45028a0916c61dac4a28919158224c46578aef1cb235c45828a1b14160d345bf8a13109e186450189ff13fa324c2fe800708f22ddc4af8ecd1bc62f7c5618a991d862c047288d01159a358c6198e8f1542174c46689e9189235b447f8b269d9b27c472c8d71160a286c50989911996295c4698cdc984b27c45608e5913fe27f464985fd000e11e45fd8b7712be39146128de2923327c45608caf15de39646b88b051366282c1a68b7f13fe27f4487891b12323a3c5de89e91ad6305c6b686251776358c5be8ecd0b2e386c0074bbd93e239644d98a0b069a2dfc5de8b7d18222d7272cca09140a39644f08e83128a3a544f88a0b069a2dfc5c084f5147636645c689bf13662d945988bbb16fa215c55e8aa11cb227845028a091d06251472a8935199a2dbc6b98cc914261cb45b189331baa0c0c4518c0915e62d7c54d8781123635b46c08b8b17b60fbc11289d3140627f45bb8b13155e3c4c5a0898913453a563b58b629b3339644f08a0514123a0c4a28a130222245454280891b313a0e72c89e1126a282c1a68b7f170213d451d8a130e5a044474189b314160d345bf8b6516622eec5be8597158239644f08a09140a3a547208d6d186627043e28e429d073a0c505834d16fe26cc5b28b3117762df44df8bbc9d072e3448a8caf15e6228c5b18e8314d622fa67ec915126a284c396851f195e2bca72cc9f114160d345bf8b8109ea28ec4d98b6516622eec5be8b6f140a2824509884f13fe27f408789f9138a39644f889b314160d345bf8b6516622eec5be8ccd170213d451d89fd140233f45c68a391812092c54d878119221d9c1948b2b024627945d54b2b93e226cc505834d16fe2d945988bbb16fa33345958b8109ea28ec67e8b8d147230243c08a9b13fa28041258c9107de2ddc3b38b9917f60ca455a8a7b021e2dbc509811118fa31ec5778bbf131625dc54b89e5177225f47108b231b0a3a3a5dfcb6514160d345bf8b8109ea284c4278a8b190e2b3455c8e231ad92ad64f88af514160d345bf8b8109ea28ec4e289b316ca2cc45dd8b7d141228145a58ab5177e28a44f88bbf156a26cc505834d16fe2d945988bbb16fa043c6668a0913fa279c5008a391812092c54d878119221d9c1f783291a8e2e645c78b771a4625245d58c7b190e262c2d78031152e30e44ea853d130128a65c68857093e28a47298d7912c22ec47348289198539664a28ac10b2e2ef418e8c6d19262e3457b86e71c7e17f40038c331ada2fec5bb89111cb229f46c48acd085e07bc7618a271bd2048c4974cfd96562bd4505834d16fe27144d98b6516622eec5be810f199a284c1238abd10ae127c6bc8bb116a60eac67e88751d9630245328c330d76259c7838bb319a933f64f889b314160d345bf8b6516622eec5be8b8109ea28ec4e28857157a127c6bc8b53050239a458e800f17620be42ff8aa113f22dbc67e8d1f0d763c1c7688865181a37646b64d1f93e233f4144800b0dda347c5048a0519862dac6ce8eb9117626246934bab93e2282c1a68b7f170213d451d8b6f1426044409182ab1772303448f8b62977f2ad45958af51366282c1a68b7f16ca2cc45dd8b7d021e33345c084f514762dbc509884f14021aec4b38bbf1366282c1a68b7f16ca2cc45dd8b7d0d762ad40878b8109ea28ec666848d055e302451c8b8d10ae127c10a8baa977f2efc6b68bd51366282c1a68b7f16ca2cc45dd8b7d0d762ad45c084f5147627145b78857042a394c7848f07161637646064bd5971a28e46048bd51cb60fbc09182ab1b6528e64b88ef184ee2d8a4b8ca131baa2d8a595caf514160d345bf89c513f226cc5b28b311776))) (q (q (ReplayFast.packedGroup 6 0x27c45408a99158624345778e591ae22c145628af313c22a8455e89cb0f3a32b46bc4ad1982e2eec4f88e5915a235c45828a1b1366282c1a68b7f1426091c6668b7d0d761e046198a6518112a065408e591bc623c456889b314160d345bf8b8117b6379c5dd8beb199a2df435d87811c1a30ca6f3c9f117b639646b88b05158a378c2138ccb15a22b9c4868ef115de2bcc4f08a1b14160d345098247182e2af44e5879d1af22ec43768b3d1536379c4f88e591ae22c144868ef1182e2af457989e113962b143ce8aef1af22c740078def16423a3a6f3cde716b92f6e4f88e591bc624347788d71160a2b145ed89f11cb2332c5688ae71ae22c1450d89b314160d345bf8a13048e2df43c08de697b72eec60b879d17b52b464f8890d1de22bbc72c8d71160a2b1457989e11366282c1a68b7f1426091c5688c17177633345be8123021e2bd46f18ccb084e2a2c57a8a8095172a2c3768b9914f6301c7658c0915b22a3c52c4af593e239646b88b0515a224347788c17177627a457a8a0b069a2dfc509884f1db62b346b182831ada3a3c5f48d909db727c44868aef1cb235c45828ac515e6278450d89b314160d345bf8a13048e33345be810f1db6302464a8a65186532560918987153232546fe86831cce3b22568c9f11366282c1a68b7f15a22df472c8d71160a2b143ce8af313c2272c55e890d15de35e45d886ed1e262d4c14083ab05122bd45048a05021e39a463c8cc312ee32545e88de2950327c45668e591ae22c1450d8a131bc6332c3bc8a571c3e30ca568c9f11cb235c45828ac50f3a2bcc4f089cb157a24345778d7917621bb47898ad115022bd45658a0b069a2dfc5c084f51476284c4278b5d17d23a4446e8d89199625d448b89a71d653c4e4f88d71160a2b146b18f12921b27c472c8d71160a2b1457989e11366282c1a68a0313fa243457389eb15422af44e5879d1d5a274c6b18f130dda04f415f8bb11a022c546d88a9b18622e9c60488650e9e30ca756c9f11cb235c45828ac513d61e7457989e11396243457389b314160d345bf8ead177633345be849f1b62043c5a983ab11ed3ab64f88e591ae22c1456289eb0f3a2bcc4f089cb157a2b444868ae71366282c1a68b7f1d5a0be45a98bd9075637d447189f113d639646b88b05158a1e7457989e113963ab45d886ed157a2b444868ae715022bd4505834d16fe2e0427a8a3b1426213c5f48e91034a23746c98acd12e9238e5ae8ccd16fa127c4714a7b95ce0d34471c10f11ef3b2c63c8c090d4e23da4f5c9f11cb226cc505834d16fe24345738a8113d62df45dd8d71160a305c50d8a1311c62d8a540ca73150229ec5428d4a93d727ac4f88e591ae22c1450d8a131572238c5b14ab993e239646b18d71160a2b144868ae702463c4c55c8ad71a96305c53d8bbb199a2e445468b6293d72434505834d16fe2e044f58b6313e239646b88b051436238c50949eb982e2fac4f88e591ae22c1460b8bbb15ea2fa46668ae7158a2bcc4f08acb14160d34509884f138a3a4446e8d891996245c75986830fea27ac6194e9193e239646b88b05158a2f7c5aa8e911bde3a3a789cab91e252e464f88e591ac62bcc4f089cf121a2b9c6b88b05158a284c17d8a0b13fe280415f87b1162a2e446188af718ea15f446188530d4e3202486c9f11cb235c45828ac514160d345bf8b8109ea284c17d89ff121a30cc5448e311b8a32645398a7b150a32744f88d4b1cb235c45828a1b1366282c1a68b7f1426091c7448ccd16fa1e045328c089d1327c472c8d71160a2b143ce8bbb16ba2d6c6fa81491d12087a64ecc1713d22fac5a58d630b5e0b2c64e4d4b93e2352c72c8d71160a2b144d98a0b069a2dfc5ee89f11a9639646b88b05158a2bcc4f08a0b069a2dfc5c0812311c2272c7298b5b17d6358c78948e193e239646b88b05158a282c1a68b7f170213d460b89e917d62d2c6b185af15152f765be8bbb16ba2d6c60b8d630b5e1e745454f139e262a2c2138de29a97396457989e11366282c1a68b7f170213d437682bf1762352c58a8df517762fac5be89cf1ac630146d88b4d13d137d64f88e591ae22c145628b5b182e05247574cad97623ae2486c9f11cb235c45828ac5121a2d8a6f7caf51426213c5f4836b1b2124364f88a8d1b8a24346f78af313c239646b88b051436282c1a68a13024632b46fa8ccd17ba37545094bdd98122f744718a0b069a2dfc470812315e627844fe8abd093e272c6bc8f0b0bfd37d66f7890d195a2a3472c8a1305f637d45ab8c99084e2bdc58c8de297bb2ae44e78d6310ca30c45ee8ea49b8b2bd450982fb15022fa464c4cad93e2048c57989e1109639646b88b051436282c1a68a130222297454c8a9b1bc6332c2138779195a234c6e286ed1d1e2ec45cc891f19ba2b640c18c7b181225e44e28ccd166524365468def15ea39644d98a0b069a2dfc50982fb174e2df45dd890d17fe27c472c8d71160a286c4d98a0b069a2dfc5be890d174e2a346f7885316ae2a6454d8de31812060c7664bff91862ffc4f88e591ae22c1450d8a8d140a2824509858d15f62bf449b830314c12ffe5ff8c5f17d229cc53d8b5d16b6358c6154b5795ea2bcc4f08e5914260bec6fa8c9915ee2fa45ae8ab9139e358c5ab8c309bdf27c472c8d71160a286c4d98a0b069a2dfc5028a091426) (ReplayFast.packedGroup 6 0x2edc5be8aef15b22b9c1098c58981f27c44d988e71676282c1a68b7f1702303c4f88a731366239c6818d7114160d345bf8b8109ea28ec5028a091426044455d8ab7128a2e3477888ea981f2fac484c9f11366282c1a68b7f170213d451d8b6f11ce36bc5098909181e36f2473c9f1158e26cc50988e7119e33fc78a89ee979f0c0c5b148cf9426233c5e7830316c5233e4f88b6511ce282c1a68b7f170213d451d8b6f1426075c30c89ef1bf62944467856319d226bc6dd890f1226245c5c68a25156e387c6eb8b4d18663b1e5ec8ec691cf284c0eb849111ce31144f888e716ca2cc45dd849111e2296c56389b314160d345bf8b8109ea28ec50981d713fa294c5e78edd15b236a47888b4b1c66228c6b68b8d15662df471689d31542375c71c8ad315ce263410f8995152d31164f781b102c630545738a130c3231145b28b311776296c505834d16fe2e0427a8a3b140223446ed8213028e328c6198b7d13c2244c48b848d04962e345128b75093e219451a48e793e2124447388dd11ca296c505834d16fe2e0427a8a3b16de35cc6648a051412284c0eb861913fa280467f8d711996304c5828a9d14a62f3c5628edd15b236a47888ca90fea228c48d8c97188a27843b388fb1a8a32f45dd8b5d150e2d6c60b8b071289296e4f889b3140a28245098a5b199a2eec75a8b3b1662313c5e78b65118a2d746c68bf914ce2a1c5418a79128a305c5ad8cdb1aaa246c58389e099b727c452d8ccd177626cc59d8b3116ca36345fc8a83182e2a8453c8b5b14e623145ae89d3140627f45aa8bdf11de252466d8a5d06ba2a7a6c6c9f10922158c5aa4bf993e2296c6668bbb1d6a313c5988b65142626cc59d8bcf14a62b1c0eb8619197a3c5445188fb188923164f88bbb1d6a313c4d98da91675296e4f889b314160d345bf8b8109ea28ec5b78a1303ae18646048a5b10ea36bc52a89ef118a296c43a8a051412284c0888bf914e62adc55d8d6b128a244c7788d8c97f3274c52d8a0b069a30245fc89f112c621d44d98a0b069a2dfc5c084f514762dbc6d78a55140a282450981d713f2273c49d89f1139e27e456389b313fe27f45a78a1315de37545b14b4f98de17f40038b4f17722a4c5e18d2b185e28fc3688c6a92772514543826112762fb4544828118661b446178aef1baa2d8a49dc9f114122814509893b15fa2bec6e88bbb14160d345bf8b8109ea0bec5438a8f04c228e44b88c5d1ad62bbc645882516fa25847344bf992c627844f889b314160d345bf8b8109ea28ec5b78a5b1b5e21d46048a051412284c72a894517f227c44d98a0313fe27f45778caf18de35ac2fe800715422ee46ba8aae97f337545b148c5944a245c53f8501197a058c4628bf9144d27be4f88a0b069a2dfc4f74e5594260bec72a8e9517052fb65e18a3f159a2fb24b1c9f11366282c1a68b7f170213d451d8b6f1b5e2954509824712c638fc4328c331c6a22ac5b1496393e228245028a1315ee2344505834d16fe2e0427a8a3b16de1cb43f1861913c2258c5b1876b128a16f46198c1f080a24046fd4a5b94160d346048a5b119a284c66e818316c52b4e0a48ab315a6282c1a68b7f170228145048a13109e280c4ff89fd142a0be45d88bd90bfa25ac6eb8ad517d6245c1e88a111b1e1d4c57b8c6e936727c45028a0914261864505834d136639646b88b05158a24344a28ac11732321c091879d0c4a25bc5d38c171d1e3abc4f88e591ae22c145628c870c4a3a3c5cc879d182e244c4d98123174e2814504890d128a286c509811114160d3453b8d8d15de22dc74d4eaf96b63abc5ec816f12ee04041468c091866307c70a8b54990f27c472c8d71160a286c505834d1426321c54c8a9b1bc6332c7678e8f12aa27c472c8d71160a3b3c7478a1b190e2a6466588d315362814504890d128a26cc505834d1426165c1468ba718662674604495592ee001c4aa8b7718663c4c60f8d671cf13b3e72c8c871532378c4788a9b140a282448689451366282c1a68b7f1d9e2814504890d128a2bcc4f08597063a3092767cba716fa30247678e8118660a3465d4ecf9cb2321c54c8de31d9e2d726b3cd671425321e4f88a05141224344a28e591ae22c1456289b314160d345bf8c870b2e04041468ba716fa30cc6048ebd13e22814504890d128a321c1468c3317322cc45608e591ae22c145628af313c2284c30c8ac311de2d544e589f113222b0c5028a09121a25145608e591ae22c145628af313c2280c4fe89d1050639142fc88ad001e06145b68d211a02291c58a89b7167a254c6188d7f1a79272e72889e91542272c0ce8eb91762379275ecde311e23a0475e8b5c986338fc6184e519c2a3a3a643c9f117322814504890d128a2b0472c8d71160a2b145098619140627f44bb85fd000e2ddc64384271bc62f7c5618e5116022abc7478c331542385460b4977940a2824486894515822bcc4f089ff13fa324c03c8a1e973327c45028a09121a25145608e591ae22c145628af313c226cc505834d16fe27fc4fe8bbb16fa165c091831d192617f40038b9916ee25dc4f88a0b069a2dfc5c08e59140a2824486894513662eec5be85971ae22c14562812313fe27f45608af313c20c74649800716ee3c4c5f58ccd15322a6c6f18c0911e225547408c3292ef321c4bb810f18f124364868ef115a2)) (q (ReplayFast.packedGroup 6 0x388c0368b1f128937a67478de91b6a1fd454e87451dba370452f8b4b176228545c64a27944e23c43a28a3d13c227e44e2810f1dd2261451989f114160d345bf8b8109ea28ec5b78a2711e23ba45048a051426213c51e89e1138a04445b88de9132a2b0c4c98b591a860a042fc82f919ae2e347118e8b15ee39fa519ca33130a28245028a13109e28f44f0810f138a27e44bf897d12222a8424f85b317c222b400789bd163a35e2488c97d12fe28245028a13109e28f44f089c513f2282c1a68b7f170213d451d8111171a388c7458deb12222bdc5778acf1b0e30bc56a82811a5207ca519ca331bba262c5fa8a0914fe2814509884f0e8a28f44f0810f138a27e4505834d16fe2e0427a8a0313fe127c2d98d65131e0be45a98bd9050230bc61d8af7019e065c6c98c9f034a2d2a4c7ca0914fe2814509884f0e8a28f44f089c514160d345bf8b8109ea16a40eb8e05131e2d2c5678edd034a11bc6394bf5971a388c7458af717d238745778c2f18661ddc2038a4b17e9261e67f8d71199627bc582898714a623546e98ac51d1e337460489c3083a34d456c8f169d6b3ad45988dd11d1e2d9443a89c3083a261469a8b551996294c6e988ad001e2c4458e898d181233345ae87451dba297c5ad8a15182d26364c68a9d1b013c5e3fa8a9d1e2d35962d98a09140a284c4278a3d13c2127c4c2810f138a282c1a68b7f170213d458f8be117d2003c6c98b1d034a35926bccaa51af1335e4e28aa1093e16cc66b898f0c8a2f82774c9f1158e282c1a68b7f170213d451d8b6f1ae633247478c0d16e226547744b7b96f62e3245ac8b5186525ee5048a0515ce0dc4400894512f630ca6e1c9f11366282c1a68b7f170213d451d8b6f1426370c4a689f11b8627044d98a0b069a2dfc5c084f514762dbc4788be513e2370c56389b314160d345bf8b8109ea28ec5b78d731426373450988d514a62f3c66e4dcd9a0634144d88a2b1b9a35c47478b7d1dc22e347058b6297cb21d46d789ef17ca33fc0b18b7d13be2e345508ab713a627c455b8cff16ca2704505834d16fe2e0427a8a051412284c05881d7150e29e44a28b4d1696375c5838bd913c20bac6848c0517c62b3462d8c3293a7274c5b1494d9b7a37ec5aa8e3316ca2df44a649d393a628145048a13140627fc4fe8e85128a2fcc5378a5d148234045778d0908f2278471f8c6e97e7284c0eb8bf3197a2b9c4008acd1c8630ca4efc9f119fe2d944e089b314160d345bf8b8109ea28145048a130222075c5018a8316c63a142c189df128a24145378abb159e1c4465e8a21169a2b347354dc393e226cc5098dc317763ad459d8c4f11aa294c5e78cdc9b8727c466689c11366282c1a68b7f170213d451d8b6f140a282450981d713fe27f46e189f1199a27045638a0b069a2dfc5c084f514762dbc50981d71ba630241258dcb14a638245b28b1514160d346668a131ba630247048dcb14a626345b288f114160d346668a051412284c6e98c091b96294c4e08b7f170213d451d81d713fa2b746198c1d171a2f0c5e2892d1696251448a8ab113c227e4087831d1c7e31b2496ca53142604444968e74962b289c6da8e8f130a107427e8d35115a003c0c28bfb16222c7458a8efb171a2a0c5ba8ae70a1a326c63388c3159a229c7278b4a96eb28045ba8d810fea2aa458d8cd49b8736bc4f78dfb19fe058c4788dc314aa302456e8c33018e30540368945157635dc52e8b871926287c3a9831d15ee2e3467e89e09aef2d94505834d16fe2e0427a8a3b1426075c76e8cbd1aee2a0c5c64a5591e228245028a55177203441308c33128a22d44bdcabb1c852ee65028a091426075c60a8bf3159a031c5398a871866390c4a24dc3940a282450981d714160d345738c15018e30cc1a084071812251452a8dc29c1327c45638d7119962c143fa8ac51c123a3a4c6ca051412284c0eb8ae709a22fcc54389449b9727c456389b314160d345bf8b8109ea28ec5b78d731a0a26c45158e8f0fea382260ec9f1158e26cc505834d16fe2e0427a8a3b16de35cc50981d71aee2f0c68289b1145630747474bc394a6031c76e4d77956e282c1a68b7f170213d45a58dd7042a087c5d88d7695bb27c4505834d199a30241258add1382274c5638b7f170213d451d8b6f13fa2804246878f16f21d9c1f78b1117f62ec45e18617116a372c5c68aa1156e3bec6bb898d17c62ee44418a97181a25ec65c48b5958e282c1a68b7f170213d451d8b6f02b622d26e5ca051412284c0888dcb190a25144328e7313c12b1e4f889b314160d345bf8b8109ea28ec5b78d73142618645638a5b11ce340c6d78d05167635c44668bbb12122fac4e08b73171a244c72889f11366239c6818d7114160d345bf8b8109ea28ec5b98b8d12262cec4848beb1382303c5dd8b6f1b5e296c5718a13140223745a48a6d166a2df45668629028630cc602848d06822ebc2f94e519b7a28ac7288f1911ea30cc5be8ae1028e0d044f08865161d2dce4f88a0b069a2dfc5c089b311ce2cec4848beb1a0613d451d8bbb16de36bc4668d731a0a284c5b988dd14ae2d2459a8cdd16fa3bd43458acd19d12dce4f88aa11366239c505834d16fe2e0427a8a3b167624245f589c113a6303c5dd8a5b16de35cc50980b1140627f450089b11456343c3fa8b73154e038477d8b45192e) (q (ReplayFast.packedGroup 6 0x2e0427a8dc311de2cdc4f48ac714762e346b88b051d1e273407c8a7313c2294450981d710ca38fc7378c32980330044f889b31a0a32bc6b58a0b069a2dfc5c084f51b8623bc59b89e9158e28ec5c68d71160a3a3c4e680f914e627845988bbb10ea284c0058bfb173a26cc6e18c2d14252e766198b9d09fa22d2600c143180129ce505834d16fe2e0427a8a7314f22d2c197851917b2329a4f0cdc31a0a32bc6b589b314a221d44698a1319ba27842fb8b6293c327c44f08d05195e35ac505834d16fe2e0427a8dc311de2cdc5638a3b171a35c45828e8f07ce27a45988bbb199a26cc528887511a6284c66e8ad916fa13f46d78dc3136629445028a091426075c505834d15ce319c0328c330682101c6048e55128936be6d789f101f227344f389e3015a32dc4dd800f0b7a2e7c6a08cb318f936be6168c32995f26cc5098111150632bc6d788751ba22eec4d98a831b862944505834d16fe284c0eb8b6313f227c450989b31b5e27bc49c8a5710ea370c4778a0b069a2dfc5c084f51476237c56389c1185a30cc6108d33136a231c4ef49f996fa27e44f68ae711e6319a4f6cb6314ae284c6e189b31b5e30b461988751ba22eec6668a5114160d344f689e7172627e45738341080e2f4a657c9e1195e22fa4fcc9f116c628145048a131b8626cc6d789ef185a30cc43289f910ea23bc505834d16fe2e0427a8a3b11be2b1c4e08c211a662dbc6b98cc917160a846e88bbb19fe27f456e8dd515de3bc45f8894494af27c46d788751b8623bc505834d16fe2e0427a8a3b11be2b1c4e08a13136627bc6168c33184234cc6e88bbb199a33fc455816718122df41a08adc9b5f370c4d98a511426234c66e830316c526ce4f88dc31366282c1a68b7f170213d451d8b6f142636bc52b88d319ba0c0c5b14d0593e2370c4778ac71366282c1a68b7f170213d451d8b6f1ae6284c68289f11b86235c47788dd158e26cc505834d16fe2e0427a8a3b16de35cc6648a1314a230b46198f1513e228145048a131b8630b46198a5111de237c5638a0b069a2dfc5c084f51476075c4e489851ba230845dd8a0d158a2d946f68ab713e237b4505834d16fe2e0427a8a3b130a370c47788df158e27245098c2d186630845628b651ba22eec6668a5111ae02c40eb8a0313fe28043fc8a7f1c4a38dc7148cbd031a1a2c5648cdd13de26bc4648b4b15660854650821f072a2ec45888e0516f22bbc6254ab797d62adc0ad8b4d1c8629e44a28c9b14160d345bf8dc314262d246e98ec6993727bc1748c9b04c225ec7634f1597163c546068cdd16ca1a2c6088e250ff235b2682cdaf1a0a2cec6f08b491ba63a3c5dd8a0d16fa33346db89ab1812389c6fc4ec795ba2df26f6c9f114160d345bf8b8109ea28ec4c28dc311de237c56389c9142630b46198c21158a2d946e88bbb199a29440eb8ae711862d346b687f91bd92d36505834d16fe2e0427a8ab7169a3b1c6eb48c395ce284c6e18c2d186629440eb8a0b069a29e464d88c305d230246e989ee930b27244c28a131b8630b46198a5111ae23bc4ac895b10ea07ac66e868b1c4a2b343fc8aff0bf222b46938b111d1a30445ae4e8d999a370c505834d16fe284c5a48dd31d1a2df2713c9f11366282c1a68b7f170213d451d8b6f142630b46d78e27167530464f88ac718222d945988bbb138e2adc6e18a0b069a2dfc509899b1332050c5f1800b17622a5c43a8efb116b2d245be4df9915a30cc5888df892f725ec40080f911692f665ec8e6a9187284c0eb8a0b15ce07e464d88a71185370e4f889b314160d345bf8a131b863ad45aa8eb51b86282c1a68b7f170213d451d8a1302222d945988d6d17762df463b89f11b86282c1a68b7f16ca35b44d88a7f1d6a2cc45dd8b7d199a2e0427a8a3b16de28145048a13109e075c4ff8e3313de37ec0b18e2f0e8a2d446148ae706e228f465e8c09186625144f08a5d12ae1b9c6834c77971a31dc7454b5599fe35c45aa8ccb13de340c5298b5d1c662df2529ca5314160d345bf8a13109e075c4ff89fd0e8a29fc65e8c671dba38cc46a8dd311fa2b9c52f8b7d174e300c6048d931776255c57b8be9182e2afc50f49b193e23ad4505834d16fe2d945988bbb16fa370c6b68ac713662e0427a8a3b16de35cc5048a051b5e34144d88dbd14563a3c45c898314160d345bf8b8109ea28ec55489a516062dea45cc8b9171a377c4f88ac714160d345bf8b8109ea28ec5b78d73136622f45c68e011542341474789830d32270c5618b651426213c50189fd17622c740078cd913062b0c505834d16fe2e0427a8a3b140627f45398a7d171a2a846868b0299b3336465a8a6315662b345f48b4b034a364a6efcddf186e251275ac9f113663ad459d8bbb199a282c1a68b7f170213d451d8b6f1ae628ac5638d051d1e260c4e189b11b5e284c4fe841d1a6a374c6048d0f0fea2f2275ac9f11b862b1c50981d714160d3475a89f1158e282c1a68a1313fa2eec666898713e2282c1a68b7f1702370c5f58a7f09ea28ec5b78a051412284c427811113fe2d9451389f116ca2eec6668a0b069a2dfc5c08dc317d62b1c27a8a3b16de284c0eb89fd10ea294c46a8dd319ba302456c868b114637a453f8a0b069a2dfc5c084f5140a282450987e3109e270c34c841d130a34d44568b111bf230cc70e812718a2) (ReplayFast.packedGroup 3 0x9f111de370c46e8ac714160d345bf8a5110ea234c6b68b3f16ca3a3c5ef89ab13e223bc4d98dc314160d345bf8b81142628042fc88ad13ca2c4443a88d317d62d746668e271692374c492894916b6230c7768c32935723bc6e18a0b069a2dfc509887511a62d745a489ab16f929464778dc3136629446828a0b069a2dfc5c08a130222075c6e88d6b17d62a0c3fc8deb11a632f446389ee91a7370c4d98a5111a6284c66e87f90d1633a2477c9f11a0a370c4778ac714160d345bf8b8109ea28ec6578b8d166e35c45828e8f180227c44d98d05195e35ac505834d16fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000002000040080000000000000000440000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000002000040080000000000000000440000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b121 : plus l z d 121 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,46,58,66,77,102,106,175,186,205,243] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b51,b53,b87,b93,b102,b121]) rfl
