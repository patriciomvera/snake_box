import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70927023808609)) (leaf 58006419)) (.fork (leaf 141304224751841) (leaf 437737251523))) (.fork (.fork (leaf 4538837) (leaf 58384669)) (.fork (leaf 46734143692805) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 464584073995)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53823291506) (leaf 99513654517813))) (.fork (.fork (leaf 450892194535) (leaf 4235779)) (.fork (leaf 4522421) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 53025075)) (leaf 4210999)) (.fork (leaf 1247920940039705221736103870584) (leaf 87421577519247))) (.fork (.fork (leaf 42145980485) (leaf 68725718491165)) (.fork (leaf 473846227747) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 7129)) (leaf 4440493)) (.fork (leaf 68727597867061) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 53332690051161) (leaf 138004481728683)) (.fork (leaf 123705863938193) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 46734412161093)) (leaf 4325661)) (.fork (leaf 647) (leaf 4505999))) (.fork (.fork (leaf 107213323526147) (leaf 673482905652448238364382052360)) (.fork (leaf 51132727140365) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 112713163448397)) (leaf 53332287332425)) (.fork (leaf 464449839883) (leaf 452637237995))) (.fork (.fork (leaf 4407791) (leaf 132505178579089)) (.fork (leaf 70926621122649) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4268551)) (leaf 4407799)) (.fork (leaf 911196409186092210184164016208) (leaf 4358527))) (.fork (.fork (leaf 96214717030447) (leaf 53002939)) (.fork (leaf 69826572574767) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 112705378295877)) (leaf 136903762026697)) (.fork (leaf 458543538941) (leaf 66524816023605))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 112711552966797)) (.fork (leaf 4440531) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 123708011454617)) (leaf 35737953542169)) (.fork (leaf 444985893593) (leaf 51129237069837))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 435857973953)) (.fork (leaf 4243835) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 130304812884013)) (leaf 95115071070253)) (.fork (leaf 88521223381137) (leaf 226))) (.fork (.fork (leaf 4292987) (leaf 106113677893785)) (.fork (leaf 122606352326811) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1208304440598833875863278780520)) (leaf 128106595131529)) (.fork (leaf 50601672770) (leaf 4456937))) (.fork (.fork (leaf 62125695672337) (leaf 172)) (.fork (leaf 437603017411) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 980510172086854270676569718796)) (leaf 53582199)) (.fork (leaf 132505178595533) (leaf 96210421899279))) (.fork (.fork (leaf 67626206978075) (leaf 62128917192721)) (.fork (leaf 129208120270947) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 68727732084829)) (leaf 58384685)) (.fork (leaf 1134023806189555049689116655690) (leaf 55417431))) (.fork (.fork (leaf 132505178579145) (leaf 1124119076506712518494186946630)) (.fork (leaf 48933703852101) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1129071441495734758279226654792)) (leaf 871577492225609516479488393296)) (.fork (leaf 4309329) (leaf 467671458581))) (.fork (.fork (leaf 44964896879) (leaf 110512261177481)) (.fork (leaf 4407703) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 69827109511223)) (leaf 111610833232003)) (.fork (leaf 44535523123217) (leaf 440556167885))) (.fork (.fork (leaf 123708011454609) (leaf 44532435656717)) (.fork (leaf 114912858284177) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 54139323) (leaf 46440415236)) (.fork (leaf 101716972740661) (leaf 4342045))) (.fork (.fork (leaf 453979579121) (leaf 466194883345)) (.fork (leaf 911196408632676376074215096368) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4571575)) (leaf 62129454227497)) (.fork (leaf 673482905652448238364382035976) (leaf 470624609051))) (.fork (.fork (leaf 25840603766799) (leaf 4522389)) (.fork (leaf 58384761) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 54843921)) (leaf 4456953)) (.fork (leaf 31339638497305) (leaf 47782756376))) (.fork (.fork (leaf 122) (leaf 43085619283)) (.fork (leaf 434515632827) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 53332287234073)) (leaf 469282267927)) (.fork (leaf 140204578660475) (leaf 26941055115281))) (.fork (.fork (leaf 67627952005219) (leaf 57731139264581)) (.fork (leaf 455456154355) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 458677773053)) (leaf 455590388467)) (.fork (leaf 76425118900227) (leaf 54155709))) (.fork (.fork (leaf 4424177) (leaf 133)) (.fork (leaf 4587977) (leaf 70926084087889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1049843277800703140339202981928)) (leaf 4260161)) (.fork (leaf 106113677861009) (leaf 4243757))) (.fork (.fork (leaf 4227393) (leaf 62128917192781)) (.fork (leaf 1163737994057491022556762914902) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 141303419248833)) (leaf 85218258313243)) (.fork (leaf 129207986053219) (leaf 432904823479))) (.fork (.fork (leaf 70926889525313) (leaf 70927023825007)) (.fork (leaf 4301323) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 66524279119897)) (leaf 85214231765019)) (.fork (leaf 4407767) (leaf 55810695))) (.fork (.fork (leaf 70925010280529) (leaf 141304358969537)) (.fork (leaf 4309265) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 140204577906811)) (leaf 139104127393965)) (.fork (leaf 53959077) (leaf 123708011454623))) (.fork (.fork (leaf 4292909) (leaf 39192829977)) (.fork (leaf 40669405231) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 34636696870927)) (leaf 4530727)) (.fork (leaf 96214716899367) (leaf 4342033))) (.fork (.fork (leaf 132503030833321) (leaf 141304224751809)) (.fork (leaf 4325725) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4325727)) (leaf 18144022437905)) (.fork (leaf 136904298930329) (leaf 70926889607277))) (.fork (.fork (leaf 4538769) (leaf 46732801155093)) (.fork (leaf 139100905971885) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69823216607263)) (leaf 985462536780692576485103419406)) (.fork (leaf 53332689936415) (leaf 62127843418185))) (.fork (.fork (leaf 106115691307167) (leaf 4424117)) (.fork (leaf 106114751783085) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 473711993635)) (leaf 470758843163)) (.fork (leaf 58399683) (leaf 53689057392))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 106115288703145)) (.fork (leaf 1247920940039705215139034103928) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 23641312026627)) (leaf 4358525)) (.fork (leaf 64328477483107) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 440690401997)) (.fork (leaf 665) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1105924)) (leaf 54122937)) (.fork (leaf 52212482138) (leaf 26941189365801))) (.fork (.fork (leaf 4440533) (leaf 4555183)) (.fork (leaf 4505993) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 99509896421429)) (leaf 4596271)) (.fork (leaf 4235779) (leaf 123708011454621))) (.fork (.fork (leaf 59930162520133) (leaf 62128917192783)) (.fork (leaf 4210967) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 4522401) (leaf 732911280207620468745741565960)) (.fork (leaf 56908557) (leaf 4456895))) (.fork (.fork (leaf 53205321) (leaf 139105066262651)) (.fork (leaf 66526426865737) (leaf 1242968575382764907675556167798))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 15971647750865510403)) (leaf 4440573)) (.fork (leaf 4210971) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 62129454227529) (leaf 4309293)) (.fork (leaf 4497955) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 47380054034)) (leaf 129207851311203)) (.fork (leaf 25840603750407) (leaf 4407707))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 57731139051561)) (.fork (leaf 767577834835439090877182820374) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4260209)) (leaf 53330676293649)) (.fork (leaf 58384725) (leaf 12645390409731))) (.fork (.fork (leaf 435992208065) (leaf 132507191861423)) (.fork (leaf 69827243729007) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 70926889590881)) (leaf 118211393167559)) (.fork (leaf 4506031) (leaf 679))) (.fork (.fork (leaf 31339772813353) (leaf 4227345)) (.fork (leaf 68725718556749) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 137996964618331)) (leaf 120407194820635)) (.fork (leaf 55528894341157) (leaf 132506252353743))) (.fork (.fork (leaf 69826438094895) (leaf 113811198828687)) (.fork (leaf 48934106505241) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4571567)) (leaf 4210991)) (.fork (leaf 4243811) (leaf 69825498701903))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 141304224768245)) (.fork (leaf 99517413531813) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 43433863536647)) (leaf 96214716899343)) (.fork (leaf 141304358969569) (leaf 66527500509225))) (.fork (.fork (leaf 70927023808577) (leaf 88521357615255)) (.fork (leaf 86322065793051) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4489665)) (leaf 4227357)) (.fork (leaf 655) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 58384665) (leaf 1030033819615609698666218192928)) (.fork (leaf 124808194449539) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 577)) (leaf 439079592649)) (.fork (leaf 100617059377319) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 106113677910161) (leaf 57269049)) (.fork (leaf 55530505150469) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1158785629363652716749034913876)) (leaf 452368769771)) (.fork (leaf 53332555767837) (leaf 95115071168557))) (.fork (.fork (leaf 4391269) (leaf 136903761928345)) (.fork (leaf 35737416605737) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4366867)) (leaf 673482905652376172523805573128)) (.fork (leaf 14844279480323) (leaf 5014111))) (.fork (.fork (leaf 16079800114231795843) (leaf 18144022437911)) (.fork (leaf 1228113899115955198964373258352) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 30239724199943)) (leaf 4456945)) (.fork (leaf 62127843385361) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70926889590897)) (.fork (leaf 132505178546321) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4243781)) (leaf 4522491)) (.fork (leaf 4440475) (leaf 4555189))) (.fork (.fork (leaf 4489723) (leaf 43488321625)) (.fork (leaf 101716973658265) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 56515293)) (leaf 69823350956087)) (.fork (leaf 4588027) (leaf 48933972287513))) (.fork (.fork (leaf 4424109) (leaf 66528306044981)) (.fork (leaf 4456887) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 57629541)) (leaf 1030033819615609697566438064160)) (.fork (leaf 124805644050563) (leaf 4538829))) (.fork (.fork (leaf 4538779) (leaf 681)) (.fork (leaf 138004481663099) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522465)) (.fork (leaf 59928820162629) (leaf 56695539))) (.fork (.fork (leaf 4571573) (leaf 55530236715013)) (.fork (leaf 4309253) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 85221748859011)) (leaf 53332690018385)) (.fork (leaf 124802288099427) (leaf 136904298930389))) (.fork (.fork (leaf 35737953542185) (leaf 24740957888517)) (.fork (leaf 4555177) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 137997098901595)) (leaf 250)) (.fork (leaf 439213826761) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 95111044505613) (leaf 4424073)) (.fork (leaf 4309361) (leaf 88520954912905))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 62125695688749)) (leaf 851768033450251791294591041608)) (.fork (leaf 70926889607261) (leaf 120406925860891))) (.fork (.fork (leaf 4407727) (leaf 127008828055651)) (.fork (leaf 35737953558581) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 657)) (leaf 31339772813337)) (.fork (leaf 53331750035473) (leaf 4571565))) (.fork (.fork (leaf 57465681) (leaf 114912858316945)) (.fork (leaf 464718308107) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 72018481422339)) (leaf 4276521)) (.fork (leaf 575) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 54696447) (leaf 141304358985919)) (.fork (leaf 85214231748619) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 89619258433539)) (leaf 56138415)) (.fork (leaf 123709085556881) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 136901614280873) (leaf 4292959)) (.fork (leaf 62129453998121) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53762445)) (leaf 101717107974313)) (.fork (leaf 45636067449) (leaf 43354087511))) (.fork (.fork (leaf 25841275035655) (leaf 698225385127853240133640929290)) (.fork (leaf 792339658304644129070137081888) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473257)) (leaf 14844816416771)) (.fork (leaf 861672762837928402911926845516) (leaf 68725987057749))) (.fork (.fork (leaf 4276503) (leaf 4587979)) (.fork (leaf 52822711) (leaf 4555241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4522395)) (leaf 106114751766673)) (.fork (leaf 457201197817) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 99509627953203) (leaf 4506089)) (.fork (leaf 4276533) (leaf 4391277)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 110512261243017)) (leaf 112707257376845)) (.fork (leaf 4374813) (leaf 50467438656))) (.fork (.fork (leaf 138003407790235) (leaf 47245819920)) (.fork (leaf 54303183) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 124806046703747)) (leaf 931005867666333555936184696888)) (.fork (leaf 53008689) (leaf 141304358985967))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 5021748)) (.fork (leaf 4243763) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 585)) (leaf 67626341195803)) (.fork (leaf 85214097530891) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 44025258081)) (.fork (leaf 98) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 5021876)) (leaf 866625127531766708720460546126)) (.fork (leaf 127008828317795) (leaf 53328528777233))) (.fork (.fork (leaf 51809779796) (leaf 123705863905425)) (.fork (leaf 4440461) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 732911281978543932467369508872)) (leaf 4456865)) (.fork (leaf 631) (leaf 85218258280459))) (.fork (.fork (leaf 53017886822) (leaf 80823165411331)) (.fork (leaf 29140078370853) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 18144022454287)) (leaf 56892171)) (.fork (leaf 96214716899371) (leaf 51132995575837))) (.fork (.fork (leaf 129207851573347) (leaf 475322802985)) (.fork (leaf 55401045) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4301323)) (.fork (leaf 4424129) (leaf 4292929))) (.fork (.fork (leaf 4358513) (leaf 4456873)) (.fork (leaf 56171187) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4342041)) (leaf 4555181)) (.fork (leaf 62125695672361) (leaf 70925010083873))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 72018749874179)) (.fork (leaf 935920755438411884356153589818) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 29139004465157)) (leaf 42336097181701)) (.fork (leaf 1005271995260933923337441165334) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4424185) (leaf 693292364427729395758477246472)) (.fork (leaf 615) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 35736342732825)) (leaf 436126442177)) (.fork (leaf 1049843277800734667185862017064) (leaf 57252663))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 38655893521)) (.fork (leaf 1059748007188411278803332268172) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1262776220732490710621275799678)) (leaf 4473301)) (.fork (leaf 1228113899115946189564484649072) (leaf 460154348287))) (.fork (.fork (leaf 42682916941) (leaf 56498907)) (.fork (leaf 57645927) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 55040553)) (leaf 4440557)) (.fork (leaf 53795217) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4292893) (leaf 5218911)) (.fork (leaf 1223161534459014884902752075886) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1228113899115955198962762645616)) (leaf 4489727)) (.fork (leaf 29138736029701) (leaf 134702322327605))) (.fork (.fork (leaf 57056031) (leaf 58384695)) (.fork (leaf 53331750395977) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 693292363247137775041065943048)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 4260121))) (.fork (.fork (leaf 118211661586583) (leaf 18143888220177)) (.fork (leaf 132507057627309) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 47832447000599)) (leaf 89620063739907)) (.fork (leaf 136901614297269) (leaf 53614971))) (.fork (.fork (leaf 4276601) (leaf 442032743119)) (.fork (leaf 70926889607285) (leaf 21442020302851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 861672762837914890463374573596)) (leaf 140202833862815)) (.fork (leaf 44535388905489) (leaf 62129856700463))) (.fork (.fork (leaf 4506097) (leaf 35736342700049)) (.fork (leaf 4555201) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 141304224768237)) (leaf 4596271)) (.fork (leaf 132503030833297) (leaf 140204578791547))) (.fork (.fork (leaf 4571585) (leaf 68725987057741)) (.fork (leaf 66526426767385) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 106115557138605)) (leaf 138004616012003)) (.fork (leaf 99516339658901) (leaf 56335047))) (.fork (.fork (leaf 4309357) (leaf 742796666782183246296282071052)) (.fork (leaf 68727329169461) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53975463)) (leaf 1138976170883411369896696709196)) (.fork (leaf 931005867408065628105368862776) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 478410187567)) (.fork (leaf 54876693) (leaf 4342039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 48934106112023)) (leaf 130304007577645)) (.fork (leaf 140203907735727) (leaf 24740957921293))) (.fork (.fork (leaf 58384681) (leaf 15976151900248694787)) (.fork (leaf 136905372803273) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 87421711769627)) (leaf 671)) (.fork (leaf 58384693) (leaf 131404458745903))) (.fork (.fork (leaf 44535523156041) (leaf 53401953)) (.fork (leaf 457066963705) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 123705863938201)) (leaf 53942691)) (.fork (leaf 136905775308983) (leaf 29140078338053))) (.fork (.fork (leaf 4440523) (leaf 4342113)) (.fork (leaf 72019286728707) (leaf 802244385921482852506127581188)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 792339655980340863884071403552)) (.fork (leaf 4210975) (leaf 4489709))) (.fork (.fork (leaf 42334217707533) (leaf 4456897)) (.fork (leaf 57088803) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 649)) (leaf 1084509830362490931464203714614)) (.fork (leaf 106115691372719) (leaf 97318524526737))) (.fork (.fork (leaf 42817151055) (leaf 55433817)) (.fork (leaf 130) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 132506252353737)) (leaf 1049843277800734667185996464168)) (.fork (leaf 128106594902153) (leaf 132506252353681))) (.fork (.fork (leaf 4571561) (leaf 66524279119913)) (.fork (leaf 35736342732817) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 141304358904033)) (leaf 4456879)) (.fork (leaf 95115071037453) (leaf 4587991))) (.fork (.fork (leaf 39034206347267) (leaf 48185458718)) (.fork (leaf 635) (leaf 70926084202577)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 871577492225609516479219892256)) (leaf 25839664226311)) (.fork (leaf 138004481728715) (leaf 70926621139033))) (.fork (.fork (leaf 88521357598865) (leaf 54483429)) (.fork (leaf 1015176725534081272640691126410) (leaf 58384671))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 58384737)) (leaf 4588001)) (.fork (leaf 57662313) (leaf 4260119))) (.fork (.fork (leaf 4563499) (leaf 476799378221)) (.fork (leaf 70926889525345) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 99517815234611)) (leaf 132506789159081)) (.fork (leaf 4358441) (leaf 53328528793617))) (.fork (.fork (leaf 136905372803241) (leaf 4440517)) (.fork (leaf 141304358985975) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4456841)) (leaf 55958169)) (.fork (leaf 68727060930605) (leaf 4473271))) (.fork (.fork (leaf 43756789853) (leaf 26941189365777)) (.fork (leaf 80814775779332) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 841863304062557166928214392852)) (leaf 87421577486363)) (.fork (leaf 131405532717255) (leaf 132504104607917))) (.fork (.fork (leaf 4243837) (leaf 134702322065461)) (.fork (leaf 139103322218701) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4407755)) (leaf 123705863954577)) (.fork (leaf 4276505) (leaf 734096635537178628))) (.fork (.fork (leaf 67626072629275) (leaf 35737416605713)) (.fork (leaf 593) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 633)) (leaf 911196409186092209084383756336)) (.fork (leaf 4432411) (leaf 124808731320451))) (.fork (.fork (leaf 134702591025205) (leaf 4276579)) (.fork (leaf 5014110) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53331750412305)) (leaf 114912858317001)) (.fork (leaf 139103322218653) (leaf 476665144109))) (.fork (.fork (leaf 62127843418129) (leaf 69825498701855)) (.fork (leaf 4342105) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4243805)) (leaf 106114751766697)) (.fork (leaf 70927023611969) (leaf 43433863553039))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 871577492225609515379708264480)) (.fork (leaf 58384717) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4440501)) (leaf 51944013910)) (.fork (leaf 48051224604) (leaf 53188935))) (.fork (.fork (leaf 4325757) (leaf 136905641074869)) (.fork (leaf 35738356211759) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 54499815)) (leaf 53331750412365)) (.fork (leaf 95117218521101) (leaf 70926084087873))) (.fork (.fork (leaf 69827243728991) (leaf 757673105447744466510940487698)) (.fork (leaf 53778831) (leaf 1218209169838954549289179250796))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4465183)) (leaf 4571547)) (.fork (leaf 4489725) (leaf 472235418401))) (.fork (.fork (leaf 55530505183301) (leaf 124805778268291)) (.fork (leaf 4309317) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 4506029) (leaf 132505178595473)) (.fork (leaf 30238247673863) (leaf 4211043))) (.fork (.fork (leaf 53330676293661) (leaf 4522489)) (.fork (leaf 70926620958785) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 44535522664463)) (leaf 693292364427837485998026178568)) (.fork (leaf 461496689413) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 455724622579) (leaf 4268551)) (.fork (leaf 4424105) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4374849)) (leaf 55056939)) (.fork (leaf 641) (leaf 59930430972003))) (.fork (.fork (leaf 58384741) (leaf 55777923)) (.fork (leaf 139103053652125) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 88521357615247)) (leaf 822024830477183337389646970892)) (.fork (leaf 44) (leaf 141304224751857))) (.fork (.fork (leaf 53330676293657) (leaf 4489627)) (.fork (leaf 52883652708) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 85218258296859)) (leaf 118209782210711)) (.fork (leaf 141303956250817) (leaf 34638307647519))) (.fork (.fork (leaf 53565813) (leaf 140200551833775)) (.fork (leaf 99509627953173) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1247920940039705221737177874552)) (leaf 46843117578)) (.fork (leaf 4587981) (leaf 58384657))) (.fork (.fork (leaf 28039358603267) (leaf 54335955)) (.fork (leaf 4432411) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4276569)) (leaf 70926889394241)) (.fork (leaf 4325697) (leaf 123709890863261))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1158778375661147563935220793428)) (.fork (leaf 58186665) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 643)) (leaf 70927023743073)) (.fork (leaf 35737416622125) (leaf 54628696190))) (.fork (.fork (leaf 106115288719541) (leaf 66526963769417)) (.fork (leaf 56531679) (leaf 95110776004621)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 4456849)) (leaf 1129071441495734758279361364040)) (.fork (leaf 112711552868493) (leaf 4555249))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 57826173)) (.fork (leaf 134702322458677) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4563499)) (leaf 1138976170883411369896697167948)) (.fork (leaf 58203051) (leaf 463107498759))) (.fork (.fork (leaf 470893077275) (leaf 1064700371882249584611865968782)) (.fork (leaf 101716973494325) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 70927023824991)) (leaf 123709890928845)) (.fork (leaf 99509359501333) (leaf 4473299))) (.fork (.fork (leaf 49796268086) (leaf 56711925)) (.fork (leaf 68726792233005) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 46173003905)) (leaf 140200686117039)) (.fork (leaf 1079557465668652625655670014100) (leaf 54319569))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 117110136316053)) (.fork (leaf 57449295) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1030033818471898054197563752480)) (leaf 106113677910169)) (.fork (leaf 4473335) (leaf 66527500738633))) (.fork (.fork (leaf 120407060602907) (leaf 55990941)) (.fork (leaf 137997233119347) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 117110136348821)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99515801968661) (leaf 41743278143))) (.fork (.fork (leaf 4374829) (leaf 85221614641283)) (.fork (leaf 871577492225609516479488393248) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4260113)) (leaf 4505997)) (.fork (leaf 70927023825015) (leaf 141304358969585))) (.fork (.fork (leaf 96210421899303) (leaf 1228113899115955196763739390064)) (.fork (leaf 645) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53332555702301)) (leaf 99513654485013)) (.fork (leaf 58022805) (leaf 139104933028021))) (.fork (.fork (leaf 17044108140551) (leaf 96217938927759)) (.fork (leaf 940910596906454227163330347068) (leaf 55237185)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 54680061)) (.fork (leaf 88521223397517) (leaf 29139004497941))) (.fork (.fork (leaf 623) (leaf 95110776053773)) (.fork (leaf 105015105675311) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 30239724216359)) (leaf 639)) (.fork (leaf 70927023349823) (leaf 89619526868995))) (.fork (.fork (leaf 53598585) (leaf 41877512257)) (.fork (leaf 140204713140347) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 58384705)) (leaf 139105067163771)) (.fork (leaf 4588017) (leaf 58384719))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53746059)) (.fork (leaf 822053845287203943693542785036) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 86322064891931)) (leaf 4342043)) (.fork (leaf 117111747322053) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 141304224686273) (leaf 55024167)) (.fork (leaf 970605443289509498214958530568) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 33538661785629)) (leaf 970605442699177659059233914888)) (.fork (leaf 105015642808479) (leaf 4465183))) (.fork (.fork (leaf 132503030849709) (leaf 931005867666333557036501631032)) (.fork (leaf 46732801122309) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 97318389293101)) (leaf 114912724066449)) (.fork (leaf 4530727) (leaf 51272843340))) (.fork (.fork (leaf 4260137) (leaf 70927023808625)) (.fork (leaf 4506055) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 51129505521691)) (leaf 136901614280857)) (.fork (leaf 137997098901619) (leaf 112706183602245))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 42414448713)) (.fork (leaf 54494462076) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440525)) (leaf 653)) (.fork (leaf 69823216672815) (leaf 4538761))) (.fork (.fork (leaf 139104664330421) (leaf 62129722466349)) (.fork (leaf 4424161) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 58384767)) (leaf 125909315919971)) (.fork (leaf 583) (leaf 123709622395033))) (.fork (.fork (leaf 51407077454) (leaf 121506840682651)) (.fork (leaf 35736342749201) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 56875785)) (leaf 53332555767885)) (.fork (leaf 4522423) (leaf 4456929))) (.fork (.fork (leaf 136903762026649) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 437468783299)) (leaf 4456943)) (.fork (leaf 120406926319643) (leaf 116008879808643))) (.fork (.fork (leaf 112706183635021) (leaf 4358465)) (.fork (leaf 4407759) (leaf 61027123585067))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 58039191)) (leaf 62128917192777)) (.fork (leaf 53330676293663) (leaf 96210421866511))) (.fork (.fork (leaf 476933612333) (leaf 139103053717709)) (.fork (leaf 80823433846787) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 138003542139035)) (leaf 4358451)) (.fork (leaf 16079734143533146123) (leaf 42951385169))) (.fork (.fork (leaf 54663675) (leaf 35738221977645)) (.fork (leaf 95111849811981) (leaf 67627817787491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 121510330736797)) (leaf 629)) (.fork (leaf 137997233119323) (leaf 4334095))) (.fork (.fork (leaf 42334217805837) (leaf 472369652513)) (.fork (leaf 141302345244833) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 931005867666333557036501762104)) (leaf 473980461859)) (.fork (leaf 437334549187) (leaf 62129722662957))) (.fork (.fork (leaf 17043571204103) (leaf 18143888236557)) (.fork (leaf 827006209981051255601953816590) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 120406926254107)) (leaf 30238650343447)) (.fork (leaf 66527500738601) (leaf 38521659407))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4522493)) (.fork (leaf 24740152582149) (leaf 52642485)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 831958574674898568059919368264)) (.fork (leaf 48856629288) (leaf 127008962797667))) (.fork (.fork (leaf 469013799703) (leaf 58384765)) (.fork (leaf 45501833335) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b961a68a8a95c72a242f58a8a95c32a241788a8a95bf1d1c5454add951611dc5444adb95161a045444ad995120f1c5454ad7951602bc5444ad5951621e45444ad395160a5c5444ad1951622ac5444acf951608941234acd951619cc1234945928a2a2a565ca8b046e2a22564c3cf15152b1e05a8a8a958b220c5454ac38b322a2a560c2a315152afe37b8a8a957b17240d24abb9522043a53dca7b14ee230401984bf04ee0a0410b815f0ba62a0a550caa1153611cc39e886d0152134444f8a86952b0d1c54a81bc9573068c52181ff03792ade5218ab58f0a1f840de4ab194ee23044d0899d042e057c2e98a8095672a6c496892b124a2acc4958925155208ec4ef89e31562152a559c88513c2279c11d854b0bc602a2558caa50bc607e4557c86d155b134444f4aab91a624ac49283bb0a7200bc5514aa995360ba405486710bc613442a5889f13d22a9e0fc8aa590822a9447888f30f82109c03783ec954b29d43bf80d70d5201bc3e088f7084d2a8e11d89df0a952a862c78a9b838e2a7e38981f910822a7454f88f311ee2a6a54fca9f04ba18ec38982bf03f2221403789c5084d2a7e06b83ed0efe29d447887c1137e270421388850ac20afc31d4a9d91ea23e454dc8b914ea1f0454cc6a90efd2a5e13b834107852a5622486b09527077434e4a9187760ba40788657117613dc05e882301a21dc2547c7850a2a1f843588a38951b0e242134a39868e28e40de4a89907a2a22545c55d151319541cd4a87950e247c493823b13c22212543c54b13be279c11d892111092a161d789990ccd2a0e4cd899f15030ebc52b866694ff0a044cd87a314b20eba53ec1bd147e1e8a53dc85f14f31fec53bc8c105b129d62e484f094e71cb42464a718ffa1232537c52d091929b632e848c94d70eac2464a69806e1232533c893091929962d2848c94c7079c2464a61891a0dd40c44a5f891a09240c44a5d891a1a4c0c44a5b891a1d940c44a59891a123c0c44a57891a0c3c0c44a5589d21542529c3630aa129460248550949f1a442e0848c949b1a44165848c94971a4438f848c94931a44229848c948f1a4424283dc948b1a440be83dc94871a442a683dc94831a4411e83dc947f1a441e883dc947b1a4405d83dc94771a4415483dc94731a4437f83dc946f12340ce80c2946b123418f80c29467123400a80c29463123446f80c2945f1a4434d830a945b1a441f2830a94571a44065830a94531a443b7830a944f214c2a84a2585261542511c6eb0aa1288620e8550943f04642a84a1d8f62154250dc4db0aa128660e78550942f182c2a84a1586b21542509c0450aa128461a18550941f154401a8246941b1544448824694171544219824694130c2c0478690940f0c2c42e8690940b0c2c2bd869094070c2c13a86909403190406149ff8722030a4fec073018527ee42380c293f3159406149f78bde030a4fac2f7018527ce3a880c293e30f2c06149ef818621fc3b149ed81860a7c3b149eb818610943b149e981861ef43b149e7818613ac3b149e58186075c3b149e381860d943b149e18186012c3b149df818622cc3b149dd81861a7c18549db8186033c18549d981861dd418549d78bc215424eac2e70aa1274e39d855093a30c2c23880c2939f0c2c40680c2939b0c2c29b80c293970c2c090800093930c2c2718000938f0c2c3078000938b0c2c1af800093870c2c456800093830c2c2de8000937f0c2c1648000937b06ec0c449bb868a06224dcc897031126de2d48188936b0adc0c449b380ca06224d8c831031126be1268188935b1a640c449ab87c606224d4c18911d212324d3c1890bf212324d2c3030311268e0c48825091926860c4823f0919267e0c483d7091926760c4888d0919266e0c482af091926660c487050919265e0c4871507b926560c4814907b9264e0c487df07b926461cb8246931f01ec123498d8ade091a4c5c26b048d262635f8246930f05e41ee49858a920f724c1c23907b9260634383dc92ff0f74277869092fb076c1ee497b87ba083434849798312046c3b1497783121ecc3b14975831213743b14973831207443b14971919e091a4b7c151048d25b63f3824692d7146c12349698406091a4b3c649048d25961ca824692c7213412349618ad6091a4afc267048d257635c824692b7091c031855092b3091c417855092af154c1234955848e092c2a84953848e1a542a84951848e0f7c2a8494f848e031c2a8494d848e1d9c2a8494b848e12442a84949848e06342a84947848e17dc2a84945877a091a4a1c8190ec525060588762927f21f43b1493d8c221d8a49dc8af0ec524e62df8762926f1d8c32680c2926b1d8c03c80c292671d8c42780c2926315b43b1492f8ec61af4061492d8ec60394061492b8ec612a406149298ec60cb406149278ec6008c06149258ec6231c06149238ec60b7406149218ec61cc4061491f8ec611a4061491d8ec6049c000491b8ec61efc00049198ec613b40004917848e0aec2a84915827e091a489c7d9048d24462868246921f07cc123490d8c66091a485c37f048d242600088390ec5241e00082550ec524160a5800092071f8c00049018c8a000247fc01d000123f60008799061523ee0008707061523e600087cd061523de0008503061523d60008373061523ce0008061061523c6000882d0615) (ReplayFast.packedGroup 6 0x2fb417f4a8396962a0a5bbc327014128be52f8a2f1332266c333828116ee2fde1a0821704ed28e637a8a39103d28be5fb8a2e98772c0c4754a8588020e9c295872b150930e65388516986f18240ff4c358ca603a2619c27900122692618c78508f92a0e38686dc9837016c60d4c23983e0f0c1ab84d910ea1e8c611828094ef085c53b8b77150530be3f980f0985b290c1f98a7f037930ae4be89a50b3613f40c84c2988f2064a60dca13162615142558c1b0085309e28f86c303dd2fce5f987a2984b1dc4350848697a3026c1d78a770af929f61ab88750bce23641e18a7c98130cfc02b4a39948e2ae43d18a391332266c60f8c0907860ae426c8bd098172adc23e4a398dea207c55c84631472302c5fd82b917a32adc5e84c0994be298433382810f461cac30483a71811308e46c8a5d18431004333872b074d307e231821704ee0d041404c1d882e283c0884bc5892a2f125e1c181178529ee53d853e954308445504a7f94fe112260dcba104852e0e51e8a4317052a062318a80980b30143cb4c1990ea23641404c0d981a22c260bc0bf000610642fd4c1584a213243184ba3966a295459e879d174609ec609c3050985304620c8002981f2da42ed89b9035d30361e48bbf1051302e52d8a61075e0a043d1852b0c12302620088d910e92a5653f8a3d14862a52603c73507653016333872b0cb5300e40f846b054212b42e1808098032d744ee4b7b87d2148c0e14bf7933e296c52f8a61075e199c5fb87a294731bd440f897b1472267c547847d11020ae452d8a5f14c20ebc33387a30e56182432d88750f2e1d0251cc1a30c8607fc06e8a38951f2ffc20085e70786118c4bd8a8f16f629f626c8a7c97ff118c1d3852b0e562a0a5fec40115030e9c295872b15012c265ab86149637189450c8b3517361f9426a887b067a1304202879d163627364e68b0897f72dec1404bf98cf61b62517ca2f05012f962eb8be497ef2ddc26c852b078610042f34bf58c12190a5f9c3c309b12e9e5508211117613dc5d380bc974b2e944114bf1966a1e7254ecb1315392f2653d853f17912fbe193826897db04b402c87f295172d2c5454a89910222d2545c3850c722a2c08e8a8894ff29fc53d822a97d710543444bdf813e1cd45ef878e97d3175c3344be78a3e0ff25f2c21d00cd2f8e1a08a7901352f8640b86e697bf147c3f783fd027a175c5ee821d049e019a5eec895163a169a5edc3d3025a01625ecc327029928be52d8a61075e2a5e3d18a77152e13624eec9dd145e28d40c74b1b96322c6c5084bd781ba207a5eac82317a7195c05e84f711752f4623e8880979f1ac423e4a7f839a045c53f83c2979b053419382fc979706d45084bc986ae136453f867a9497292c1914bc796de0fc25e2c54f178722240ef85cb073a2a8251dc8b90f8129f653f83c3039a29f414084490d6225ec1a38a3b0f452f063c78734977f11e40c54bbd860a1eb25ddc41902252ee60218a0f02fd2ede5898184976b18d409581009767082c5d8c771032e1a843ac4aa9934e0dda4a5c7831296098254dca9b1552178c44289e70a9524fe0ab893f04112ebe5c38884975b195c3b888bb1757034427b8823017926fe4df842697531344338823a974f208c5d2c0d10ee12e3e5c788ec97472d7c12787b5161a04e25ccc30d173205fa5d0cb970f592e7e4b58b41071608225cec31302561f0a5cdcb6f0fca15144514a9d965a1d7a546c8fb151a2a72543c2e90b660d44268886d0ce2178c5434b99902e06625cbc30511d92e56367886e97270c9c1cf4b918d9e06e25c7c305001d2e36476830511c92abe48f89210a9622142f18aae971721b42684b8981e20ba454d86710bc613442a58927138622145528b87913e07e2550c4b9154207e45c2c9c3138e2a925c1c347037a1f8406e4a7f8f46296452e8a7f16ee199c4cc899f170129fe2f38401042e14ac13b834114fd2e061d7828114ee2dfe13b834096fb2ddc3334b7b842e09dc1a083c306ae136443a87a311b229645bcc4010a560eba5bbc8c10ba529de53b815e94f329e40484a9b81522a6a54fc7ab153d2dd6043885696e715d41364b718d8a0ffa5b7c0eb0f212db625981b096d70ce40154b69919a17725b3c2e50e712d96237816a96c7202c29a4b61844219b25afc3b701492d76433858896b70a1c36f4b59881e042a5abc34b00752d5644d85ae96a70af43874b51887e05025a7c7db0a1d2d360fb863696970e0c0364b4981aa1dea5a3c31b00212d1646e85e896870bbc3a24b41902a150a59fc22d0cfd2cf60b78a88967714ec5444b398cee2a2259bc5c90c592cd654483990aa12cce54480830aa1289e5138a88966312bc5444b2f835a2a22596c33515112cae0138a88965317645444b2785c62a22592c73715112c8e2368a889643059c5444b1f84ae2a2258eca890d462a2a58dca8907ce2a2a58cca890ef22a2a58bca8903362a2a58aca89062e2a2a589ca89074a1542588c5c900d12c3e41b8a88961b155c5444b0b84a62a22584c5c911a12c1e2e484ce960b17241a74b0386a62a2a580c03f15152bfe2da8a8a95fb0b045454afb951600b4123497192e22a2a57cca8b0bbe091a57bc86915152bd62c58a8a95e70a245454af18dc22a2a577c41115152bb60868a8a95d71e9c5454ae9899a2a2a573c1c51515)) (q (ReplayFast.packedGroup 6 0x2bb402a83ef07162a8a549cc990a161dc4350848707a604b402c87d70d3a2be42ff876102662a4c0fc8a09140a324c5b98c57156e2f2436c8aed190d315e17f8aa10fe622ec07884f7150e02f43ee8759151a221444f84d1082a320c1b68055169a2b6c5708aef15ca2aa4344819716ca0a6407b840b01420a6c1b7818318ae2dac24d8b5b0116015c3d481ee95630ae44ce89a315622acc1408a9704ee03c41a087f30cf60bfc36c894515da22f42048b8292772adc4d4893a932b32642858a5f021e1dc4350848707a604b402c85270d922aac15c810f07760ba40788c990a16272c1288a1514261dc454886a10c621f5c24384c90d3a0f4c04f812d0e6a01643c787f305fe2bb44ac8a130266194c45a888108fa286455b8bc9190e1b62645cc9913522204548847d0fae2adc34e8bc90db206a449dcc6f15292a4e52e87a31932142c4e582511386271c55289c9142a284c50c8a1712b2297c5ba826514ee223c18485ff192616743b88c770d42043c24383bb15220f4c17486310fae04b407884c90d3a016404f8af90a4e1fcc39a86c905fe1e3c4698aab005e2bb432985390572015454988b5128222042a5847d13be2adc53e823b1792136449d86d9078629e404d8c8b132a2bf46254a77939609444e189c7154a272463e8a3914ee29743d18bff183e297c4d48c7f156e308c4cd8a8e98ff11f415c8a3918fe22d409486fd0ca609e41d4878f0df610b439a809f1396094426486310ee2319c5d38bc50d3a0bfc1be8aed128a2ab445e8609180625f253bc8b50b3a194c63b878f021e1cd404f84c90c622a4263ecbff0502272c12889c314ba325c63e86310802132446c809f10ea1cd455c878f103e194c5d5c6f51169300e33d84090db12ffe4e5825114be29744bd89a317fe1e8c15c877108022f142f3837d07860d2426c85871706300a649c88f1396094450a8a1312b2324c3b08a1912b229744d48ab714fa2f243d186d909b20f0c53c809b19162eac50c8ab717921b646458a15142625640b08219152a2b3c6378afb14ee2ad455b899d134231ba5d5c6ad13122a52649c47d1926272c128859706ce147c1fe85d70cd2041c2858a5f138e27245d5888513862a940fc889f09a2223c0998a15142628644ac8c85139609442cb83670a3e0ff42eb8669020e142c4e189c7154a07e44e48bab110a227c268888f142a284c4ac8bc101320bfc3b88c89174e1a843eb84870d3a0f4c57c8055025a0fbc1c58059185e318a5e0c9cb04a2165c1b3851f07fa175c3348107138e2eac3b0888f026628545098a1912b22f044a9894f0a16270c4e38aa503f22724442889f09a2223c099877119121a8424383d3025a016445e82ff174e1fcc3eb80f10d3a2a4c02a894119012f0635681610432322464682ff191e2e9a642c6d917921dc464486a1090e0f4c0968059190a272c12886570fe622ec17f84f7128a02f445e882304fe03445c18631103e132437a8bc0990b03c46424c938136324c45a86530f1e1cd404f84c90c62325263fc9cb04a231fc64a4c999396094455a8107133a268c3348a970bae2adc63a4c959386271c55281f91392272c1288bab110a227c2688a5f0ee232544e582511386321264bcab30ee232565ea80f09927297c52e86f51102207c15c8ab913462ac443a82810afa2362642cab30572220445a86530f1e1cd404f84c918ce18c434e8ba7190a0bfa648c6530f1d323e3eb869d15f22a4a646c94503c1265654b8993132a322445f4a77911e04cc64481e105fe29dc5494c8b8f422a52644caf515e20bfc34e8a778fae2e9a53cca790afa0d0453b8280990f251445e84091529321657c8aed00aa320e1f78c818716318a5f1cbe3050131fe318888109922f0645a809f0ca62f025d5ca5f1242249c4968a8d0ee20ae43ee88810b6622d4268865318c61e3c07887350cae027c5d54ab9957218243d14c7d933a26845404c7b880e2b642c14c5b9692316a63cc9231252318c0788657117613dc05e882301a21dc263bc03d088605145468351110931d61fe847d0a3e165c1b34c7391022adc23e4c7181ae0fb43bf87c111e229d2637c97b18db2fec54b8b7c956b272c5218c2d04a20be408386690bae0ff428f83670b2e0f3423e82b914c22ad2635cbff183d31a631f836898cf272c54d825118cb13240f84bdb97b6149a631c2e910da19c42f18aa29757132445d863117552dfe4d18ab116fe0a02556c9cb1572094440f83490542161c2e1846b010212b24f6c9ef13da27ac4f282e9150e2abc3ee823b151a19c4556888498c3017456d872698bf2d0408486ab0e452f560688bd495372f143b84b8981e22a1c3ee89c3138e27245468b89126a2a6a62ec90d0ac61c8a62dc71115393166028874f0a2d315e1ec8b17104d31465a78af918a1315636a85550205314e5b78a530466212c4514c518f022bbc2794c4f968225842658156989b1f5c34e4c4b96ea212c554898b0db1312610b857c988f28545a78a2711ca1eb424086b3114531165a78a27067e1202621c3050eb92a5e52b8a5d075e2a5c1404c4186d218fc1534bbd977a1d7261fcbbb00152ed65da8b1e987b1ed458683070bfa000c186829b10f608bc40b80c903721c840598bdd00fe07545ae816313b928be611899917f5298653087a309b228bc1e14bed87a6) (q (ReplayFast.packedGroup 6 0x16041798ab29263160410289309a8316043dc4d3f8b020de269ec581088134ee2c084a49a73141c18889a49a6f141c152897c9a6b141c0098ade9a67141c0f58aa89a63141c3db8a7c9a5f141c3c38abc9a5b141c46d4d2b8a0e20d2694c68904460a32693c68907761052633c8850b3a0d440a249bf910a167463389be9a4b1b3c3e78a629a471b3c41d8b1e9a431b3c2608a109a3f1b3c11a89f09a3b1b3c1f04d1b8d9e05ca68cc6cf0b55345e4778c8a9a2b1c2c5544d1382762aa2688c5ff1551343e0c889a49a1b0acc56f4d0b83d2255a684c43112ad341e00b8ab29a0b1f2c5594d03824629f2680c42114f933fe3788a7c99fb139453e4cfb8a0229f267cc7e9126133de227893099eb017c55e49d989462762679c13514c533c615a8a6299df10d45314ced8ab22c7a675c381163d33a63cd8a1099cf05d44f84ce58a8e27c2671c81d13e133863a0887499bf068c40f4cdd8e6a027a66dc0f105d133661dd810e954322ec5504a9988862a6266bc7dd15330e2454c4bb596be2ed409c4c1b9692306a623cb6f188d2ee627d8a2516822dbc2a28089177133564548b6f14a61c0c6234c55968a315262ecb4118b924fe5a0893e98e72dbc6394c0996d2302261dcb5f1875334e5af800499a32dbc4514ccf96de181a666cb6f0b6d332e5b7835499932da402b4cc7968a218a662cb470bc9330e4ad87ba99832d6c27f4cbf96c6113265ecb410e4532ee5a3847499732d8400f4b4b96961e9265bcb450da932d65b9845c99672d7c21b4cb196e61a32657cb5f027132b65b0832899572d540ea4ca996aa139a653cb73117d32965a5814299472dcc05f4ca1968e235a64fcb69119532765a2810299372da40d74c9596d212c2640cb69066d253e5b982d292a72dcc2e74c6396aa01f2617cae30e7d2f065ac83be990b2dbc06d4c0396de126a547cb690bb5308e5b4802898ff2d041044c4b96de1ab24bfc97f0ead2e0e5a087f0956724d43a44c5796821152649cb410a412a8e5a08156991726a43694aab96de010a549cb4102fd27664d488c295032be45404a87969e2a1a644cab5191129f64b88a7c991b2d246464a9d96922a725eecb5f17b92c464ec8b10957b2b3455e4aa995f62aa2630cb7318c131ee5a28c7a92972dbc4a54c5b943a316a4f6c9ed06d524ee5b782c2956304f43f7878e990720841c74a81969e015410784f2955b2dac3604ab796961b72637cb4b08152f565ea8631099231ba616cc2d05f2165c1e6847d0572298455b4a39860a19aa60fc79312be3142638c43b0f1e185c3294a3b81b2038408148f796b203ca4dfc56104ba0fb44df88f711e628ea4dfc9bf18e12f165e2877097ab1dc45ea89ee94ef170c53cc08111fb12b45c3c46b1537161c53aca7506fa2a6a53ac34913960942635c5e718d6100254cca9914e931e66438c7909a1321e6438b8711fa23cc54a4c8791f627b44424a9591722a92637c9cb04a127b64f68c6f01861fac1854c6f98de1d8c39980c298df0004402830a93db27b463780010a660c2a637c76305be030a4f6c0c302aa0c2a553c95d169225144078ae709f12fae5b98240974f2dac4284a919386271c55281f91392221444f8a0515222e9c20a82ff153a1a22557c9a3134226746364a8d91ea23cc2e28279040a24c2543caf901da257c0ee4b8981e20ba41dd810f17120ba41dd810f150e1f744e189c713922a344e389c3154a07e44e48921110a227c1748aaf0776135c5f54a8d954a2a34442823b03f2227c2c88bea93df03c417483bb021e27bc4e189ed154d31d61b083f0956b272c1288ab5020e26744d0866918ea2adc6378a9498eb31d42eb49dd940a280c0d58b2f09152f0e0688bc296bb2d743b489dc94fb24cc0e94bc9946228dc3724c73931617543d0849a98cf227c2884c7790c218a44ab4c9989fa10b24cac42d09fa1bf263eca151426286450b895914be29744d487a318fa271c509899519321dc40688823017a13dc45d8657174e03c417f8a8718ee1f745464c779386271c55281f91392221444f8c991522105450a8133111e265463b869d14be325c15c8a5d0f4628245028a13143225643b88c6701a2027c5e187350f1e194c45a888118e611f45e484d914fa1b641e18c8714f22b8457a8ae715e6026c0cb86890b8e03dc20583b510f608d43d7887313e131f65ff8c7d14ee0a0460f82b9147222d4329878f0e6a027c54d8c6706fa1a74556860910ea19ec46c86d9080206a45404c77942e27244e389c3154a31dc2ce81f9142a284c4ac8af90ee22e9c06882ff1046251457680bd09ee22ec32b80f1150e1f745468885113e134464184f3012e13e255cc90b0c3532664e181331932142c4e58251142a284c50c895914be297431887d709921a7404f87350f1e194c45a86f5103e1dc455c86a1090e0f4c09680591562272c12886310992027c39a878f0ca622d450a8c990fae1a7450c888108fa2adc5e486d9127606a450c89cb04a218c4264809f0e6a1e3c32988b5110211f455b8bc90db224ec4c58c2d05f20f341b3851f0d8625645098a15111e285c4e489c713862a945b4899518ee16745498c990a16272c12886310992027c39a878f0ca622d43b886a1090e0f4c09680590a4e1b2446987d70d3a2be452f83bb155614e4174802f057203c464587f305fe) (ReplayFast.packedGroup 6 0x28245018b0b10e63634376859311fa2a6c59d811f176a04241278c070e52324a71dce171b6a04240b68ab9197938d60848cbd12aa34cc5808d429c732de40848cbd122e243c4858a9b19ae295471c8e0318d6291c5f98e0f1832118c6248b331406281c5a08b2f1846284c71a4e399c2e38de0b68db49c6b34847164e33959a31da718c9c31a5a04244938e2f192632f45608ac3121e335c6e18177014631ea717c927197a331c485817719ad38b650289c310d617f4715cdab16ae0a2c5834dc1966e2e5c6744c239616380c6358a4717e6383c60c846318922ccc5048a031a5a295c4d38b391842348c2fe8b3717f221cc6c685d10ab6308c64f80c51b82243c0848b829c53348c2448bea9bc7336c5c583ef0716378a713c961111e189c712ccbd0ffe36e2711c3ef071638866cb8ba89c3f33644698d97123e2f126d2c8f511f222e46d24a77975629dc6488cdd17a938763d08dd69c37223c4c88593088a344456d8dba9c3315045544e17974a2a82616c597185a2abc6054e159412281407b8c6e9c270cac6884e1188be300a542c4631509383e5218a3d12f638366c88bd69c172de44cf8b7c9c0f38046c68d8f155e2a226c7ca4314fe363a4f0cdf913c2381c5f64e09948e2fcc5d28c6b1542381e0998aa69c0b336c6f3cba517a5321e4e18c871bce23d447c8da49b1b36345218d90952f291c54b8bf300422f8a701ccdf1486291c61b4e0193862eac53b8c91192e33746fb4d15911e118c6af8b791892008457e8d149bff290c5238cdf186e27864f089a3183137f66f688d3125a24ac4928de71bf7349c6cd89df1b2d32564b989751936180c64a4df9925a37946f34df7939630526fac9c5170137ce4928ded125a24ac6cb8ba91bcd37c64d0899d1bdf31245e889c594ae2df26f3c9c91bcd27066f28bd3174a2ad462649bf937e27042ce85b3028927064e089c5154937b63648bdb1bd72ad42858c249bd324b44928ab5170a142c6338c25178a2f6c36488d29bcf2ebc5c24de5971624ac4928cdb1bc727746cc4de1965236aa4eec9df17512c4e497892d0c3527864d0899d08c62ff24f1c9e313c22ebc54a4b5f8d9224ac6cb8cd9125a319c5c24b1b934e294458d4c3d96aa2d7c61e4c0d96aa2c4c6064a9980a6109c3e088850b3a088c3718601153131462898b4112d631446208722982f2dcc5978b390fca287c0d58c1713b9377e5b78c1a99af014c21387c1110a0d4466b4ddd80a6109c3e0859d007a2a625a7caf9169e0cec2794b9f921a2e7a5cdca5114322e6a568cad110aa137c2dd4ddb95a2160402385ba9bb32b44283835d0b752fc64d386cf080a2fc2661ca490d9e108c661497f959e06544bf4dd7959e061c4bf4dd5934e03f45f84dd3934e09ec5f84dd1934e02545f84dcf934e15fc5f84c2f806230ba6e6ca490de6330a629c7031432314a5ccca1d16922cbc4ea8b13168216c4217878b1732090a5d1c9a70abe2e8a4edc9db16860a0a6e5cb7102b937264a28b490c45371e4a28b49117937165a880cc92f32d443b94b0992f22c226e1c97316ca1d0a6e0c97316ca204a6dfc97316ca0bb25b3cb6712ea10f248dcb4312361db26decaf9169e18726ddcaf9169e01526dccaf9169e0db26dbc945169222f26dac945169213e26d9caf9169e07726d8caf9169e13ca5a9cb710ff128ae5158b530a6136be5a78a27090136b65a681d894972db452549cf967e273c22c4dab96262d243af4bb796922eda5abcb491626122a516ca2d16ae28dc3414da9945a2d5c51b8230939b245c20c84b71399369e48b849301de27326d2c053084e1f042d98cd69b47245c367833d13992c46565850916212cde5a48a1f13b928a65a88a29166d36864ad863f02a6193a6cfc95b0e3a193a5e1c7711786065a550c2ff154202f427b4d9d832e1ddc3ac4d9b84761a2429c8414953f08ec3448671153d2f1611d8539021d2fde5fb8280970f0d1c01c86b10ea52f3e5e7834697af2f5c1a34a79857210ec53c888100992a2654482b894ef29dc15082b891fb23f4103813c986b07bc61a8b8698cb094434e8c6517892fa61288be9020d36662a580f10bc5365e017854a980b30141d74c499892026a6cac617087529d6317806714ea23241d94d938c5e232404f4a9b95360b843174c0780ce301c53a4c378f4630dc0de4a7b8f461b6453d84d897eb2fd43d14d918fc206f253fca7f0379363e01c83f30be1363601c87850ea5255e31f850512ad2af631f83f51579362e31f82b09b1318fc1bd4d878c7e0e326c2c63f0081360e31f870095bf13f418e8ade9b0313f406f8abc9aff13f40f14d7d89fa229a6bdc4fd043535e627e81ec94c704ac3848a62942304ac2018a109aef04ac3f64d75825616e26b9c41901f628426b8c4190a3935be20c832e9adb10641624d6b883218826b4c41907712c7e182806b163d359e18282d69acb0c1434b4d63860a029a6b0c0b9026e255a53ec0b9053a29f26afc0b9110d322e42a86611915269642a876b134925f642a80b712f9357642a87d112ad2aa642a84391551356e42a81fc9ab321542cf4d5790aa0aaa6aac49303ea2c7a6a9c4930d9a28424f8c49308f627c26a8c4931011353e24988a49a9b0c9c34289f09a970c9c2304d49864e06826a3c3271035351619383b09a87160437d897c9567)))) (q (q (ReplayFast.packedGroup 6 0x2dd41fd893b035637ba67fcd5919fd3ba62a0891515b62b6470cce1919fd35765fe896d15f235646ad8ed91b72321456b879f1ab93b9e5778db09dcb10247064ee38cfa2b1c6984ee190961f945424edf90961f947264edd971e36aa5fec46303521cbc5fe4d338b2634ca76dc88f1b7636e456d8af101da34446f74ed988c625b46dd8a8103522ff276bc1a90e5e30ca752caf90c4e223c5c187ff0da23a9276ac2631abd3b4e5fb82db094e37d2768c96515da2a02767cbf7029e01dc72d4ecd97ee15a428c8e5a9d971a945be4ec98d4a327a763cabf19f53b1659c8bf09d871b6c5c14ec18b2626444628ec09d7f3afc5fb4ec195fa344275acafd1d693afe13282011cb53af675e8bf69d473a8c5d84e89922a3a2275ec7e51096396a75dcaed1d7338ec04b8db09d6f1e845224eb58baa344261dc82118753ace3b08133178e08646e44eb183562d5a757ccdd16b61c946138ead8db6324a755cdb10ffe32f2754c90f042631fa753c46519093a966d88ad71a113a8e5538bec9d43258474fc10919793a76056898b1a213a6e35d8bf89d332bf465a4e9788ce0cac7264e9580ee053c1638bd09d27257c5778dba9d232e846664e8f8112309a746cc4519413a2e5298d7e9d132b1c33e8cfa9937132c62e497592ea25cc64d4b8d957e395a614cc291b5d2a5650a82c7035636bc5c68a949d0f2b044898a409d0b05dc63d4e83999a2e8454a4e8196ca125c67d8ac7156139fe08a8df2973302245cc4e7d913a306a73dc72f1cf306a47264a11942219d273bcd59124a2afc5778d311b762a044d789a49ceb2abc5308a889ce733745448c9098af184c6424c939926252462b4e7199ba32445448e6f94b6297c5424e6d92be39ae0768db89cc715047314be197c2339a734c1ab1779399e6298d929ccb0f14581cb031a21398e55f891519f539864c88d109cbf36ec4b28c2517d939564478a5f14b6393c72a4e5d94be296c5fb8e5b9cb62e025e8cbd11892396e4cc8b7c9cb3234c6cd8d27123e365a72bc91510ee33ea72ace5512be36e272ace4f111e257c0768dbb16fa2b6c56c8b791ca702b467d89551a2139464af87931b71393e25382db1c9b2df45bc4e4b8266326472286fd1b7539263098bc69c8f04246494e4588c6129c16d8bfc9a732fc42448ca291f7319c47a88f911f63772713cac1148138c64bd8a7f170d308e4bd8a4594fe2f3a61bc96102122e0a520c48319e9337e66f8a41148a30da537ccc7194f35ec37e4a95842a2d5a4f3cdf917a62ec455a850a93d337b4469892d1256249454f8d9713d2279c4ef8a951b362eba4ddcb2f16ad34ee31389611a121b445514ca591aa32924f1c4571b5d2a7e69389e3153d345619d8db2977b328c5de893a93bb336c6438b8b1a4e366442189dc928f28642a28aaa9aff15146684e39980e32442cb8a8906ce2f545f38be49c8330546328e41190d38d61678ab69b3f2ddc55b4e3395da36d2721c55b190137965168c1c9abf2bbc64e4e4198f22be45ea89c91716390444782a708521bf46af846318d631a46968abb174a2f4c66d8de51bc629dc5238bf318162a247218921123e24346cc8b9f1c6624344998c911c06291c5f98e0f1832281c5a0821301ea056c3fb8c07186a2fe46c68d9f1322006c24e8b791a622c6c563877d11f9367e4998d9f033e34c456e8abf158e34cc69388fd16f21f945d14d9f9b3e2d942a08b1b16f1367e4998d3115ba2b1c69988fd16f21df458d4e339c662e945e9890d12422aec4e18de318f22b1466b84cb197938ce6988e33121a24845238bf3138626cc6cf85d11b1a36fc3d78e351a4d367e6cf8987197a360471f4e33997a132c3688e330c35390e5c58ba517a6378c66d8ba913be3664721888f025210a41538d8318d21bf46bd8d590ae638e45788b73174a2f4c5c58cdb1752277c6cc89271666324455d8de514ee380c6358a4717e6383c60c8a03140a281c4e18de31afe34b46c3846318f225544a38917121e242c54d8cd70f26042471b8e171426345469d8c6b14ae29546108ce91a422e5c26a89bb120623546a18ab317862bfc4de8b2314de329a4ddc1a7024a0d844dd8c3505a22fe24ddcb6d13760d846a18bf915fe308c5554d1596f2345457e8e311a4e389c2fe8d2110e6294c6c68bf90ba231cc6a14e27965a284c5028a9116ae22745b58c93180e32d439483f91b85390e1538c69021232f2720ce4117162e945e98de31b762b5c56c8e4317a6378c6f28cdb13be2ea44868a4714ee2be407f80ed0ffe389c65e8c6b0c3222dc5f98d5d1a62383c4d98d389c871e4c6cc4e419b72378c5d28bd29c7f132c66b4e3d997a197c71dcaed1b6938d66bd8aef198e32f464e89010eb6360430d4c3d849e30f2537cb6b16ad308e5b58ca69c732e945e98b8b19b62ea44ef8d99124e324455d8de514ee380c6358a4717e6383c60c89c31bc6118c63c8c491c722e2c5d28bd31bca29dc7018c6b148e2fcc7078c1908c6312466d8ba913be36646f18adb15c22b945768aef1786385c6938c2316f226646108b0b1666291c5f98e031406281c4fa88731b1a29bc59d88fd0dda34cc4ad898b17f228646e04a6f81ee28245018a051a460ed470a8b4b14de00947144e399c7231ac5238bf31c1e38d44938ba9157631e47188d271c762cbc5b28b331922) (q (ReplayFast.packedGroup 6 0x275c5998a091406281c5a28b290cf238b46c68d211a46256c52a8a5315c62de45fc832b0ba2391c2e28619009e356c5548d7b190a31ec0b081c115652ff66328e41183e1e4c7228bfd02522acc5fc89b914a630846a9828f18a53d1e24c896102ee0a1452389c314ee27245798e370266355c64c8d8318d6186440186fd17e63a846498e2f18f6307c707895515ba31947a380a3081a05a46898d0710b2343a7a3c6791b19329e65389df1e4a37ec5e94ca79e562ebc6534e359412281471a4f459b56376e1458b569dfb2ca47164ca7990e3cec47a8b8b138e270c55289c91e3e2e945e98d99194e2e944eb8b3315823c8453b8e031406291c5038b4517aa2d044b0890b021212646288cbd18ca189c0278a1508c631ac6bd8bf3153a383c5e18c1904162c8477e8af315ee2a846248e2d1a4229546928e150ad22f8277ecb211c06383c60c89d7166628245018a47140a281c62a8cc716862adc10f83b516ee35cc17e8a55188a36bc6928d8d0ad23bf2653cc671e86321c5c58ba517a636645608f2114ee291c6538a17190e2e2c5d28bd31b322b047908a771412280c5238a050156319457c895f183e1e4c4478129054e10a46358d8317e6383c79b8ba516662b0456688f51786376c69a8ae3185e2a842d88b231b5617f44f98d22994f38e40558c65183e329c447884918d62fcc1e08d8c9e872bbc0558c649e83380c7078c19166628245018a051b5617f44f983c11a463634070807511fa2cec6244f3f98de2adc04e89da97c32ddc61ec2fd1b5d30be6db89831a6d33c664e8cc71066246a54ecae908fe331a628c1090f26314265cccad0ed232e279bc78108fe29ba653caef183e329c62a4a6f95de29bc6d84f2b9e563cdc60a8eba9e6f368479b89c9138e2ebc60a8c7913862a946ee8c1505223cea4cacaed12ba2a9c4ca8b4e9d77247c5d28c8717a636645c54f2996f2008462448f9924e3cf26eecc6711ea23e46ee4da1982a379e6438e051a4d3cde7958f37182a247c6438b8b1b322e945e94f379e56305479b85911bcd3cc650a8e03140a281c63f8f310e522f646c682fd188938961c5888f0c4e243449189611b42389271fc90d12c232f463f86d10e522b1456689711a5a34c471f8c77136636fa79cc30717b2145a5d7ccd9182a381279bcf37182a31944b08f1f1c823c8471c8bd514ee31e44b089c9138e270c5528baf1e7621cc79c8e451e5204cc4478a131d76385a794c9d716162ccc5048a03148e28145038a3d17163c8453b89611e723914313888f1e523cbc5ad8ba517862f4c5928d990f2636c45768e17113a2a742fe8307177e30446908d2316ee295467885c71c2a30bc41f8c3c998300646604ef394a63bca6f3cde71e493cde60a8bd51e3e270c64b8a89182a325c53b89c918f2271c5528baf18ca25847208f3710e63cea79bcb75171639143138f391e52292450c8bd51392271c79b8be113ae2ccc5018a0714923cdc5298a909e7b2e945e98d989e772eb47924f39975a378a548cd2109a93ca64b08e471b322e945e94f3796b609c45248e8b18692926523872905aa29ec6c64a4f949e29246904f2b9e4630547958f37174a2f4c66d8f2909ae2a4279bc9df1e4a37ec5e94e3d921a18f465e8c7f167e201c2e88e3c9c7f0c046974f1d8db63c72798ccbd18fe2cfc40382d51c7b145c61a854517f12a4660a890d124225847908f1f18ca39041c58a9118ca0e2c486892112c2305463c89c91c7a25847208c65182a2e944e48aa11e4229dc7018a4713862cb41c5890d1242258463c8da118d639145f98e0f18322ff45fc8f31043e3ccc5e18f2f054e26bc6348e3e952338e44b08c1518f2272471e8ba512c23c8453b8aa1165a22745098a91060e2ddc7998bc31e5e223c3d78e449c7b38f445c8cd7099605b465e8f371c7538f64b08e3d0ffe025c65e8e331e6f32640274f35899632f2799c2cf15053cc62318c1117762cdc6298c4902ca30826d0c90d124225843138da11c7f38fc65e4e459c06291c6358bf31c1e36347228c189e5f2b945a749af958a24344b082a7085231a455e8d2d1a6231fc18089af0e5236fa6d0cac5159a24344b889610c4e33ec67a8cbd18fe26bc18085f50da21ca416a8dbf1a12368418c4a83941228145414e3d92162bb44b08db1054e360c6348e3c9707216c5c14f2d87d63742795cf23182a26fc5d28bd319b6072c794cd27190d3c9e4c989971a192a5e5238bf317ee2f8c54b816516f93c9666d8ba9190d36963018db2975f36945d74f23982a2aea4dfc9c9138e26fc4908c6713862a924dfcc1518f226fc4ef8ba919b637ec5e949bf9b4a26fa790cbad1bf13c7e2cb836717ce2a6c6c98c9117aa2a246fc8bd3182a2e926fdcc15174937b66f688d3125624946fd4f1d84e22a8a78dc98917ad3c665b58c029e2f25845ad86251e2b309c789c6db15453c46635813316d60ccc6db8af517c53c3e2a28c269e1b11945514f0b8dae3c264c78dd69e0f0a5467d4f05928a04cc68481b71b6938360828e0c9e072b046974f0195e636d277fcaf50cca36da77ec07518913bee03a8c9c9df3212464e4ef7958a120c77acabd1a013bce09884ab12753bc6233836119093bbe61f893a9ddb17545c04bc18faa2f0256bcad715aa3422581cc6b16062e02775caed1b7529f653e80849bdf) (ReplayFast.packedGroup 6 0x2bcc6db8d91130a2f5a6d2c33b1b4a2d3a75cc95d1b6d2546315891a9a7f257c2e286191a7e35645a7891a9d57257c313888f1d5534d65ad87251e2925f6579895d15822b3447a88f103ca04cc6638c9d1b6e2a9c419891b0fa618ac4be8ad1185e261469a895119e926567908a89175a27ba4dfcbf916ea184c6534cd794a635ca6f2cb29142e10bc6ed8edd0bfa022468d8b951bc930165fc8b750c26258c653c5791909265e4b0890b0212126465e4e9f92c2242c74f49939326265c69a4f2b9e56329c5238a051386305455d8ba51d76249453b8abf124624844b88bd513923c7c6028c6515de210c4af8cd7194e3014632895f1e56210c5028c1515762e9475d8bd5124a2a2455f8f1f122226fc488895f10862bbc55f89951d7234bc6988f431e62357c3ad8d2b109234b24dfcaa1142626fc632884312be2bbc4788c7712222b344928a7712e2390465e8c7f0ffe1b6c3688ee7111e0a9c4d78e451b16255c5b48cc0937f26fc2bb8d491abe2d8c6a88f2f054e10a455e8d3116a22d943ad88fd162a2b7c71c4d51942624945e18bef16463b7471c4cd799ae35444af884315de249453b8aa9193604cc64c89bf0dfa36ec20d8e449aa32a845098d5112be210c523892514ee132c4868c5d0c4e18646e288b69aa326fc2bb89d51aa2257c17d833b14dd35465e18b231dba35440f288030cc635246358d59129a2fcc5408dbb1c1e26946ec89ab1a6935461678aef1406291c5028a071abe331c5b18833168629e471a821f076a35446b68d6f0c96145c5348a43138629cc3a78a71145632b2534cd2514db2cd46a5ca551ae52c564ea842f0b623b745498b15162e239c5c88cae9a933cc43314bef91e2210c5778abf123e357c66388330d6a212448d8d2d0c553b764ea842f0b623b745494f319086291c4928a7703ca200c6e2cc6b1cee2fcc7074d2b9086244455f8d311a5623c44af891f10661d6c48d8dc50fa625ec73b4f4392be2bbc5378cc7012e200c6ab8db4980b3cac65389c3182a2aec5d28ebb124624844e48c05194e305475d81151e3e3cac6538f431652244460a8ebb142a2aec5ea892515122afc5a289bf1c5a158c4b08f3113f62e544b085631652056450a8a27124a29dc7018a091406290c5238a05140e2a244998b451bb60c1c5cb8c1117b22ddc5f78d491a96239428b8c451b5e2db44fc89ff16ea29b455b8d251786269c534814f0a3229945258b531a46116c5888e3d15d2244455f892503ca33d46638c9d16a2238c5b18c1d14f20bac6564e3d849e118c6358bfb183a383c6c682eb183238f465c8c211892186453c826f01a621c46454f319652056450a8a09140a29dc5a28e391a6e087c0058c451e6227e45748ab717853cc65238dbf18d62fcc7988d8d1c7e013a602ccd7180a329c60a8ebb1e562aec64d8115137d301655081151652305475d8a15140a2aec55f8b45137e158c4b084cb18ba013c6bd89b117862acc6ed8d37043e3012559c30716ee30164fc8e3493632ba417d8cc699372aa46ab861912ba326a6dfc62703ca33d463f8331193934de50289c3182235a45838de09bb72ca46ed4f43982a3aec55d8e171e8604544df4adf957e257c4218aef12222b344b88f2f054e10a437e8abd15be17d469b4eb992ba04bc2148eb89a5b2444566892112e234b46988dbf133626c452ecdd91a6933861928a7897f731ac231835717e62fec6708a5914ba267c6024c778c32319c6ac8f2e9c7f35ec77c4a2f88c628ba56fc993132e2b7a7a1c9610ac624445668abf12e22bcc7a18aa7025e355c6958d311a5e18644018cbd1c7e3274368875b156631da7a1caf312c2158c48888f1157e247c6338cbd0cbe36d43e28d571a7e200c6784ab3930e3712633cabf123e17140278d3f1af633c2653cc15194e277c7928dfb17a5329e6538f2b175e31e44e189c9190e2e2c47c8cd71e762e946338ab3190e3cec7a18b8b174a2f4c6cc895d02da36d464c86fd183e02ac6324ab395422d1c6438b8b174a2f4c6cc8177050a3c7c7908a4717aa2a240558c65183e1e4c44781290dfa118c6358ab31af62fcc53b8e031c1e306463d8f47109201d412c8e3918922e6461a4f4787823632633cc79138627246438b8b11f2335c5d28bd31b3205dc1428f1f13ae2ccc4e38aa51e4229dc7018a03148e281c5ea8b4518ce12647a38aa1142638bc5708aef15d22bdc7168c65178634841058a5514a62ff433c8d250c4e324c6ad8a43148e28f45f98a7b0ba238c45f04d5b9c1e36345f08d5a9c5f2e9463c8f21190e2e2c47c89c31392335c5e98d99138e2a946338f471542284c24c896102ee0a1478f89d7166628245018a47140a281c4e18bd51e422a2453b8c79168a27244e389f717fa189c0f2888f1d42324c7178c7b183e25545ad8add15862d8c63288fd165219e47168d1b172a34745c88d2114aa294c6928a491352115c71c824f183a2f745168c0116b22d8468286c717860234637821f1822376a682c2851486291c51e8d05081a2d9c6c688990b5a29ec6c48d7d12f232fc70e8a7f170d2aa64ae8af31c6d329657482fb1949356e2e88bf897c32f8c7668be11c29276651c89d89bb7376c6f04bfd942612644b089d71666380c5018a47140e31ac5f98e0f18322ff47018a4718d62fcc7078c1908c627cc509849912c2))) (q (ReplayFast.packedGroup 6 0xab41b78cc89d37387c6438e59111e079431389c3138e2a9455a89c911f63a6c4e189c7154a272470f88fb14262ad42858d37192a321c72c8d630932158c7104d6392c22ba45098d3709ea002c07c8e2d19ba324473a8a0513862eac2cb83671ac63a3435983f719ba32445d58e0319420c1c5c98b9719ba3abc66a88f717f2309c0458eac9ac736ac6ed8b571c722c1c3378d631aee30e45ca8d19148628f47578cd5181230745148ba6987336344248729193a31ec63f891905f6241c30d4c9581f2002c5d98e8c9d3731345778c1f0a26365c7158eaa96832c8c5948bb1189a0cec4af8b40996f03640388e209517365c55f8ba8980b16c46024e2b921a2ea2514c60d14513a9e4b0895b14a62fe42e88ea719253bbe2858c2517b61b2452d8a5f150a223c09989ef17a627ac4f28cdd19222eac4ae8af3154e36d46db8bb1012e36445b58ee517ae2fe42c2827f14a62f945e88131164e3bbc6268b41983e3b9c548cd9710862ea2777ca1913de2f4c5d98e951dde36ba4f4c91b19ba32445d58e031cea383c60c8ab50a1626542cb8367151237e46ff89e9162630945e981e50266168c4478bdb15522fb45488ab50a1632446128df913d22c4c5d58dff02662aa45f68a13111e189c5bf8a03148e281450389c3168225842658b47192632f448b8e2b1682284c5d58e031406291c5038a27165234dc716800b1a4229545298cef17f2115c2e88c451c0d38ae6268ee71d263cbc5a689e7164638b44ec8d2116662cd46f98d2514020c1c2c68e2a95232d7c73f8c4d15de257c5488b23165e2ec46f882fb11aa0cec6528db315162b4c3658cb6952327a45488ab50a1633746488c251bf22c4c5d58dff02662aa45f68a13111e2dfc7018e0f18320d9c5f38e9b17ca2d1c59989d5156a142c6488c251bf22c4c5d58dff02662aa45f68a131056223c5bf8e031406281c7498c950782381a548cdf3168e2ad42858cdd192230946fc8b13175637fc0998aa917da284c4af8aef111e2d3c7738e9313ce2d347584def9406281c59a8a551a413ac65bf8e031c1e30645048a0513f2106c55b8d8d043e1aec1fd8c1117f23ac46f84c959342267442486bb192a2fe45ad8a53152237ba74dcb3313aa380c5018a05140e3d142fe8b47078234847498d8d14a63a6a500ca09140a281c5ec8b771c6a31bc5008c3893b32dd45bf8c911756380c5238a5514a634945fc85d101c6022c7038df1184e385407b874f0f52276248dc91b13ca27ac55a850b184a2f6c3648e1f190e39645608a5b19ba32445d58e031cea383c60c8a5f150a223c0f289ef17a6397449b8a37146223cc47889c3138e2a944e48a43147a26542cb836717ce2fbc6438bdb0d923964560888f0266189c55a8a43147a2d044b0890b132e33d46cb8b511e862ea45f68563142632f463f87ff16b63b9c60e8c4d172a3bf25f7cbef1582142c6128bdb0d92234c542888f026623cc66e8c91175625745798aa71e8636dc6c88bb119ea3b945eb891712222fe42c2827f17522f145298a1917ca2f446cb8ddd085e2c9c60f84d3189a089c5d98e9518512fbe5f68ddd17de321c55a850b184a2f6c3648e591652289c4ea8a13158232445d58e031cea383c60c8a850ec2079455a850b1412280c5028a070b2e0d9c5a381711b1a2a545948a2713aa284c3b08c911756380c5018a47138e28145038ddb1bca3b742fe8b9716a202241fb8d2111ca33d4613895b14a636bc4a489be952b38e44248c7b193a2d0c5748af717622ecc5e88ab7152a087c5fc8c111ae6258c22f8e9716ae256c78c4bef989a2bbc4af8c1f1b2e2ea4488884319ea2d3c64e8cc71e622fbc6958950980b275450b8c911756380c5018a05140e289c5948de11dba17f45cb817101120fdc69088e51b1a309c4ad8a53180a36ba48dccdd192239d44ca859715122ad42858cdd192230945ed8bab1bfe091444781331bf22dfc6438ded1c06383c60c8a091486281451e83671236321c6f68ac119ba32445d58dff111e04cc0f286271bf22f4c55a850b184a2dfc7018e0f183228245218a05147a0d9c5f38b4112c2242c67a8b511e862fb45098b4718fe32f46558a1312c233746488ab50a162824502836717ce31fc65e8b5b0ffe1b6c7738c27189a2ca46df8ddb19520c1c5b18b771a5932a65948a13156a142c5048a0513860a2c6ed8307177e35145bb83c9195213146ca8f3115d22ec45d98ab313b62ada6dfcb4119ba32445d58e0313862f94583872905aa358c7038cd517f132ae5ad87ff0db63b9c6138c4d165234dc6f0821f00162efc1e48cab1216189c63f8ac1156a142c6df872915d2381c5d98c4499572f946558b631a5932ae6558c0d098a1e2c6ca8c771be1246e48d8ac11bf22f4c4b989770a1633746488bab17ce25745798aa71e8636d46db8d911762025c5b58ee517ae2fe42c2827f1306294c50c8be51be2334c0988b2715622cec2708bbd16ea3a54647491b97da2d7c73f8c4d168e24ae4af8aef15f22b0444781e51bf22f4c4958acd11ea23c464e8cc71e623b9c7498f2f16c62d0c6ca891b169a2dd45d887d316462adc5688b771a1a060c57183a11be22fae1398bea9cff02ac73f4b5f93922d7c4ef8de898ef2bdc7984d37940a30446ed8d369a5b31ec64e8b4315d22ec45d98ab69e6332744198cc69e87) (q (ReplayFast.packedGroup 6 0x39d47078c1914be2a1444786271cba24dc51b8a331462321c4e48a03140e270c4ca859706ce3ab47868a13165a25846488bab1c06383c60c8a85111e189c6438ab5140a22747a285fd177e2e542158c1b12c21bbc6648c0916ea31345a38db91ca21ffc6cb8e2b1979306e6c68c1b12c22a143b086270ba23a5c6b18ea718fe245c2694c1b97f2294c60d84d3184e245c36d885b15453c3671c8f0d14b6380c7078c1914be2a143b08627126e2ad45218a3d05aa38345a08d8d1296204473d8c4c9e1b2fe45298f0d1b1a20446268e251752365c3c983ef1d4239446d8891716ea2bc45088bd116320a647344eff956a142c4ce8c2513de2fb44b08ab50a163374648899d184a2f6c3648a5b1756380c73a8e0f1832297c542888f0266189c4f78bd31cba24dc51b8a33146227ac4f28c871406290c5038a3d132a165c1b38aa717622c9477f89610266189c66e8c911756380c6438a43147a2d6c48d8eb3121a2fe45d487031b2e36343558e469dff3bfc4b08aed1dbe38ea77fcc4d144e28545d98eff02662a9c4b0862719222eac7018e0f18322ad42858a031486281c51e8a27142a2ecc6228d8d173a17447594b9d97f2294c5088917192a2e7277fce391dfe30ac16a8eb298572fe45298e95142236bc48b800b1e3a2eec7458c269cbf23ec50b89d51cbe2ad42858c91184a2eac7018e751c1e30645218a3d132a165c1b38c2b12c632445d58e031c1e3064542888f02662ad45218a3d1dca10bc4ea8a1719222eac7018e0f18322a143b08ab5140a2cb462d8c051dba17f46268089168e2e5461384d312b63c544b18a850ec2223c74b8db902c2329a78ac53d1b193b965f68ee5045231345768c8d012e39ec6d94c2b9c723834615853d1b19397e5fc8a530b42134c5088227144e2efc6268c5b17da2bb47018e0f18322a144478ab50a1614f46c68b471c9e397a615c963150a1d8474b845f18552e0e6b18b829e1b1ca46b18c7f1c8e2434710494b92c2300c4a589551e193ab655a850b192230945ed86c91756380c73a8e0f18322a143138c870b2e0d9c5ad8ead16b625846488bab1c06383c60c8a850ec2189c3e3813108b63c546c68bf9184e25547774ead9c723ab45ad896119222eac7018e0f18322a143b08627148628f47068b411b1a34d439289551c913ab65fc870305a236346138d631d5939267248c269d373a6c6684d638d5618f47104b4192c22a143b085d11d2e30ae601894b131626241b08c2a95cf2b9c5a04edf812e388c6d84b9d95460b3465e4c458dde31145ce8c08933b33746488e75156a142c4ca8597151230945ed899d19ba32445d58dff026637e45e98ab50a16309476f8b2d164a2fb45538bb09dbf3b7c55a83671ac631344858cdd19222eac6ff8627156a142c6128df91c06383c60c8a43147a2f5c5f68e11168e284c4b08c91175637fc447862716fe380c65e8eab18fe1ffc36d86d115e22b5c6dc8c271be2256c5ba801917f22cdc5d08d7e9dbf2c4c66e8c9116fe2eac6ff8e031c1e30645018a47140a281c1b38be71dbe27845098a8b12aa245c74685711342284c4b08c91175637fc4478973156a280c5238a05140e3d146b185fd060e31346f78b771e5e34944f385c71e6638546f98edb1666276469049a197ca09c439482d5184e381c4d08bf89d1b33746488bab1bfe132c3138b47192526765af8f1b8522072c6f94eb392ba3b947598d911e35268652989a11d160a3c26a8d4f1aa637bc599899c9517132c4b08cdd19222eac6ff8627168e32f24f0c96119ba32445d58dff02662ad42858c2516fe37e47018e0f1832280c5218a07147a2fb471b816d15ea2bb46e48c4d16d63b945138a1513c22fe448b8a531d2a348426a893a9dbf132c3138b5b168e324a4cecdf31a4a31662928c58934326844ce8ede9c2325846488bab16b634d463f84451b192f5e57c890b12c204cc5768f051b6e36444c08bd69ac7135c2c88df293c3258466e8c91175637fc09986271bf22f4c55a850b184a2dfc7018e0f1832290c51e89e117da2ecc48d8c95168e32f264aca1512c204cc6488bab0db6197c3688c271b6a372456b8af516d63b944ad8bf91d2a251c74dcc3f1b5d246e4b08cdd17ce2d6c78a8aa317ca1b6c32f8c271b920b441d68bf89683203c6464f1d92c23c7278ac96116b6116c78a49e99e5627a478f4eef9d2e315a508ca1109a53cfe5d88bb31a8b35145bb8f3e93d333746488bab1c0639d47078c19156a142c6438a43147a26542cb836717ce27a44f289eb14b6297c4f78e5d150a2f4c612888f17b61b2472c8eef17da2d0455a850b13d230944f7859706ce2f9c66e8c91132a28f45218c871756380c73a8e0f183239744f589e517b61b2472c8eef17da296c52f8a85111e07945e98937146e28cc518891b1412281474d8c9513d6279452d8c911756380c73a8e0f1832297c542876113de2f4c72e89370b2e0d9c6028e39168e27546438ab50a1630945ed86c91cb2380c7078c19150a1d840f28a09140628145038d63184a2f6c364884918f62d0c7088ae908fe2a2c64e4e11944e284c5d88bb3156e087c5bb8c111ae60bf45ab895b14a636bc5b58bf916ea258c7084d6382e2363264acc4d15de257c60f8d9717522afc4218d5f198e2d3c7738e9316c62d0c5d88b4d16ea393c55b8d8d16ee) (ReplayFast.packedGroup 6 0x29dc6438b8b13ca24cc5448c9119ba305463c88f91c0a186c54f890f190e2e2c4b084cb161e189c65e84991b322e945e94b0f944e380c6438b8b1412280c2318bfb1c1e2e9460c8bd31b3212640bb8ea10c32013c6ab8d7b155231ec70b8a1b1a6e2ca433c8d8d01c201d447e8b0f189135e60df8cbc961f2c3c59d8cea9c4f29dc7018ab50a16271c4e18aa5190e272478f8e271af233746488e75132a2a2470789e513d6296c52f8c19150a30943138bdb0d92387c72c88fb1dae33746488ab50a162a246128bdb0d9229dc7018e751c1e306452d8a5f150a189c4f589e51226321c4b08c5f1b2e2ea45628cf5168e266a76bcc4d1dae2ea45ae8d969af3321c7138c151af2277c62089c713862a944e48f2311f63c7c4b084d718ca2f544ce8ba517a526764898f251bc62b144ce4bd595f225844ef8bd51512244c53b8e03190e28146358bfb1c1e2e9460c8bd31e4a378c5628e3313be2e945e98f25158a29dc5fd8913116e34c443b87af1b1938ce78989931c662e7c6788c351b1a385c5ad815b1c722cb45098bf909563d1477085451d213b5e4b58913158a0e2c4ce4c5f92c2244c62f88111b1931066938bad19b535e671389c713862a944e48d79182a36845ea8a891e3e321c5c58ebb1e762ccc585859118ca31043138b5d1b322e945e94c4192c229dc7018c87171628245018a0508c62fec7078ba518322f4c6cc8de316ba31043c98619116e385c76b8d5915922cb45098e39149e23f47a28af10bfa348c624494392d60fbc4a1499d933633d273ecb2d1cf92f365e685169a472cec6914e2794ee380c55a850b138e270c5528c8713923c7c7138cdd192239d45448e0f13ca27ac52d8a5f18322a14612862717b61b2470f899d11f5389e7138ac1168a3c7c48988f114ee380c4e389c3154a27245038bd5182a2a2465789df126a3c8c47d8961174a2f4c7928a2f1b6a158c2318c6b17f6385c67c8e0f1c72306469f8a1313be280c5028a07147a289c0ac8ddb165234dc2fe8307172e002c6d18bd91b5e34844fd8a670a2e2a141198dcc9a7f31945778d3f1326255c7898b9f197a36345bc8c3502b61ffc5fc8cff16ca2c6a657c9c713862a944e48d79182a321c5608a7717163c7c65789971b322e945e9499d945e265c7104e2795823c7c4898a771c06271c4e18aa513922d1c7138b4715823c7c4898a771c062ad428589c713862a944e4899d19ba324473a8a891c1e27944f58a5b14be30646128a8517b6189c67a86c911c2387c54688fa933b2d1c4ce8ef51e3e2d1c60a88f5140a385c5948a1b1e8a321c60a8f1f168e23d470b8b4514362ca47168a2717aa2e2c4e389c3154a28244e48a03140e347c5d789d713e619e447d8def1a4233cc691895b14a62b8c47989a914ee380c4cb86270c3222dc6358bfb17fe26945fc8d8d065634ca77acef518c9389e71c84831c4e36046358bfb1c1e30647548ab50a1630945ed86c91576305466e8c91151227944f58e1e9d5323ec754895912ce25ac4b78bf914a639c45a289c91406271c5038f1f17aa30546328ba51c2e289c5948bd31a6e38b469089f519c63c943748e5f1b1933e656089611d5135e65d788fa951b258463f4ef5933a30546438b8b138e270c55289c91d762ebc77a8619151a356460f4ef591f6265c479499d938e270c55289c91e3e3c8c47d8961133923ce6cc8ba517a523d656088f511e629dc4e389c3154a27244ae8abb11f63bd465789971af233e2657c627195e2fec7074da595ca36924abc95f15f2244c56689910a8233fc68080ff12ad29764af8a5c9daf120c4898cf10c3222dc6ac8ed71a5d32be48985c5116e32bc69749938fee111463f4d3f95de013c6bd8f311a7e331a67fccff1b61340e5b58c8c94bb2bb4562897112262b344218a5d1af23b446d88d03012e150478087c5025e264c6194e5f80e221dc6814d0b958233d2719c91312c232f4368865f159a2bb46858e329d53244c754499d93be3bd47928dfb17a533c64898cf093d3257c7974c6792ba2bb43c98db098af26344b18c5699e3084c63f4ed795b236c2761c96101ea3b0a492c9251a6233f42148ed71b752e3e5c78bb69af332646bd8d7911e22bcc6784abd9582244c55e4a5d854e360c5538a5c990b26342948c84985f257c5ad83d506e22fe461a898d1dae315a52ecac1159a23d415384291b06264c6178a5c9d53120c7548d81009d3bd656289151dea31fc45b8d2f0d5e34c26dac961158a2b3448a89710ac62bcc6da8af311e218646338d57154d36d665e865f0da236d4685cd0b1a5e04ba77acac5122a067c4708ef4995f0c546a14cf1954e33c26d5ca131b552b26489800d159234ba789c96101ea3c4a5aec3ef1d3d293e4b0879307de36c2620caed12c21e4c1f78db118823a7a55ec483157933ce2fe8b97149e33ca685c96118fe32f417a865f1a1632646da499b8c4e24544cd4a2f8c4e2b1448a856312c233d44cdccfb0e9a31fa4a1ccbd128636c2705c99b1c152fee5fd899b145d32ce6598b5d195d3cae2f38bf29e3f3c7c7958cdd19222eac4ca89e91386281c50289c71406272455a8e03154a142c73a8e0f133a27944f58a31146e296c52f893713de39746128bdb0d92387c72f8cdd133a3bfc5098b2d12c227944f58ab50a1632446128bdb0d92387c52d8bab1c06))))) (q (q (q (ReplayFast.packedGroup 6 0x294c5db85fd177e2e5c5ca828f0f2a2f247798cc5049e1c6c5588bd115863b52661ce4d189a289c5948ddb0bfa2efc5cb8b4702e23484147800f11ca363466183d509562a4c5dc83f7184e36bc25d8b751d2a01d47654e859c7239346268b471d0e38146438e8502e23632739cd3d16be2e945e94da19cb236844f28e729d2f258c2948e97190a315c5b68c2706e2022447b4ecb9d82327c7658b789cf325b45408e791b753936577888f12be307c6cb8ba91086398c5408e4c97bf2d8c0708bde95231e045484e8583ca21247428d97171a2ea268bc87104de345a69ec8f9154a27945448c9119ba30540558c65190e2e2c4478c1f1b322e945e94e8396463a0a6a2cb231a8a0c1c7a248f9954a27bc53b8c8717163c7c5fd8e6f13ca2a246488cdd182a31e447c8ba517a636640558c651a7a38e43c08c1f054e1bf455e8d7b0c363a1442483c11b1934f65fd84630b62321c5c58ba517a636643c088f918f229dc50e895f183e1e4c09486fd1a7a35ec79b8ad31582186c0bb8ca51e8231ea79bcaef143a3cdc62a8f4197862c8c7a049ef93de360c4ef89eb1512324466e8c151c2e25146438c4115e63cec63c893514ee2a9478f811518ca25944898af9111e2e945e98f2513ba2afc7318a811e4e31b2489c133148628f44ae8aa91226186a4f7cd8313be27ac5448c9119ba305470b8c8718822bcc49a8a77154a3c7c5fd8ba517a63c9448a8abf13de321c6c189df13d62a246488cdd182a31045d28bd31e4a2afc78f891514ee380c5fd8e0f1832385c5798f3b18f224d45528b55022a31944b289dd1a92331c7988c9d1e0224543e2812f1aae32647258ee306b61bf46198cbe9e033c044818a5d0c3527be71c811518ca25944ee8d49193a212420d8d8c9a83245432c8d4096bf321c5af8b8a9d77305475d4d83961e2f6c3648a77190e3c7c6c18cdd192239d454489e513de39bc72c8f4317d9360e78f8c151b42360c5528c1501563aea6c1cc651c2e360c53b4f438266290c51e895d15523814489c91315823d0c67a4d83990e2e2c6c1888f183e2eb46cc4d8392ca2bcc6438b8b11f231e45fd8e0f174a2f4c6cc8c1f02520a9c2148d831b6e2aa46a1861b130a244c7814d1595ca34525afcd99123e3c92552cab50a163c7c2cb8aa5184a2f6c5af893113262ad42858c2517b637f44988b5f121e24dc7008dff0c4e268c7018c191386325c6fb8cdd192237e4557892f125a321c5048a0512c2342c5f6892b156a142c6128aaf126e38046ff8bdb16be243c4b08627168e31fc3fb86e91b192a964e389c3154a272478f8e27175e27ac4ef8a891922337460a8f2318f223ec79d861b1202356448084d7175d3566632896b121e321c2658d59197a378c5d28bd29327243c49b8e011bfe189c5578c8712c2135c4e089930f5e3632498cdf3156a142c6128bdb16be243c49b8e011bfe189c5578c8712c224c42c889c1132621cc6c64931956a142c6128bdb16be258448789371c0237fc31389a31c0630644e18c971bee33746488df9155e24bc4968c87141228146fe8d0b17da24c4495c9c10a2632f449584cb1625342e4b08133148628f4554861b1e86342a498c90f168e31fc33c87f71c0d35664b589df1e76243c63c893514ee380c31385c50c32118c6358bfb1aae356470789311c8a30641c58e171e5e2cb45e18c3318922a0c59b8bf9131a056c6ae4a83860e2ddc4fe8a8298672bc45408dbb004230ca6a0cd4114ee2dbc4c68e0d18ea2f1c61986130a822c246a1817b088d24067138baf13d62a246488cdd182a31e44ef8f3b0c363c7c4e389c3154a272479188fb121e24d46438c4112023c7c53b8e27175e27ac5448c9119ba30544e389c3154a272479188fb18d2321c4ef8c4118f23cec30d8961099631747928dfb17a52406632896b0a26240463c8a770c4e171430c88b717f6383c73b8930920332f44808f351e4a37ec5e94f3595de2afc6a48cc69e77248479d4d0197a63c92634cc8713be3104487862718d22fec5d28bd31e4a158c55f8d0110ee1ba46c64baf961e2f6c3648e27138e270c5528c87156a272478f8baf1cde387c31388fb121e381479a8943182a33747118c911cea243c6bc8c4e9c4731344b58e23099632f24a1cbaf1d7535e653b87f71022363279ace27161e2f6c3648baf138e270c55289c91c3e23ec6438e5912c239bc3138f1f121e2ad42858c87184a2f6c3648a9f1b2e2ea449089231e6938166438c511b2e2ea449089230c35314649389290c352ebe7138c871716271c4e18aa513923c7c4f28a891922337460a8baf18f223e447d861b121e31443138e050b2231946bc8ba517a53816628888f0c4e3c7c4e389c3154a27244f28a89192233745d788fb121e30546438b8b1b4238146328aef12863cf26bcc96b171636646f18d789c8b25ac5768e3698a33c7c4e389c3154a27244f28a89192233745d788fb121e389c60a8c79190e2e2c47c861b174a2f4c6cc81bf18a21644632896b1bc632f430c8d59190e2e945e98de31716366453b8e5110e63912628c9c713862a944e489e51512324466e8baf11f630546438b8b174a2f4c6cc8f1f121e36847028c5118c92c3e55a850b18492a7e24c8ea09e6b158c79a861a9cdf29dc7018bfb1c1e30647378a891922337460a8ebb9d763cea702cf1f1c4e) (q (ReplayFast.packedGroup 6 0x37ac72c4bf597f22fd2694cbdb1a512a665ed8a9893e329844f84ce394c2338a6a6ca611a99365e6f58d9699cb29846724a6394c2298a677ca6119dd339e5308ce6978b2f6c5e24d1f94c2347a6cdcbdb1b35259657689651b6d3b3e767814f00ee382a48cc919123a3432530ca6118152b562228dba9d6b262c75a4987841636ba4c2c985130e2b52573c95d15cd3c1e31e8f0695ab257456681331b6e372456d8ad5036e375c47f8d0894ef14bc1b08c4a992314bc5be495592d236da67acdd712aa33d2784c17b1e11337e0a38e929c3b262457f8e1c97572ad42858c8715ca2bbc5d88d2717a6336a51fca43147a308a4f1ca1513c52f3650d8b29179a36ba5fac35717ea28fc5d58cdf1e3e36446184bf59756337c78f8bf518612f6e4698deb8d9237ac5ed4bab9756324466e8a771bee3c82552cc0b148e2fca605c9cb18163c7a6c4cd8906312fa65d28be918993c7e2cb83671e3e321c55289ef1cfe3c6c6f649ef954a27bc0e58b0e9cff39fc55a850b184a24dc7008dff1bf22abc497892d190e04544e08aef1226285c5f6895f126e38046ff888f1bf22f4c5578ab50a162d1c4fe8dbb1e5e2ec45918eb09cff3c6c6438e7f13822f9c6f98ab50a1630944e18c971bee37e46fe8a4117da381c50e8ab50a1637f449b8e011bfe223c4e18df917a628245028b471dcd381e5f289371c0237fc41589c3192e37dc66e8c91168e0f0470383a3109225d2773c95f1dce3cbc5a68d451761290649b8e011bfe2abc497892d1225245648a8ac514812c3e4f78b0f17b61b2453b8aa5156a265460a8cdd192239d454489e51cde3294626888f1c06383c60c8a5f14b627946438b470a7a36347278e551ca23882652c9ef04522a924cac995192233746528eba9ccb26447324ca593de0a445524ad395a62b046528c5093df29dc7018f1f13de36844f589df126a2a246488cdd182a33fc71c89a716522c8c5978c6512be34f47078c191892223c4d289dd1bf62f4a624cc871882118c6248ba507262f4c79289dd122a2afc6a48d5e934f36844f58a891922337449a8aa5134e045463289dd1bf62f4a4d3c9a713de368464389df13d62a246488cdd182a310467f8b7912f63cec63c8f1f1c723a1c30d80c103ca2a9453b8cf7182a277c4f58aa5143a291c5028f1f1092318c5b58b570bfa0c1c6928051140204546808c6499ef106c6c649a592be3cbc5e149a79b42321c4f58a891922337460a8c4119fe2de45a389a714ee25ec70789df13d62a246488cdd182a3cec63c8f1f111e24d4552811518ca2bbc4af8a81134a33dc55f8e57083636324bdc9df13d62a246488cdd182a3c7c5528a43148e28f45f98ba517a63c944bd89df13d62a246488cdd182a2e945e98f251c722a947958843022a3192795ca5713be27ac5448c9119ba30545d28bd31e4a2afc5238f2b1e7631e478f8e870c36223c0f28aa51412281474489b111fa2f0c59e82cf19c22adc5bb8183022a3194577895f1abe3a4c7988a8116c60e4c5ba8a7916fa2fac624497b92f6210c08a8c6492f72afc53b8e631cae2e044bd8a7f08362e1a670c9eb1686131c6708c7a96f3368467f8e3913d62a246488cdd13de29dc7018bfb1c1e30645bc8c871b42277c4f58a891922337460a8c41174a2f4c7928abf1e3e245453b8e0317f6383c60c8c6b08c633fc71c8c79126a27bc5a48aa5148628f452b8c21022a3194577895f13ba35245408d5f14fa04a41538b63072636346c28d871892350460b8bf896f32d1c4ef8c15190e2e945e98f251e3e118c5bc8541150a01446208abf122a31ac79d8c79126a2a9450e8ef71a62186c214866313622f0c5008307022a31945778f291db22cdc5fc4a7d957e24541d1884910ee29f46074f299882118c5bc8f2918922e944c88afd17a63c944ee8915157e150470c4d0198f6357c17d8abf1b3a340269ecf3b190e310463c8bfb174a07947438bd30c363c9455f8d3c98c70e8c4248c7b120a318a67fcc871b42277c4f58a891922337460a8c41126a2a944f78a1d1e3e04546328cff111e2d3c4ee8dfb17a52d3e4af8aef141228145a78ee7169a2e945e18bd316463c947a289151e6a0c1c5a18d9e99ff257c64389df18822bbc79d8c7913d62a2449a8a1d14ee380c2318c6b17f6383c5d28c1917a63c9448a8abf13ba352467f8a5716f215044ab8d3119fa249430d8429108a2fe469e8dbb185e12ac1198b751d0533fe48a8e0317f6383c60c895f184203b467f88770836363269ecba517862f4c4ee89b091f310bc4ea89fb152536865878bdb0d92321c6d08aa513de2c3c5ed86c914ee380c6438ab51e3e165c1b388f91a7a39cc60a8cdd192239d45448e0f14b6297c60c8e851c06383c60c8e5d14be296c51b8a3319ba1d844158a1d17b61b246438ab5140a16c46618a0f1c9a31345948ddb060e2e5c5c981711b1a3a5c5fc83d51bbe311c6138b751d2a12ec03a8ec116f22df465b8ec8998716c47018e0f1832297c52d8cdd1056223c0f28a1d17b61b246438ab5140628145038a3d1986380c7078c191cba28d45188cdd17b61b246438ab515222d545af8bd317b61b2450e8ab50a16282450289c31652376c2fe8307168e05c45c88d8d1e7e2ba45ef8c7b193a0bec5608e04952331345488aef085e16c452f8a5b143a281473c8bf90956) (ReplayFast.packedGroup 6 0x309a776cc651b26399c529828f09aa353c7768b331c513bb65028a0716be01444fd85169c53275c6904f1d921a3c7274dc233143230b41b38be71406281c5508e1717d2305451384571b26399c5298703051e3a6c6a989d71c5137de4ae8df69b13272c5528be3148628f46188d8914b23bb26c4c9cb1b122e9c6398aa517c630c46e18c6b0ec2223c616836717ce321c55a8a43147a2dec75a89cb154a2f8c6188dc318d61d845fb8a43147a295c5be8a77131229fc5e74eb597022bec57e898b1d6a300c6258a7f02c209f45e78bf9159e38745f48c4d1a122f4c55d88ff127a336c5d689791d6e2bdc693829111f617444398d8e9b13290c51e8d89139631cc5528be318622e9c5bd8a151b862ad42858c2518d60c243b08bf7141228145678aff1c3a26246018c4b14ee09f45be8a5708ae2e0457d8eb51bee342447f893d12f23adc6308ae115ee2bac5b88b3119b62f4c5f68bb11ae231ba598cc87175216446934d8994fe2f3a637c21f18dd2e9e4b18c309b87290c51e8dc29b9728245218a050416372a639c9cb18622a945f18a43147a31cc4c48a7f179d31ce4e58aa517ee31cc5c08a5716fa31ac3b08a43147a370c53b4dcb98de2adc04e8dca9ae32ca45218a05147a30446b88b571bb62e9a6e1ca7f0f422f3a639c963154a31ac3b0888f185a0d9c5f38a43147a2bec57e898b1d6a29fc5e78acf1c3a1e846398a6b1896364c13e8161182a34245d288ff127a2f4c5fc8c6512f23adc57b8b8892f31d6c19880a312f236246e14e298dd2337e5948b21154a2ad42858c2518d604cc5af8bd317da2a9c5d84e1b96ea38b2796c9c9148e271c4f186e919ce27c45318a5516723cb2716c171156a142c4e489c7142a261c3748b5f1a3e38b46d44da5948628f44f7c27f1a6d310e5938b2f1c1139fe4e58aa517ee2e044cc8b7d1116363c09883d500b631ac3138c2d06ce2f9c6438b8b19ba364c6138ec117c639fc59d84e1188627bc4e58aa518d63b045f18bf713322df44478ab50a1628245018ba5189a3b4c6d28e1b19be2ec447d8b2701ee34a471489cb154a31ac52b8b811d822f8c5988cdd048a30b41b38be71392271c58e8acb16162c345588e65065630c450c823318762f942ca8333196217ec0038d6d13e2014479049ef97a6336c66c88fb1d8618f44f74c43958e2cac4728c43196139fe4e58aa518d6222c6c78b81026230b41b38be71b263b045f1859319ba2fdc4cc8b7d14320f5402d8a05140e270c5588b031da639fc5e98be908ae2b1c0058d6b1ada145c4e7cf21139d39fe0988c2d06ce2f9c6c98cdd1116363c66d8cd9154a31ac3138c2d06ce321c5c5805b07aa309c47d8f071d8627be3558cce9877128461d4ee993962a945fb8a5716fa31ac3b0895b14a230c42948ef09a6f29fc5e74ccf9b32277c792498f954a31ac3b08a3d131e31d46184bad97522ad466d8c4d1759282e48787f718fd39f66138e7d17c929363558c36928325046dd4ea392da36ea4a0c9411b65261e50a8986989f243c1098c4e9b532f4c6d48133184a3a8a6b0cc251b5204cc5e98bed15ce2ec24f4cda9111e27a25b7cb3d14a204c42af8b6f1776373a535cacf131a258c6018a6b06421d346b04a6b92c6263413e8c4a9963328c5358cb091ef293447b4ccd999a282c6674d398d16369a563cb2b13c5253e4398b5e94ef258c53b49b5996a26d44a74d91967a1df45f84bf597d22a82648cb451711272e51f8f1e9d77272c75d4be993962fa26c7cd8f1e3d2f3e5e78f1e9c83272c7204c1593963052632c9cb18c92fce7458a2c9b5331ac552497f80ea32d26b0cd6112fd38de4af8da91c6d308e12f8e5094b3295c52c8c2317e62fdc6488be2970b106c1e08b5e9847308c78f49cd939a281c5018d729c3f387c47d4969939626345f48c4d15422aec4b48bc702b623ee4e189c911f62e124c7cf1f131a263c5e78bf51b222b1a4cfcf1f133e26645528d8f17022f8c1f58ebf0532295459c8d3894f72fb47924d91933e266452c8b809863291c5218c309b5304cc6358aa493a328646654a9980e2395a5b7ca51029e288c49d4a3b968a2b0c51d4c7592c62dbc63a4e8b94320b447454e1b92d6129c70d49ed93da22e454c4f0b95fe05ec7854f07921a3c1a6d2c95f1b49293652689d11b5128b652689d1145930c66188a7b1b212fce6188bf31b212b1e53d85149a6b258469a4f0592ba3c12641c3a319053a6e5118e9a9d4b25ac7524ad38d8e2b4a778c9631de1305e5a48c169e0f2b1c7834a1b943634da789c90f1e253b0e4878ec2932326447744e9d86563a72709c98b1c2538565938e14973718945cd4d1592be3452767cecf0bcd376e50d8dda952f2a5c6054de194363782530ccd914c22f126fbcf1f18162fec0998a43147a2bd453f8bcf04fe371a790ca07140a27ec28b4d0d956a142c6128b851392270c4ae896117da23ec66d8cd89c13302c7048bc2923b2434056863d19f53ade78f8c0b17f60c245218a3d1d6e32d2522cf1f18162fec3b08a43148e28f45ad862514f6258c6398a449cfb2dbc73e4c3198623c7e4e58f1e9c17349c6cd8a6193be365a61dc3c518752f6e1c9887118c12fe65788db29907107c64149079b2e2ea2484c909120e342272dcbf70d6e191c72d4cf5930a33d2702cdeb1c09387e6f58e1e9cb3))) (q (ReplayFast.packedGroup 6 0x336c66c8afd11f6321c5528a4d18ca30b41b38be71b26391c6c78a11175a24344b88ab5189a3cec5af8d890e063af4529896118f233745f18c6b0c4e3a0465e84cb0da2186c5668ac51a1233ec4d98a45170128464e58d890e062a9475e8a53136a280c5038b3313ae1a9c5088bcb1aa6351c1478bf29c8f272c6c48c65185a0d9c5f38a4d1b26294c5e98cdb19b22bf447d8961154a2f8c6438e4713de243431e8aa11dda349c4b08cdd154a31ac3138c2d06ce2f9c65e8c7f0db61ca473e4e47939636245298c6519ba2f4c4da8aa518d6189c616836717ce321c5c58a03140e2eb46678b3313ae1aac6a9828f1c8e2d6c42d8729184e2f944a384ab1e222a82776c63d154a31ac0f28af7157e3bea526cbd319b6336457e88fb154a31ac3138c871716243c5268b7b17a62bf455a8c4d18f231946438eed13962a946c48ebd17a6336c66c88fb136a2a5c5f18c2d06ce2f9c6358a03140e248449989ef189e398478b8aa117ca2e042558b3514a2369a776ceed175929366c787f7171e29346674da792760a3c6d38d52971f25845528c6b0c4e18f45054afd93962ad46268c6517a6336c5528be3185a0d9c5f38bf718d6321c57e8c6517a630b41b38be7190e2e2c5c78d931bee272c6328c2d06ce2f9c5e98b8f1b262a945fb8a5716fa36245288b35156a313466d89b5152e2f8c6358309190e280c5028a07123e2eb44e98ce9172e322462d8d27176e272c5528be3185a0d9c5f385b1187e2f925dbcdab176e2c8c5b584ab17862f6c5f24df79b32333c66d8c871bee2a946358abf15322e146c74df78396349a57ecb8113322bf46fb8b7d15422f6448f8bad11f2272c4e98b331b1208cc4da8a97154a2f8c6358309190e280c5038a530b42354c148828f1a4e314c5558af71b1e2dac4bf48f99b263b047768d8e97b3272c6c48aa517ee26645be823317c62bf466d89b5152e31ac1848c2d06ce2f9c6438b8b140a281c6cc8ccf0aee014473085171b261c645ec8a530b4223e45cb81c917ca316c5558d2716d62bdc1c98cb499132a846d28c88971f36245288a57166a26d46438a091406281450389c316f627542d08def179633a46a988e710d6112c37c84d51a8e089c5c7891f126a2eb41c38a110c0a28b47458545128e02245328517052227cc5498dad163e11445918b04971f272c66d8aa517c631ac0f28c8717163664667841b1b1e2d1c0e58d2715ee2afc77d4e618a82398247cc5b109562e3c47c4e6195fa39824daca191b112a5e4e58d89154a2f8c55a8a97136a288c5128a1f189a2aec4f788fa936b272c54b8c2d06ce2f9c55289b517d22f8c5fb8e9b14ae2df44008d8f0cf227244e386e91022347c66f85f31c353c5e66e8aa518d6189c61683670d1623ec4878f16936b272c4da8bd3154a2f8c5fb8e9b14ae2df44008d8f190e2e2c78586e91b3127be57a8aa518d604cc5218a3d12ce27bc6db4f0b923e19e47924bf1954a31ac0998da515cd26d64e58aa517c62a5c6c48c2d06ce2f9c6358a43147a31944da8d9317e22dac64484ab17ca3c2c53f8bce97e3272c4da8a9718ca33745528be317ee3a6c52b8b7d1002363c6c48a51166a2dd461683671406281c5f889df1b22272c54b8c65185a0d9c5f389b51b262a946358c8713be2eb45a38e889b232ac43be8b3d1b22373c6e884d51ae634e449d4bf193962a5c6328c2d06ce2f9c4da8d9319ba2f4c66d8cd9154a2f8c5fb8e9b14ae2df44008d8f1b1229445ba8c6b0c4e2d7c12d8bf112762e6c3458c271e2623ea644caa518d604cc5508c8912ba371a627caa518d6189c62789150c352fc65e98cdb19b22cd45528c6b0266280c5028a07051e13545df8d5317e2274c58b88fb16ae25845508c891b4a36da4dac9cb152e319466e8bd319b62a945f18bf71d36295c5be88011b1e36245288b75190e1c0c1f589b5175a2d7c522caa518d607946168367190e2d1c3d789ff1a4e2bdc55f8c9d16c6098c6648ab11b22187a4dac9cb1d362a945f18bf714ae2df44008d8f07d636243818a51166a2dd46358309185a0d9c6438a03140e275c6b98d5310e6373c1478d2715c62cf449d8af715622dac13189b49d8f158c7634c3f954a31ac5218a3d1e1634da74dc9cb154a2e045f188c51b1e2dd474d867913c53a6e4e58aa517023a6c5bd8d8917ee26645be823314322f8c4628d8f152e30b41b38be7156a31945f48c4d19ba2f4c55d8eed16be30fc4e58aa517ee26645be8413140a281c5228c590a4a112c6ba8d1b0fea23da61fcc27187e2e1447d4a1f985a0d9c5f38a23143e2fd2750c933154a31ac3138c2d06ce2f9c6438b8b156a2d1c33c8be9189a2f4c55d8ccf11f6243c75049e393962a945f18df713962a945fb8b8113322df455a850b184a278c5f686e916bd278e4e489c71652278c00585f31a3e04543d78a1a9ddb2aec6438b8b1266333c5c28eec987f2a9463586271e253bb65528c6b0c4e23ec4878b471d413a6e4e58aa517c637dc4628d8f17ee26645be8a9716ea3624616836717ce280c5038a1904663a6c7768c2d06ce2f9c5d28be9182a2ca47338c3f13c53bb65e98eed1396336c66c8d89154a2fdc4cc8b7d046628646358627185a0d9c5f38a05140e115c5948bcd13c6002c6088bbb1ada376c6298e6714ea2a6c33c8ebb1e4a15dc62c88fb1e3a) (q (ReplayFast.packedGroup 6 0x31345508aa7178527de67189f70782373c47d8a5114aa30c44b78a8118ca3a846c94a9797c62a945238cef16722cd470a8b4709ea002c63586271412272450189c719d627cc67189fd13fe2a5c5268cdb1e4a336456582010f5e106c58888fb0c1a1df44868cc916b6258463f4acb93962a9470a8be30016291c67789c9138e280c59a8a09167233ac4f98ce313fa2a5c55a8bf716fa2b2c5268f2519b633647368c4d1786319466e89fb168e03e463581e5185a0d9c5f38c87148628145038d8f1cae364c52a8c41154a31ac616836703962c3447d8f07156131066208cbb16222ba450b89d50abe37bc6a98dcf0896127c1138e5b0a2e292c2e68605049e3be45f24e6d93962d1c5528c6b111e25ac6c78ed31cd925ae5a38aa518d6223c3d7841b175623ec4b58a80949b272c5528bf716fa2d1c616836717ce2ad42858bd3176229344e58bd31392271c55289f319c6291c6778bf716fa2d1c5f18ab50a163094635888f185a0d9c5f386e90f5e2fa45888bab15023b44306896d17da305c6184a4d9b1e2fa45728dbc952f146450a8dae9b7b272c5528c6b111e3b4c25a8dbc9c2b087c5f18a091392280c52389c7164e38546778b35167233ac4f98ce313f238d270acbe30b8e38525f1c9cb154a31ac4478c2d06ce2f9c5f18a97149a2d1c4da8be915e2257c6dd49b593962d1c5528a4d174a30544da8a971b122f8c6358309185a0d9c5f38bf7156a142c5018a07144e3b3c4f88d9313c6363c7608b8114ae29445be8b2913ea27dc05585911ae633a46e78d291ace2b8c57b8075176221c44a94b2993962a945fb8c6b17c629345d28c15185a0d9c5f389f11b26278c6c78ec11702295c5be8b47152e20ac6438b290452045472c80751902390c4834b2993962a945fb8c6b17c629345d28c15185a0d9c5f389f11b26278c6c78ec11702295c5be8d8914a23b3c5138b47136a2a5c55a850b184a27244e389cd0016338c4fe84d71b5e34a45948b2100ea2ec46408bf114f5278e55289f11b123b3c51389b51392271c374867902e2278c6718a51139927c64e58aa51b123b3c4da8be3156a142c6128c6b0266321c4e489c714a627c44e58cdf154a36247678b47152e2f8c635882b17ee321c7608b8114ae2df45da8a8f13962a946358be31d822e046c48a53168e29345d28c1519ba26d4616836717ce321c5b180750ace1e245f28ab117462cf46cd8acb1cad2a3e6408e43151e2ea408a8d96951f272c5da8aa517ee31ac5f18cdf1d822e0452b8b7d168e2a5c5478c810fee2f1447d49f19b1e1ba433c817110221c0c4f88ce316be387c72c828f14362bdc49d8bed16d6259a5dac9cb154a2fdc6358be319be3b045c08a5716fa36245298ecf168e29345d28c1519ba26d454b882b185a0d9c49989f301562cf45588789151e390c3fb8bb499bf272c6c48a53154a3b3c5138b47149a2e9460a8cdd136a2a5c5f18c6b105630b41b38be717ee280c5218a05140e270c51e8cdf1b1e3bb44fa89f7015616446908d5310d617f432884d50bda089c7458c27145a134c5ad813117ca2c1c2b38de1193e2ab43528d6519953bb64e58cdf1b1e2a946c48ecf149a26d45f18ab50a16309464389c9138e3bb44e58cdf1b1e36245298aa51d9e289c5268ba5182a33744da8a9717c62fdc6358c2d06ce2ad42858a03140a281c5dd8d6d1ae63a2c48b89d5184e2e0c4fe89fb0a2e2db41198b7d0d4a345c5d88dcb1ba52e0e5528c6b0c4e321c70f89610db637ac5c14eed8016338c4fe811509ae36bc5948b2117622fc45f68cdb1e4a33646938eed11f535961198b7c9ba72c844c34cdf954a36247678ab50a1627244e386e90cf205c44088d1f19c62d7c66f8a1b0be6261c6d44dcb93962a945fb8b7d1b123b3c5268ba5182a337454b8be318d630b41b38ab50a16002c4728bbb1d16309c35281251ace345c5d84d679ace28e45908dca967b2cd45018a07167a157c6e88dd31aa6359460988a119652ed653088fa9747272c127855f167a2a945fb8a5716fa2cd45268a971b1231ac4478c2d06ce2f9c55a850b1412280c5d18b0d1d9e2ed45f48ae1164a36f425a8bb09a532a946358627190e34a447d890f0fee30dc5c78e0a951f272c5528d891d9e2fdc6358be31d822e0452b8b7d149a2e9460a8cdd152e0c244158c2d06ce2f9c5478c9f083e26f45588c6116d630fc5b78be499030c2441588771cae320456e8ad9137a254a721c55b1c861c5c64f496792ce36da526c9cb17a6336c66c89b51b122a945f18c6b03ca189c6438b8b149a2bf47678c7b17a6391c5268afd0cf23c9263dcd8f18f6272c5528be318d604cc57a8da51d7131ee5508b2918f62ca45138cdb136a28146088b5716d6376c77d89cb182226d454b8d89154a2f8c6358309190e280c5028a0713a6316c6b98d2714a22bdc03a8e9917013bee6488a1a9bb7272c6088a051bb635b466d8cd9154a2f8c63581e5190e2d7c7928efb136a36245528c6b0c4e30b41b38a05140e2584486863d197a31fc0ac8b3f0db61ca428b8f0f180d3bee47d8c5b1a4e2bdc55f8efa98f7002c6d78b47192227f46938b5f1b3201d40558927125223ec74f8c7b02ee186a77dc0711df5391e5268afd190e2e2c5e9891f0dd23662526c9cb152e2a945f18c6b111e257c5788b471b752bf65a389cb17a6) (ReplayFast.packedGroup 6 0x321c1148e5902e2363c5a38be3165638546088ab50a163094635813303ca2e347788d9718622cdc5f68aa915e638146d48ac11686331a673c9c913be271c76681151a3e17cc75d8ce71442289c70a8c2d06ce2f9c5018a47140e364c56389d51a96298a766c9cb13be2f8c5528ecd16563854616836717ce31ac6438a1519ca24d44fe89f90dd2135c79d8daf1b1e286c60a85f311ca28e471a8c7119b63c946488cd91a4e2afc48e8d9299cb272c4ef8be3154a3b345958a271c2a3044616836717ce2ad42858a091392280c52389c7140a347c6738ebb16be339425e85f309122b1c4c38a6316722c7c79689cb1392277c4e38aa519ce291c68f85f3158e298c50a8be31d9a2cac5138e1516f627347748d8f102238b2796cd931e5a3284073878d194637845b58d609923277c66d8c9116be2e343748d8e93bf272c70a80ab0b22286c4ef8be3154a3b345958ab50a1630946358133141228144e18b89168e24cc2c880ab1c2a286c6f38c1519ba19e46c789f317c62cac5138ab50a162a946128c6b0266079461683671412280c4948b47126616440558e151436379c60a8d0d0cf2363c4fa8a27156a142c5528c2518d604cc3138c2d06ce2f9c5018a07153e2fb45798db71416384c6c98c31142a335a54fcb471266277c2c880ab1c2a286c6f38c150cf2363c4fa8a27154a31ac3138c2d06ce2f9c6438b8b1406281c54f8ccf1b26042450a8c931ae617445298c30925323ec66c8a6119b6249c4948bed15522bcc6d489ed14762b045588cc716762d0c5bb8cec97132e245e98bed154e28545d98f3f1879379e5528c6b0266189c6438b8b15762e946f38e1711f62f4c5548ccf1d3e314248ec8fb123a24345c08ec714aa2d947624f1f9806262469b4df593962a945fb8467065637d279dcf3b174a2f4c55d88fb1c2a286c70b8f1f18162fec0998a3f190e336c7928d271246158c554897d0c353b1e5528c6b190e2e2c66d8ccf19b2349c76388fa98e32ad42858da8953f2a946358627190e2e2c66d8d9919b2349c47d890f153d3bc62948ef09c27290c51e84091a6d3bc64e5898d154a31ac3b08bf7148628f47788b7d14ae2e042c98e13160234da775c9cb154a31ac4478ed303f63baa5a1cbe3185a28245028b430eaa31c41398b4a971b2a946358c871752349c0388b8c9c4b389447d496d954a31ac447896d12822a5e4e58aa517ee06a43978df4956f2f8c5938a09140a27f44fc8ab69c2b272c5a3800b154a31ac3138c871716385454b8a5717022b1c6218d8f1da230c46718ae517a6336c5c28e6319b223ec499890f12de056c49f8cce99c7002c54b8ac71c2a2d1c616836717ce2ad42858ce313d22f4a671c9cb19c63b446188be3154a310c6c78ebf00162a5c5638e15168e13d463581e50c4e30b41b38be7190e2ad466d8b8519b223ec57489cb154a295c5c08c6b111e321c5c581a919de39445d587af1b312ba66328c4d19ba364c5e18d2715d22b4c4ef89ff1e4a24347408abf1a6a32745b18cc895cb2a94635888f185a0d9c5f38ab50a162ec45f48ae503523a8a4f4cbb113d22fa2569caa518d6168c0f28c87171636645698a9c99c7310c6c789c9138e1ebc4398ce29da3310c6c7800b152e2b1c70a8b47185a0d9c5f38ed11cce2a5c6218d8f168e321c5c58cdb170a398c4998873199e3a846934e679cce2d1c7688b85046631f45f18ab5177e353c59b8e0919b6336447d8961154a31ac4478c8717162ad428589e917622a845768c671b6236645a68f209c1331347044e67851e399c60a8c6513d22f0a768cab50a1630b41b38be717a62ec44f48be89d432a94635888f183e3a82731c9cb19b62a9452b8b8118d6321c4e489c719c63c943d78e631a4d310e4e5800b152e2b1c5528a57170238545a38be3185a0d9c5f389c9138e310c7688a1312d62f4c66d8dbd18ca33745998b75065626b46188233166e06ac5df828f199633345068a531cfe364c5f289fb19b22f8c5528c6b048a0f6c6168367190e282450189f319d62cec5588c831876243c56189f693f7338c4fe89fb1e712cce4e58aa51c2a002c54b8ac7156a2d1c4b58bd31b7a31345e18c7918ca33747688a131886295c5c08be3185a0d9c6358a091406281c59989cb19b633645528a5717022d1c63581e5190e2e2c490891f015a36644fe89fb1e7230c474e8add19f6247448888fb0c36072c4d88d2696673c9459989f313ea33ac5718b3b15621bb45818e1312b637046184f3994262f8c5028a0704663ce459b4dbd9396336c66c8aa514ae2e045a38c6b111e321c5c58ed319de2b645d58c231b32333c0e5891d11f525ae616836717ce2ad42858bb113d22fa2768ce15152e002c5638b47156a3b444e58aa5156a142c7698cef15ca2bb44b54ed1989a38224fbcd27052223ea563c9cb17c62a947668ac699df2a94635888f12be36ea621c9cb154a2d1c635888f15c2310c769895f1b75310e5f18b2b156a31346214a9793962f8c54b8b2b154a2d1c70a8bf716fa2b845978a4719de27dc6c78ed117c62cac55a8c4d18853b465528c6b111e2ad42858ed11b7a25ae5d88aa093ef2d1c4fb8ab50a162a946128c6b111e336455d8cdb189a3b445f649f797c62ce45528c6b111e30b41b38be71392271c10089f7154a31ac0998c2d06ce2f9c55a896b17d2)))) (q (q (ReplayFast.packedGroup 6 0x31ac4e489c312be2dec68a8a971da630c46c78b3714a6314c1998bed1c2e2df466d8c1513322a0466c8be517022bbc59a8ba912d2389268ac95f12b22dac6db8e1518222f8c55a850b154a30946358761111e2fdc68a8aef183e36cc5438bed02c22df459b8a5718622e044c58c4a9a2b2a94635888f1a2a257c4ac8b6b1c2a35b46088be30ec22fdc6168367156a142c6438a05140e36645978b370f1636ac5098c311c3e339c5528c6b0ec2189c616836717ce39044a582d517c9387e78f8e1f13aa316c5368d271702336c4cc898b17a62df46258ba51762171c5b68613182a145c7478cdc9c3f38546b48c2d06ce2f9c4e188fb160e2aec60a8be508be363c43987af1c3d36666db8ab50a162a946128c6b111e321c5f68cdb1a4e366448f8e5104be2ea46c74d99956a142c6db8c2517da321c5c58ccf1b322b6c3d78d8e9e3f2a946358761148628f478f4adb92be2a94635888f17ee07ec6dd8db915b62b640768b7d14ae394c5c04c1f954a31ac4478b45183e2774749495992b225b46658c3092db25645308ae112d926ee6db8ce7185a0d9c5f38be914c22a824accdb719ce38546088be3185a0d9c5f38a0512b2257c4dd8bf496e72a8459b8c309a6f290c51e81051a6d2ea66438d2710e62ea2570cae115b636dc6738ab50a162a946128c6b111e30b41b38be717ee321c5c58a6117da2a8466d8be915de349c6658c31152e2dcc5be8a571702262c6888b471ca236e466780ff127a2b5a5b9cbe316e62a94635888f190e2e2c076899f1b72308c0fd8cce999736dc55a850b154a30945308bed19b633646738c2d06ce2f9c5508be91c2a2eec5f18c6b111e2fdc6438e5b14a6286449d8ccb1cd638545dd8be3154a396c50b4e6b8e0608cc47d8d8f16fa378c7698e6a92db339c616836717ce2a946db8aa117d22ad42858c2517da31ac4478c8717162a5c4b68dbb199e2bb40fd8d8e942f294c2d0893a95032a944cc8a811702285c4ae4a619c2a30445f18a05142626ea4aec9d514d92a066db8ce7156a142c5528c2518d6223c616836717ce321c5f68aa119b62fa466c8a811bc623ea576cdb7156a142c6128c8717162fb46cc87af13b9259647d8c271d87378c7614db7954a2fdc6db896518d6223c5768a8716fa25746d98a6117c6384c6188e5b1c2a2eec0998233012e340c6664db794c22a945f18e131862396c6738e15177631946db8b6b124e33345068093127529867098c3119ce30b41b38be714c2363c445895b1c2630c45308d8f14321894345896512ba38546b68d6b154a31ac4478bf7140a281c4e18aed150e36cc5be8b4d0466273c28b4a6192ca25745528c6b111e29847898e131862339c616836717ce0f544ad896512ba2a94635888f026630b41b38be7190e2e2c5768c231dd636cc667809717a632345d2892713a13c4e47d8f1315da2b52789ce131862339c5528c6b0c4e30b41b38be718ca36dc66e892717ca04c402d8d931e26309a4adcc651b6e249c5f249d197ca3052530c96512ba339c5528c6b111e2ad455d8c4d18463bac53049659c2630c46738aa518d6189c616836717ce2ad44b2892713a233745f2895b0262222c1ea805b1b26363c6138ed31e26313455d88fa92b7256c4b28b6b154a2f8c7098c311cb638545dd893b012633324e8c95b12ca2dac5528be31c2630c472d8e151776274457d8965147a290c5528c6b19ce319453f8bcf13022bb471b8c1518f22e945e989210c363b4c6c78af9124e384c618894516b633d44858d3a95f7024c49d495b92ca249c5b58aa517c6384c6188e5b12ba25146738e1517762fdc635895b14a22e0457d8999135624245be8233199a28346328aed1da638dc7828d8f19ea246455c4a0d9c2a2eec5528be31cb62fdc5288b8113322df41198ccd141a256c616836717ce39fa493ca43147a161469b4e7f9cfe2f9267acc2d06ce2f9c345888b11f62f9460a8aba92cb2a94635813312ca36da6e4c9ab170136de6738c2d06ce2f9c5528be917a6248455a8c4d18f225746358133148628f46db8dc914fe2b6c56c816d179e33d430d4921990e2e2c4908927199d384e5528c6b0ec22fdc5218a3d1c262d2463a8b49154a31ac0998e1312ba25146738761185a0d9c5f38c87148628f457d898b1212300c54b8df513562fa46c78a7f17a62f3c66d8dd7130a2aa43d7887316bd2aa66938aa915e6246430d4c759702295c5be8c75131229fc5e74b499c2625745528c6b0ec204cc5fb8b4916fa295c5c0898b15ce339c616836717ce321c54b87c917d2363c5e98cdb12aa2bcc69387af129d25565528c6b1c2604cc4aa4ae7989608646e44b4996922a9463581331c262b9c4478999170228245768a6a94132f8c59c8b3519ce30b41b38be7154a2ad45048a0317d231946268bd31b262aec5e18a55164e25a447d85d11b1e3afc1f58dd51ba22ddc6aa89f3156e2d7a535ca97150d25a670a8a03140e285c4ea8d7296932a946358e1312ba2d246738761185a0d9c5f38ab51de2363c5808a970e962fa44b48bd317092c064c68aa518d61d845fb8a43147a312c1b08b7d14fe295c5e78b8116022bec5358d109cb7272c72d4ed393963b4a75fc9cb1d7d2e064e58b8097ef272c5fb4a6d9c2a280c5038a6c99cf339c55289df1d9a045475d8cdd1392271c68f83b516be) (q (ReplayFast.packedGroup 4 0x3b44e28b809cb72564616836717ce36dc6438aa517c638546088b371c2e30546c98cdd156a142c6128bed19b633646738aa117d2286472d8bbb18d6189c5f28333141a24ec1ea805b12c929d66db8ab50a162a946128c6b190e29d44ac8db719ce38546088c2d06ce2f9c6438a051a6e2c0478f8d9305aa30546328abb174a385c47d8bd318b6336c60f8d2694eb29d45808ef1131a2dac6c789bb14c22fb466d8cd9170a23ec6f1890f02b63a9253ac9591b6e2f8c616836717ce364c53a8c151c2e1e2c53049599b6e339c70a8c1117c630b41b38be7156a25645b58b7b17d231946268bd315422aec59b878b18622f944b18d1517c638546088db719ce30b41b38be716f62fa45508b37186237d46c789590f162cbc5e98d69140a270c6d589ad168a2e1458349ad9b6e339c616836717ce2a945bd8be915422f8c5978e15182228146d58b37186237d46c7896318ca25643c58be517a6336c55a8c4d15762dac63587610c4e321c693871111f60b544d68ce716f636dc616836717ce2fa45508be31c2a304459b8c311bea363c5098b751392271c59c8a5507d629b46ea89d70f5e35324d6cb81135a2f1c2328aa3192624e45d44d159e3e0b5422f88fb170a363a5bdc9591b6e38545dd8c1117c62ad42858aa5184a30b41b38be717ee) (ReplayFast.packedGroup 3 0x385c60a8d93156a142c6128bed19b633647698d8f16ea2eec5fb899916fa08cc78b8ccd148628f44ac8c2d06ce2f9c6db8aa517c63854608895f168e339c54b8c31166e385c60a8d9318d6396c4d58b6b1e1229fc5e74ce792be2d1c4ac8db719ce38546088be3154a31ac616836717ce2fdc5218a3d17d231944dd8aa11b262dac59b878b18622f9432c8a7f131e2f3c5be8f0914ae37224afcdb719ce38546088be3185a0d9c5f3895f12c62fa45b94b47968e2564616836717ce36dc6438aa517c638546088a7518622cdc70b8c151b26339c5508be9156a142c6128bed18d6223c5fb8b8b1ca236ec6dc8ccf1322))) (q (ReplayFast.packedGroup 2 0x35cc4db89b9036623ec61683671b6e321c5528be31c2a30444af8b4719ce2a5c6188b371c2e305466e8bbb1da6363c4ac8b7517022e6c6138be71b262ad42858c2517da31ac3138ec291f723ec4e98f251246245430d886517812dd64ac8c2d06ce2f9c6db8aa517c63854608895f168e339c54b8c31166e) (q (ReplayFast.packedGroup 1 0x2f8c70a8c11177636dc4ac895f168e339c54b8ed31862363c59b8a191cb62fb470b8cdb1242305466c8cdd1b262dd45c08b3514ae2e6c5288b7d184e) (ReplayFast.packedGroup 0 0x281c5018ab5185a2a94285836718d62fdc5f3868f184a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000000000000400800a0000000000000440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000000000000400800a0000000000000440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,161,163,175,186,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b80,b81,b87,b93,b121]) rfl
